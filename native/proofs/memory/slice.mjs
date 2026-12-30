// The parts of a C file that a proof needs.
//
// A proof is about one function. It needs the code of the functions inside of it, the promises of
// those that it calls, and the types and variables which any of these mention. The compiler only
// gets these parts, so nothing else can make a difference: a change of another function or of a
// comment doesn't change the proof. If a part was missing, there would be no proof: the compiler
// refuses unknown names, goto-instrument a call without a promise, and CBMC one without any code.
// bad_undeclared() and bad_call() in faults.c make sure of that.
const keywords = new Set(`auto break case char const continue default do double else enum extern float for goto if inline int long register
    restrict return short signed sizeof static struct switch typedef union unsigned void volatile while _Alignas _Alignof _Atomic _Bool _Complex
    _Generic _Noreturn _Static_assert _Thread_local __attribute__ __asm__ __const __extension__ __inline __inline__ __restrict __signed__
    __typeof__ __volatile__ asm typeof`.split(/\s+/));
const isName = word => /^[A-Za-z_]/.test(word) && !keywords.has(word), isType = word => word === "struct" || word === "union" || word === "enum";
const opens = word => word === "(" || word === "[" || word === "{", closes = word => word === ")" || word === "]" || word === "}";

/** The words of a preprocessed file, with their places in it. Each one also has the file and the line that it came from. */
function* words(text, { line = 1, file = "" } = {}) {
    const token = /(\n)|[^\S\n]+|^# (\d+) "((?:\\.|[^"\\])*)".*|(^#.*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|[A-Za-z_]\w*|\.?\d(?:[eEpP][+-]|[\w.])*|[^\s])/gm;
    for (const m of text.matchAll(token)) {
        if (m[1]) line++;
        // The next line has this number.
        else if (m[2]) [line, file] = [m[2] - 1, m[3]];
        else if (m[4]) yield { word: m[4], at: m.index, line, file };
    }
}

/** The names that a part declares: a function, variables, types with their tags, and the constants of an enum */
function declared(item) {
    const names = new Set(), rest = [];
    // Leave out attributes, promises and initial values. Functions that CBMC knows nothing about have names like __CPROVER_uninterpreted_x.
    for (let i = 0, depth = 0, skip = false; i < item.length; i++) {
        const { word } = item[i];
        if (!depth && word === "=") skip = true;
        if (!depth && (word === "," || word === ";")) skip = false;
        if (!depth && (/^__CPROVER_(?!uninterpreted_)\w+$/.test(word) || ["__attribute__", "__asm__", "asm", "_Alignas"].includes(word)) && item[i + 1]?.word === "(") {
            for (i++; i < item.length; i++) {
                if (opens(item[i].word)) depth++;
                if (closes(item[i].word) && !--depth) break;
            }
            continue;
        }
        if (closes(word)) depth--;
        if (!skip) rest.push({ word, depth });
        if (opens(word)) depth++;
    }
    const at = i => rest[i]?.word ?? "";
    for (let i = 0; i < rest.length; i++) {
        if (!isType(at(i))) continue;
        let j = i + 1;
        // A tag with a body, or alone, is declared here. Others are only mentioned.
        if (isName(at(j))) {
            if (["{", ";"].includes(at(j + 1))) names.add(at(j));
            j++;
        }
        if (at(i) === "enum" && at(j) === "{")
            for (let k = j + 1; rest[k].depth > rest[j].depth; k++) if (rest[k].depth === rest[j].depth + 1 && isName(at(k)) && ["{", ","].includes(at(k - 1))) names.add(at(k));
    }
    // The name of each declarator is the last one in front of its first bracket, or it's in (*name).
    let last = null, done = false;
    for (let i = 0; i < rest.length; i++) {
        const { word, depth } = rest[i];
        if (depth) continue;
        if (word === "(" && !done && at(i + 1) === "*") last = rest.slice(i + 1).find(r => isName(r.word))?.word ?? last;
        if (word === "(" || word === "[") done = true;
        else if (word === "," || word === ";") {
            if (last) names.add(last);
            [last, done] = [null, false];
        } else if (!done && isName(word)) last = word;
    }
    if (last) names.add(last);
    return names;
}

/** All names in this text, except for those of members: x.name and x->name */
export function mentioned(text) {
    const names = new Set(), list = [...words(text)];
    for (const [i, { word }] of list.entries()) {
        const [before, last] = [list[i - 2]?.word, list[i - 1]?.word];
        // There is no member behind three dots.
        if (isName(word) && !(last === "." && before !== "." || last === ">" && before === "-")) names.add(word);
    }
    return names;
}

/** The same with members: x.name for both x.name and x->name. With nested, x.list[i].name is x.list.name.
 *  sizeof(x) isn't about x, and types like uint32_t aren't places. */
export function places(text, passes = () => false, nested = false) {
    const names = new Set(), list = [...words(text)];
    for (let i = 0; i < list.length; i++) {
        if (["sizeof", "__builtin_offsetof"].includes(list[i].word) && list[i + 1]?.word === "(") {
            for (let depth = 0; ++i < list.length;) {
                if (opens(list[i].word)) depth++;
                if (closes(list[i].word) && !--depth) break;
            }
        } else if (isName(list[i].word) && !/_t$/.test(list[i].word) && list[i - 1]?.word !== "." && !(list[i - 1]?.word === ">" && list[i - 2]?.word === "-")) {
            // (x)->name, too
            const next = (k, sign) => sign.every((s, n) => list[k + n]?.word === s), k = i + 1 + (list[i - 1]?.word === "(" && next(i + 1, [")"]) && (next(i + 2, ["."]) || next(i + 2, ["-", ">"])));
            const member = next(k, ["."]) ? list[k + 1] : next(k, ["-", ">"]) ? list[k + 2] : null;
            if (!member && list[i - 1]?.word === "(" && [",", ")"].includes(list[i + 1]?.word) && passes(list[i].word, list[i - 2]?.word)) continue;
            let place = member ? `${list[i].word}.${member.word}` : list[i].word;
            if (nested && member) {
                let end = k + (next(k, ["."]) ? 2 : 3);
                while (list[end]?.word === "[") {
                    let depth = 0;
                    do depth += opens(list[end].word) - closes(list[end].word); while (++end < list.length && depth);
                }
                // Skip the parentheses of ((s)->part[k]), but never those of a call or a choice.
                const begin = i - (k - i - 1);
                if (next(end, [")"]) && list[begin - 1]?.word === "(" && !/^[\w)\]]/.test(list[begin - 2]?.word ?? "")) end++;
                const inner = next(end, ["."]) ? list[end + 1] : next(end, ["-", ">"]) ? list[end + 2] : null;
                if (inner && isName(inner.word)) place += "." + inner.word;
            }
            names.add(place);
        }
    }
    return names;
}

/** What each call of such a function is given */
function given(list, is) {
    return list.flatMap(({ word }, i) => {
        if (!is(word)) return [];
        let depth = 0, end = i + 1;
        do depth += opens(list[end].word) - closes(list[end].word); while (depth && ++end < list.length);
        return [list.slice(i + 2, end)];
    });
}

/** The arguments in such a list */
function split(list) {
    const all = [[]];
    let depth = 0;
    for (const next of list) {
        depth += opens(next.word) - closes(next.word);
        if (next.word === "," && !depth) all.push([]);
        else all.at(-1).push(next);
    }
    return all;
}

/** These words without brackets around all of them */
function unwrapped(list) {
    let depth = 0;
    return list[0]?.word === "(" && list.findIndex(({ word }) => !(depth += opens(word) - closes(word))) === list.length - 1 ? unwrapped(list.slice(1, -1)) : list;
}

/** These words without the last member, and that member: (s)->bits and at for (s)->bits.at. It's null if they end with something else. */
function lastMember(list) {
    const dot = list.length - 2, member = list.at(-1)?.word;
    if (dot < 1 || !isName(member)) return null;
    if (list[dot].word === ".") return { of: list.slice(0, dot), member, pointer: false };
    return list[dot].word === ">" && list[dot - 1].word === "-" ? { of: list.slice(0, dot - 1), member, pointer: true } : null;
}

/** The whole object that such a place is in: s for s->bits.at and for (&s->bits)->at */
function objectOf(list) {
    const last = lastMember(list), of = last && unwrapped(last.of);
    if (!last) return list;
    if (!last.pointer) return objectOf(of);
    return of[0].word === "&" ? objectOf(unwrapped(of.slice(1))) : of;
}

/** Where these words of a structure declare a member with this name, or -1 */
const declaredIn = (body, name) => body.findIndex(({ word }, i) => word === name && /^[[;,:)]$/.test(body[i + 1]?.word));

/** These words without what stands in square brackets */
function withoutIndices(list) {
    let depth = 0;
    return list.filter(({ word }) => {
        if (word === "[") depth++;
        if (word !== "]") return !depth;
        depth--;
        return false;
    });
}

/** Whether these words before a "{" say that it begins the body of a type: struct, union or enum, maybe with an attribute and a tag */
function beginsType(list) {
    for (let i = list.length - 1, level = 0; i >= 0; i--) {
        const { word } = list[i];
        if (closes(word)) level++;
        else if (opens(word)) {
            // The parameters of a function, or a promise
            if (!--level && list[i - 1]?.word !== "__attribute__") return false;
        } else if (!level && word !== "__attribute__" && !isName(word)) return isType(word);
    }
    return false;
}

/** The outermost parts of a preprocessed file, in their order. The code of a function begins at `head`. */
function* parts(text) {
    let item = [], depth = 0, body = -1, value = false;
    for (const next of words(text)) {
        const { word } = next;
        // Such a #pragma could change everything behind it.
        if (!depth && word.startsWith("#")) throw new Error(`${next.file}:${next.line} has a line with # that isn't in a function`);
        item.push(next);
        if (!depth && word === "=") value = true;
        if (!depth && word === "{" && !value && body < 0 && !beginsType(item.slice(0, -1))) body = item.length - 1;
        if (opens(word)) depth++;
        else if (closes(word)) depth--;
        if (depth || word !== ";" && !(word === "}" && body >= 0)) continue;
        const end = next.at + word.length;
        if (item.length > 1) yield { start: item[0].at, head: item[body]?.at ?? end, brace: item[body], end, line: item[0].line, file: item[0].file, names: declared(body < 0 ? item : item.slice(0, body)) };
        [item, body, value] = [[], -1, false];
    }
    if (item.length) throw new Error(`the file ends inside of ${item.slice(0, 8).map(w => w.word).join(" ")}`);
}

/** The words of this text without anything else, so that they stay the same if only its layout or a comment changes */
export const plain = text => joined(words(text));

function joined(list) {
    const sign = /^[-+*/%&|^!=<>.#]$/;
    let out = "", last = "", end = 0;
    for (const { word, at } of list) {
        // Signs that stand together stay together: "a - --b" isn't "a-- - b". out.at(-1) would copy the whole text each time.
        out += at === end && sign.test(word) && sign.test(last.at(-1)) ? word : ` ${word}`;
        [last, end] = [word, at + word.length];
    }
    return out;
}

/** The clauses of promises and loops in this text: the word that each one begins with, its place, and the words in its brackets */
function* clauses(text, start) {
    let first = null, inside = 0;
    for (const next of words(text, start)) {
        const { word, at } = next;
        if (first) {
            if (closes(word) && !--inside) {
                yield { ...first, end: at + word.length, last: next };
                first = null;
            } else if (inside) first.list.push(next);
            if (opens(word)) inside++;
        } else if (/^__CPROVER_(requires|ensures|assigns|frees|loop_invariant|decreases)$/.test(word)) first = { word, start: at, list: [] };
    }
}

/** The conditions which all have to be true for this one: "x || (a && b)" says "x || a" and "x || b", and "x ? a : b" says "!x || a" and "x || b". Each one only says
 *  something in the `cases` "!x" or "x". And "x ? object(p, n) : missing(p)" stays as it is: with two parts, CBMC wouldn't know in between where p goes, and
 *  then it takes forever. */
function conditions(list) {
    const found = { "&&": [], "||": [], "?": [], ":": [] };
    let depth = 0, closed = -1;
    for (const [i, { word, at }] of list.entries()) {
        const sign = list[i + 1]?.at === at + 1 ? word + list[i + 1].word : word;
        if (opens(word)) depth++;
        else if (closes(word)) {
            if (!--depth && closed < 0) closed = i;
        } else if (!depth) (found[sign] ?? found[word])?.push(i);
    }
    const range = (from, to) => conditions(list.slice(from, to)), text = (from, to) => joined(list.slice(from, to)).trim();
    const behind = (before, only, more) => more.map(m => ({ ...m, cases: [only], text: `${before} || (${m.text})` }));
    const whole = (...cases) => [{ text: text(), line: list[0].line, file: list[0].file, cases }], places = (from, to) => list.slice(from, to).some(({ word }) => /^__CPROVER_(is_fresh|pointer_\w+)$/.test(word));
    if (list[0]?.word === "(" && closed === list.length - 1) return range(1, -1);
    if (found["?"].length) {
        // The first ":" that doesn't belong to another "?" in between
        const [choice] = found["?"], between = (sign, end) => found[sign].filter(i => i > choice && i < end).length;
        const other = found[":"].find(i => i > choice && between("?", i) === between(":", i)), yes = text(0, choice), no = `!(${yes})`;
        return places() ? whole(yes, no) : [...behind(no, yes, range(choice + 1, other)), ...behind(yes, no, range(other + 1))];
    }
    const [or] = found["||"], before = text(0, or);
    if (or) return places(0, or) ? whole(`!(${before})`) : behind(before, `!(${before})`, range(or + 2));
    if (found["&&"].length) return [...found["&&"], list.length].flatMap((end, i, ends) => range(i ? ends[i - 1] + 2 : 0, end));
    return whole();
}

const separate = new Map();
/** This text with a clause of its own for each condition. CBMC repeats everything in front of a calculation when it checks that. With this, it doesn't get long. */
export function separated(text) {
    if (!separate.has(text)) separate.set(text, replaced(text, (word, clause, { list, last }) => !/requires|ensures|invariant/.test(word) ? clause :
        `${conditions(list).map(c => `\n# ${c.line} "${c.file}"\n${word}(${c.text})`).join("")}\n# ${last.line} "${last.file}"\n`));
    return separate.get(text);
}

/** This text without the results that mention this word. A caller can do without them: then it knows less about what it calls. */
export const withoutResults = (text, name) => replaced(text, (word, clause) => word === "__CPROVER_ensures" && clause.includes(name) ? "" : clause);

/** This text with something else for each clause */
function replaced(text, change, origin) {
    let out = "", from = 0;
    for (const { word, start, end, ...more } of clauses(text, origin)) {
        out += text.slice(from, start) + change(word, text.slice(start, end), more);
        from = end;
    }
    return out + text.slice(from);
}

/** This text with a condition of its own for everything that a loop writes: "x: a; x: b" for "x: a, b". CBMC makes a list with an element for each condition,
 *  and then it adds each target. What has no room isn't in the list, so the proof would fail. */
export function apart(text, origin) {
    return replaced(text, (word, clause, { last }) => {
        const list = word === "__CPROVER_assigns" ? conditional(clause) : [];
        if (list.every(({ condition }) => !condition)) return clause;
        return `${word}(${list.map(({ condition, target }) => condition ? `${plain(condition)}: ${plain(target)}` : plain(target)).join("; ")})\n# ${last.line} "${last.file}"\n`;
    }, origin);
}

/** What a function writes according to such a clause, without the conditions: __CPROVER_assigns(condition: a, b; c) */
const targets = clause => conditional(clause).map(({ target }) => target);

/** The same with the conditions */
function conditional(clause) {
    const found = [];
    let depth = 0, choices = 0, from = 0, condition = "";
    for (const { word, at } of words(clause)) {
        if (closes(word)) depth--;
        const ends = depth === 0 && word === ")" || depth === 1 && (word === "," || word === ";");
        if (ends) found.push({ condition, target: clause.slice(from, at).trim() });
        if (depth === 1 && word === ":" && !choices) condition = clause.slice(from, at).trim();
        if (depth === 1 && word === ";") condition = "";
        if (ends || !depth && word === "(" || depth === 1 && word === ":" && !choices) from = at + 1;
        if (depth === 1 && word === "?") choices++;
        if (depth === 1 && word === ":" && choices) choices--;
        if (opens(word)) depth++;
    }
    return found.filter(({ target }) => target);
}

/** A preprocessed file */
export class Source {
    #text; #parts; #places = new Map(); #mentions = new Map(); #bodies = null; #globalFacts = new Map();
    /** The functions which have their code here, each with its place, and the numbers from anything(), see contracts.h */
    functions = new Map(); anything = [];
    constructor(text) {
        this.#text = text;
        this.#parts = [...parts(text)];
        for (const [i, part] of this.#parts.entries()) for (const name of part.names) this.#places.set(name, [...this.#places.get(name) ?? [], i]);
        for (const { names, head, end, line, file } of this.#parts) if (head < end) for (const name of names) this.functions.set(name, { line, file });
        for (const name of this.#places.keys()) if (name.startsWith("anything_")) this.anything.push(name.slice("anything_".length));
    }

    /** The names between two places of the file */
    #mentioned(start, end) {
        const key = `${start} ${end}`;
        if (!this.#mentions.has(key)) this.#mentions.set(key, mentioned(this.#text.slice(start, end)));
        return this.#mentions.get(key);
    }

    /** The parts which these names need, and where each one ends. Functions in `promises` only count with their promise. */
    #needed(names, promises) {
        const chosen = new Map(), rest = [names];
        while (rest.length) {
            for (const name of rest.pop()) {
                for (const i of this.#places.get(name) ?? []) {
                    if (chosen.has(i)) continue;
                    const { start, head, end } = this.#parts[i], last = promises.has(name) ? head : end;
                    chosen.set(i, last);
                    rest.push(this.#mentioned(start, last));
                }
            }
        }
        return chosen;
    }

    /** What this C code behind the file needs of it. Functions in `promises` have `body` instead of their code. Each part knows its place in the
     *  original file, for messages, and `change` gets its text with the names in it. */
    slice(code, promises = new Set(), { body = ";", change = text => text } = {}) {
        return [...this.#needed(mentioned(code), promises)].sort(([a], [b]) => a - b).map(([i, last]) => {
            // A loop can precede the first line directive inside a function. Its place then comes from the opening brace.
            const { start, head, brace, end, line, file, names } = this.#parts[i];
            return change(`# ${line} "${file}"\n${this.#text.slice(start, Math.min(head, last))}${apart(this.#text.slice(head, last), brace)}${last < end ? body : ""}\n`, names);
        }).join("");
    }

    /** The functions with code in these files and the names of their files, but not the static ones that nobody calls. Those of other files are only there
     *  if they have a promise. `promised` are all with a promise that they use, and `idle` those of a C file that nobody calls although they have one. */
    used(ours) {
        const head = p => this.#text.slice(p.start, p.head), promises = p => [...clauses(head(p))].length > 0, names = parts => parts.flatMap(p => [...p.names].map(name => [name, p.file]));
        // The word can also stand in a parameter: int a[static 4].
        const others = names(this.#parts.filter(p => ours(p.file) && !/\bstatic\b/.test(head(p).split("(")[0]))).map(([name]) => name);
        const all = [...this.#needed(others, new Set()).keys()].map(i => this.#parts[i]);
        return { functions: new Map(names(all.filter(p => p.head < p.end && (ours(p.file) || promises(p))))), promised: names(all.filter(promises)).map(([name]) => name),
            idle: names(this.#parts.filter(p => p.head < p.end && p.file.endsWith(".c") && ours(p.file) && promises(p) && !all.includes(p))).map(([name]) => name) };
    }

    /** These functions without their code. Their promises only have the objects that they write by name. So the list of all symbols is short. */
    outline(names) {
        const list = [...names].join("; "), named = clause => targets(clause).filter(t => !t.startsWith("__CPROVER_object_")).join(", ");
        const text = replaced(this.slice(list, this.functions, { body: "{}" }), (word, clause) => word === "__CPROVER_assigns" ? `__CPROVER_assigns(${named(clause)})` : "__CPROVER_requires(1)");
        // One such clause is enough. The compiler leaves out static functions that nobody mentions.
        return `${text.replace(/(__CPROVER_requires\(1\)(\s|# .*\n)*)+/g, "__CPROVER_requires(1)\n")}void mentions_all(void) { ${list}; }\n`;
    }

    /** The code of these functions and what it needs, without any promises. A static function can have nobody that calls it, but a list with its address. */
    code(names) { return `${replaced(this.slice([...names].join(" ")), () => "")}void mentions_all(void) { ${[...names].join("; ")}; }\n`; }

    /** The clauses of the promise of a function */
    #promised(name) {
        return (this.#places.get(name) ?? []).map(i => this.#parts[i]).map(p => this.#text.slice(p.start, p.head)).flatMap(h => [...clauses(h)].map(c => ({ ...c, text: h.slice(c.start, c.end) })));
    }

    /** What this promise says, or only its clauses that begin with this word */
    promise(name, word) { return this.#promised(name).filter(c => !word || c.word === word).map(c => plain(c.text)).join("\n"); }

    /** The names of what a function writes according to its promise. What a condition in front of that reads doesn't change, and neither does what a size depends on. */
    writes(name, nested = false) {
        const found = new Set(this.#promised(name).filter(c => c.word === "__CPROVER_assigns").flatMap(c => targets(c.text)).flatMap(target => [...this.#written([...words(target)], this.#pointees(name), nested)]));
        // The members of a union have the same bytes.
        for (const place of [...found]) {
            const [of, member] = place.split(".");
            if (member) for (const { body, union } of this.#structures()) if (union && declaredIn(body, member) >= 0) for (const { word } of body) if (isName(word)) found.add(`${of}.${word}`);
        }
        return found;
    }

    /** What such a target is about. It can go on behind the named members: FIELDS(s, x, z) in lines.h also writes the members
     *  between x and z. The type of s is only known if it's a parameter. Otherwise this looks into all structures with such members. */
    #written(list, types, nested) {
        const kind = list[0].word.match(/^__CPROVER_object_(whole|from|upto)$/)?.[1];
        // What an index depends on is only read.
        if (!kind) {
            const direct = places(joined(withoutIndices(list)), undefined, nested);
            // Keep the whole member if any union can put a different field at that address.
            for (const place of [...direct]) {
                const [base, member, inner] = place.split(".");
                if (inner && this.#structures().some(({ union, body }) => union && (declaredIn(body, member) >= 0 || declaredIn(body, inner) >= 0))) {
                    direct.delete(place);
                    direct.add(`${base}.${member}`);
                }
            }
            return direct;
        }
        const [target, size = []] = split(list.slice(2, -1)), address = target[0].word === "&", inner = unwrapped(address ? target.slice(1) : target);
        const structuresOf = last => { const type = types.get(last && joined(unwrapped(last.of)).trim()), own = this.#structures().filter(s => type && s.name === type); return own.length ? own : this.#structures(); };
        const own = places(joined(withoutIndices(target))), last = lastMember(inner), from = last => !last ? [] : structuresOf(last).map(({ body }) => body.slice(declaredIn(body, last.member))).filter(rest => rest[0]?.word === last.member);
        // The list of s->list + i is a part of s if it's an array, and somewhere else if it's a pointer.
        // whole(p->rows[i]) writes the allocation reached through a pointer, whereas
        // whole(&p->rows[i]) writes the structure. Keep the latter if the type is ambiguous.
        const through = (i, last) => nested && !target.some(t => t.word === "&") && target[i + 1]?.word === "[" && structuresOf(last).every(({ body }) => {
            const at = declaredIn(body, last.member);
            if (at < 0) return true;
            const end = body.findIndex(({ word }, k) => k > at && word === "]");
            return body[at - 1]?.word === "*" && body[at + 1]?.word === "[" && end > at && body[end + 1]?.word !== "[";
        });
        const arrays = target.map((_, i) => target.slice(0, i + 1)).filter((list, i) => {
            const last = lastMember(list);
            return from(last).some(rest => rest[1].word === "[") && !through(i, last);
        });
        const all = new Set([inner, ...arrays].flatMap(list => [...places(joined(withoutIndices(objectOf(list))))]));
        if (kind !== "upto") return address && last || arrays.length ? all : own;
        const about = word => given(size, w => w === word), sizes = about("sizeof"), counts = name => sizes.some(list => list.some(({ word }) => word === name)), bare = list => joined(list).replace(/\buint32_t\b|[() ]/g, "");
        // In proofs, sizeof is a number of 32 bits, see wasm32.h.
        if (bare(size) === `sizeof${bare(inner)}`) return own;
        // Nobody knows whether so many bytes are still in the array.
        if (!address || !last) return arrays.length ? all : own;
        const structures = from(last), offsets = about("__builtin_offsetof").map(list => split(list)[1][0].word);
        if (!structures.length || !offsets.includes(last.member)) return all;
        // Without the size of the last member, it ends in front of that. Without a last member, it goes on up to the end.
        const end = offsets.find(name => name !== last.member) ?? (counts(last.member) ? last.member : ""), names = new Set(own);
        let found = false;
        for (const rest of structures) {
            const at = end ? rest.findIndex(({ word }, i) => word === end && /^[[;,:)]$/.test(rest[i + 1]?.word)) : rest.length;
            // This structure has no such end, so it's another one.
            if (at < 0) continue;
            found = true;
            for (const { word } of rest.slice(0, at + counts(end))) if (isName(word)) for (const place of places(`${joined(last.of)} ${last.pointer ? "->" : "."} ${word}`)) names.add(place);
        }
        return found ? names : all;
    }

    /** The names of the parameters that point to a structure with a name, and that name */
    #pointees(name) {
        const heads = (this.#places.get(name) ?? []).map(i => this.#parts[i]).map(p => plain(this.#text.slice(p.start, p.head).split("__CPROVER_")[0]));
        return new Map(heads.flatMap(head => [...head.matchAll(/(\w+) ?\* ?(?:(?:const|restrict) )*(\w+) ?[,)]/g)].map(([, type, parameter]) => [parameter, type])));
    }

    /** The words in the body of each structure and union, its name, and which of both it is */
    #structures() {
        return this.#bodies ??= (() => {
            const list = [...words(this.#text)], found = [], open = [];
            for (const [i, { word }] of list.entries()) {
                if (word === "{") open.push(i);
                if (word !== "}") continue;
                const from = open.pop(), before = list.slice(Math.max(0, from - 12), from).map(w => w.word).join(" ");
                const kind = before.match(/\b(struct|union)( __attribute__ \( \( .* \) \))?( \w+)?$/)?.[1];
                if (kind) found.push({ body: list.slice(from + 1, i), union: kind === "union", name: list[i + 1]?.word });
            }
            return found;
        })();
    }

    /** How many places a function writes according to its promise */
    written(name) { return this.#promised(name).filter(c => c.word === "__CPROVER_assigns").reduce((sum, c) => sum + targets(c.text).length, 0); }

    /** The code of a function, without its promise and what its loops write */
    body(name) {
        return (this.#places.get(name) ?? []).map(i => this.#parts[i]).map(p => replaced(this.#text.slice(p.head, p.end), (word, clause) => word === "__CPROVER_assigns" ? "" : clause)).join(" ");
    }

    /** What the code of a function changes itself, and the functions without a promise that it calls. What those with a promise change isn't in this. */
    changed(name, promised, fact) {
        const { own, through } = this.#changed(name, promised, [], fact);
        // Constants of an enum can be in the arguments of a function that nobody knows, and types in front of a pointer.
        return new Set([...own, ...through].filter(place => !(this.#places.get(place.split(".")[0]) ?? [-1]).every(i => /^\s*(typedef|enum)\b/.test(this.#text.slice(this.#parts[i]?.start, this.#parts[i]?.end)))));
    }

    /** The names of the parameters of a function */
    #parameters(name) {
        const part = this.#parts[(this.#places.get(name) ?? []).find(i => this.#parts[i].head < this.#parts[i].end)];
        return part ? given([...words(this.#text.slice(part.start, part.head))], word => word === name).slice(0, 1).flatMap(split).map(list => withoutIndices(list).findLast(({ word }) => isName(word))?.word) : null;
    }

    /** A direct assignment can discard a closed fact by giving its flag an arbitrary value
     *  before anything can read it again. Only match a whole statement immediately followed
     *  by such invalidations, with an unshadowed global flag. Keep all other writes, including
     *  through aliases and inside the right hand side. */
    #discarded(name, flag, list) {
        const at = i => list[i]?.word ?? "";
        if (!flag || !this.#places.has(flag) || !list.some(({ word }) => word === "__CPROVER_havoc_object")) return {};
        const position = list.findIndex(({ word }) => word === flag);
        if (position < 0 || list.findLastIndex(({ word }) => word === flag) !== position || this.#parameters(name)?.includes(flag)) return {};
        const havoc = i => at(i) === "__CPROVER_havoc_object" && at(i + 1) === "(" && at(i + 2) === "&" &&
            isName(at(i + 3)) && at(i + 4) === ")" && at(i + 5) === ";";
        const call = position - 3;
        if (!havoc(call)) return {};
        let end = call - 1;
        while (havoc(end - 5)) end -= 6;
        if (at(end) !== ";") return {};
        let first = end - 1;
        while (first > 0 && !/^[;{}]$/.test(at(first - 1))) first--;
        // This must not be an initializer, a conditional statement or a clause of a for loop.
        const depth = [];
        for (let i = 0; i < first; i++) {
            if (opens(at(i))) depth.push(at(i));
            if (closes(at(i))) depth.pop();
        }
        if (depth.at(-1) !== "{" || !this.#places.has(at(first)) || at(first) === flag) return {};
        const equal = first + (at(first + 1) === "." && isName(at(first + 2)) ? 3 : 1);
        // In "table = data, use();" the call can still see the old flag.
        if (list.slice(equal + 1, end).some(({ word }) => word === ",")) return {};
        return at(equal) === "=" && at(equal + 1) !== "=" ? { equal, call } : {};
    }

    /** The same, apart: what it assigns by its own name, and what it writes through a pointer or into an array. A local pointer stands for all that it was
     *  ever set to. */
    #changed(name, promised, callers, fact, global = fact) {
        const list = [...words(this.body(name))], at = i => list[i]?.word ?? "", isWord = i => /^\w/.test(at(i)), own = new Set(), through = new Set(), leading = new Set(), pointers = new Map();
        const discarded = this.#discarded(name, global, list);
        const back = i => { let depth = 0; do depth += closes(at(i)) - opens(at(i)); while (depth && i-- > 0); return i; }, on = i => { let depth = 0; do depth += opens(at(i)) - closes(at(i)); while (depth && ++i < list.length); return i; };
        // Where the expression begins that ends here, and where the one ends that begins here: a->b[i].c or (*p)[1]
        const first = i => {
            for (;;) {
                while (closes(at(i))) i = back(i) - 1;
                if (!isWord(i)) return i + 1;
                if (at(i - 1) === ".") i -= 2;
                else if (at(i - 1) === ">" && at(i - 2) === "-") i -= 3;
                else return i;
            }
        }, last = i => {
            if (opens(at(i))) i = on(i);
            for (;;) {
                if (at(i + 1) === "[") i = on(i + 1);
                else if (at(i + 1) === ".") i += 2;
                else if (at(i + 1) === "-" && at(i + 2) === ">") i += 3;
                else return i;
            }
        };
        const about = (from, to) => places(joined(withoutIndices(list.slice(from, to))));
        // Whether this is in a declaration, like *q in "int *p = a, *q = b". No other statement begins with two words, or with a word and "*".
        const declares = i => {
            while (i > 0 && !/^[;{(}]$/.test(at(i - 1))) i = closes(at(i - 1)) ? back(i - 1) : i - 1;
            return isWord(i) && !/^(return|else|do|case|goto)$/.test(at(i)) && (isWord(i + 1) || at(i + 1) === "*");
        };
        const change = (from, to) => {
            let stars = from;
            while (at(stars - 1) === "*") stars--;
            // It doesn't write to what p leads to.
            const ends = list.slice(from, to).flatMap(({ word }, i) => word === "[" || word === "-" && at(from + i + 1) === ">" ? [from + i] : []);
            if (stars < from && !declares(stars) || list.slice(from, to).some(({ word }) => word === "*")) ends.push(to);
            for (const place of about(from, to)) (ends.length ? through : own).add(place);
            // It goes through the pointers in front of each "->" and "[", and those behind "*".
            for (const end of ends) for (const place of about(from, end)) leading.add(place);
            return ends.includes(to);
        };
        let clear = -1;
        for (let i = 0; i < list.length; i++) {
            const two = at(i) + (list[i + 1]?.at === list[i].at + 1 ? at(i + 1) : ""), three = two + (list[i + 2]?.at === list[i].at + 2 ? at(i + 2) : "");
            if (two === "++" || two === "--") {
                if (isWord(i - 1) && !keywords.has(at(i - 1)) || closes(at(i - 1)) && at(i - 1) !== "}") change(first(i - 1), i);
                else {
                    let from = i + 2;
                    while (at(from) === "*") from++;
                    change(from, last(from) + 1);
                }
                i++;
            } else if (/^[<>]{2}=$/.test(three) || /^[-+*\/%&|^]=$/.test(two) || at(i) === "=" && two !== "==" && !/^[=!<>]$/.test(list[i - 1]?.at === list[i].at - 1 ? at(i - 1) : "")) {
                const from = first(i - 1), begin = /^[<>]{2}=$/.test(three) ? i + 3 : at(i) === "=" ? i + 1 : i + 2;
                // { .member = ... }
                if (at(from - 1) === "." || at(from) === ".") { i = begin - 1; continue; }
                // A new local structure has no previous value. For a closed fact, allow just
                // "Type d = { ... }; fact = 0;" before a check establishes the fact. Keep looking
                // at the initializer itself, at all later assignments, and through every alias.
                const freshName = () => fact && from === i - 1 && at(i) === "=" && declares(from) &&
                    !this.#places.has(at(from)) && !this.#parameters(name)?.includes(at(from));
                const local = at(begin) === "{" && /^[;{]$/.test(at(from - 2)) && freshName();
                const next = local && on(begin) + 1;
                const reset = local && [";", fact, "=", "0", ";"].every((s, k) => at(next + k) === s) &&
                    !list.slice(begin, next).some(({ word }) => word === at(from));
                if (reset) clear = next + 2;
                // In "Item *const items = p->items", the local name may match a parameter in
                // another promise. Initializing the pointer leaves the array alone. Still
                // record the alias below and follow writes through it.
                const alias = at(from - 1) === "const" && at(from - 2) === "*" && freshName();
                const star = !alias && !reset && i !== clear && i !== discarded.equal && change(from, i);
                let end = begin;
                for (; end < list.length && at(end) !== ";" && at(end) !== "," && !closes(at(end)); end++) if (opens(at(end))) end = on(end);
                if (at(i) === "=" && !star) for (const to of about(from, i)) {
                    // With p = &place, p->x is a member of the place itself. With p = q or p = &q[i], it's one of what q leads to.
                    const from = [...about(begin, end)], itself = at(begin) === "&" && list.slice(begin + 1, end).every(({ word }) => isName(word) || word === "." || word === "(" || word === ")");
                    pointers.set(to, [...pointers.get(to) ?? [], ...from.map(name => ({ name, itself }))]);
                }
                i = begin - 1;
            } else if (at(i + 1) === "(" && isName(at(i)) && !promised(at(i)) &&
                (!/^__(CPROVER_|builtin_(?!mem))/.test(at(i)) || at(i) === "__CPROVER_havoc_object" && i !== discarded.call)) {
                // Without its code, a function can write to all that its arguments lead to. Those for copies only write to the first one.
                const all = split(list.slice(i + 2, on(i + 1))).map(list => [...places(joined(withoutIndices(list)))]), callee = at(i);
                // Nobody knows which function s->run() is.
                const parameters = [".", ">"].includes(at(i - 1)) || callers.includes(callee) ? null : this.#parameters(callee);
                if (/^(__builtin_)?mem(cpy|move|set)$/.test(callee) || !parameters) for (const place of (/mem(cpy|move|set)$/.test(callee) ? all.slice(0, 1) : all).flat()) { through.add(place); leading.add(place); }
                else {
                    const inside = this.#changed(callee, promised, [...callers, name], undefined, global);
                    for (const place of inside.through) {
                        const [of, member] = place.split("."), i = parameters.indexOf(of);
                        // A place with a member already stays as it is.
                        if (i >= 0) for (const to of all[i] ?? []) {
                            const next = member && !to.includes(".") ? `${to}.${member}` : to;
                            through.add(next);
                            if (next === to || inside.leading.has(place)) leading.add(next);
                        }
                    }
                    for (const place of [...inside.own, ...inside.through]) if (!parameters.includes(place.split(".")[0]) && this.#places.has(place.split(".")[0])) own.add(place);
                }
            }
        }
        // What a pointer leads to can be what another one leads to.
        for (let known = -1; known !== through.size + leading.size;) {
            known = through.size + leading.size;
            for (const place of [...through]) {
                const [of, member] = place.split(".");
                if (leading.has(place)) for (const { name, itself } of pointers.get(place) ?? []) {
                    through.add(name);
                    if (!itself) leading.add(name);
                }
                // A structure with a copy of p->x in it doesn't lead to that before somebody uses the copy.
                if (member && (leading.has(of) || leading.has(place))) for (const { name, itself } of pointers.get(of) ?? []) {
                    const next = name.includes(".") ? name : `${name}.${member}`;
                    through.add(next);
                    if (leading.has(place) || next === name && !itself) leading.add(next);
                    if (leading.has(of) && !itself) leading.add(name);
                }
            }
        }
        return { own, through, leading };
    }

    /** All the conditions behind CLOSED(), including flags in structures. A global condition
     *  can be used anywhere. A parameter such as b->segments belongs only to proofs that
     *  use that function or its promise. A different function can have a different b. */
    facts(name, callees = [], nested = false) {
        let facts = new Map();
        const collect = (text, globals) => {
            for (const list of given([...words(text)], word => word === "fact_about")) {
                // The index chooses an entry of the flag array. Merge the conditions of
                // all its entries, including what their indices read, as for writes().
                const [flag, ...conditions] = split(list), names = [...places(joined(withoutIndices(flag)))];
                if (names.length !== 1) throw new Error(`Expected one flag in CLOSED(): ${joined(flag)}`);
                if (!facts.has(names[0])) facts.set(names[0], new Set());
                const about = facts.get(names[0]);
                for (const place of places(conditions.map(joined).join(" ; "), undefined, nested)) {
                    if (!globals || this.#places.has(place.split(".")[0])) about.add(place);
                }
            }
        };
        if (!name) collect(this.#text, false);
        else {
            if (!this.#globalFacts.has(nested)) {
                collect(this.#text, true);
                this.#globalFacts.set(nested, facts);
                facts = new Map();
            }
            for (const [key, places] of this.#globalFacts.get(nested)) facts.set(key, new Set(places));
            collect(this.slice(name, new Set(callees)), false);
        }
        return facts;
    }

    /** A pointer passed unchanged to another promise doesn't read the whole structure. Keep all member accesses, also those in the
     *  promise of the callee. Only use this when both names match and we know the parameter is a pointer. */
    seen(name, callees, facts) {
        const text = [this.body(name), ...[name, ...callees].map(f => ["requires", "ensures"].map(c => this.promise(f, `__CPROVER_${c}`)).join(" "))].join(" ");
        const owner = new Set([...facts.keys()].filter(x => x.includes(".")).map(x => x.split(".")[0]));
        if (!owner.size) return places(text);
        const first = new Map(callees.map(f => [f, this.#parameters(f)?.[0]])), pointers = this.#pointees(name);
        return places(text, (p, call) => owner.has(p) && pointers.has(p) && (call === "__CPROVER_is_fresh" || first.get(call) === p));
    }

    /** What the facts in a promise are about that only have a name here, and not in the same file with other options. That is what their pointers lead to. Other
     *  arguments and indices only choose a fact: after another number is in them, it's another one. */
    unknown(name, other) {
        const known = other.promise(name), list = [...words(this.promise(name))];
        const facts = new Set(list.map(({ word }) => word).filter(word => word.startsWith("__CPROVER_uninterpreted_") && !known.includes(word)));
        return places([...facts].flatMap(fact => {
            const pointers = this.#pointers(fact);
            return given(list, word => word === fact).flatMap(all => split(all).filter((_, i, { length }) => pointers.length !== length || pointers[i]));
        }).map(argument => joined(withoutIndices(argument))).join(" ; "));
    }

    /** Whether each argument of a function that only has a declaration is a pointer */
    #pointers(name) {
        const part = this.#parts[this.#places.get(name)?.[0]];
        return part ? given([...words(this.#text.slice(part.start, part.end))], word => word === name).slice(0, 1).flatMap(split).map(list => list.some(({ word }) => word === "*" || word === "[")) : [];
    }

    /** Conditions about the returned value that have to be possible, so that each part of the promise says something: another value than 0 for "returned == 0 || a",
     *  and both kinds for "returned ? a : b". The caller has to be able to calculate them, so they can't be about what is behind pointers. */
    ends(name) {
        const all = this.#promised(name).filter(c => c.word === "__CPROVER_ensures").flatMap(c => conditions(c.list)).flatMap(c => c.cases).map(c => c.replaceAll("__CPROVER_return_value", "returned"));
        return [...new Set(all)].filter(c => /\breturned\b/.test(c) && !/__CPROVER_|\*|->|\[/.test(c.replace(/\( \( void \* \) 0 \)|\( & returned \) ->/g, "")));
    }

    /** The static variables of these files, but not the numbers from anything() */
    variables(files) {
        const parts = this.#parts.filter(p => p.head === p.end && files(p.file) && /^static\b/.test(this.#text.slice(p.start, p.end)) && !this.functions.has([...p.names].at(-1)));
        return new Set(parts.flatMap(p => [...p.names]).filter(n => !this.anything.includes(n)));
    }

    /** Which of these variables a function can change with its own code: it writes to one or to a part of it, or takes its address. Promises only
     *  speak about them. An array without an index is an address, too. */
    changes(name, variables) {
        const found = new Set();
        for (const i of this.#places.get(name) ?? []) {
            const { head, end } = this.#parts[i], list = [...words(replaced(this.#text.slice(head, end), () => ";"))], at = i => list[i]?.word ?? "";
            for (const [i, { word }] of list.entries()) {
                if (!variables.has(word) || at(i - 1) === "." || at(i - 1) === ">" && at(i - 2) === "-") continue;
                let j = i + 1, depth = 0;
                for (; depth || at(j) === "[" || at(j) === "."; j++) {
                    if (opens(at(j))) depth++;
                    else if (closes(at(j))) depth--;
                    else if (at(j) === ".") j++;
                }
                // "a == b" compares, "a = b" and "a += b" write. "a < b" and "a <= b" compare, "a <<= b" writes.
                const next = at(j) + at(j + 1) + at(j + 2), writes = /^(=[^=]|[-+*\/%&|^]=|<<=|>>=|\+\+|--)/.test(next);
                let k = i - 1;
                while (at(k) === "(") k--;
                // "&a" is an address, "x & a" and "x && a" aren't.
                const before = at(k) + at(k - 1), address = at(k) === "&" && at(k - 1) !== "&" && list[k].at + 1 === list[k + 1].at;
                if (writes || address || before === "++" || before === "--" || this.#isArray(word) && j === i + 1) found.add(word);
            }
        }
        return found;
    }

    #isArray(name) {
        return (this.#places.get(name) ?? []).some(i => {
            const list = [...words(this.#text.slice(this.#parts[i].start, this.#parts[i].end))].map(w => w.word);
            return list[list.lastIndexOf(name) + 1] === "[";
        });
    }
}
