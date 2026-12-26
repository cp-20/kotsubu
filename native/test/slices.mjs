// The formulas that one proof uses, as a file of its own. The proof runs with nothing else of formulas.mjs. So as long as
// this file, the compiled code and our tools stay the same, its result does, too, and prove-all.mjs keeps it.
//
//   slices.mjs FILE...   a hash of these files of this directory and of all others that they name, for prove.sh
//
// The file has the statements at the top of formulas.mjs which declare a name that the proof mentions, directly or not. It
// doesn't matter what the name belongs to there: if a property has the name of a function, the file has more than it needs
// to. If something is missing, the proof stops there, because JavaScript doesn't know the name.
//
// A table can change while the file is loaded, for example in a loop at the top. So with a table, there are also all
// statements that run then and mention it, directly or not. All lines keep their numbers.
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import ts from "typescript";

/** These only keep the function that they get, together with its cases. Nothing runs it while the file is loaded. */
const KEEP = ["proof", "casesOf"];
/** Every proof is in the first list, and what some of them rely on in the second one. No proof needs the others. */
const LISTS = ["PROOFS", "RELIES"];
/** With these, a result could depend on something that nobody sees here. */
const OUTSIDE = ["process", "globalThis", "Date", "performance", "crypto", "fetch", "require", "eval", "Function"];

export const hash = x => createHash("sha256").update(JSON.stringify(x, (_, value) => value instanceof Map ? [...value] : value)).digest("hex");

const printer = ts.createPrinter({ removeComments: true });

/** Calculations whose result is a number or a text, whatever they get */
const PLAIN = ["Plus", "Minus", "Asterisk", "AsteriskAsterisk", "Slash", "Percent", "LessThanLessThan", "GreaterThanGreaterThan", "Ampersand", "Bar"]
    .map(name => ts.SyntaxKind[`${name}Token`]);

const isPlain = node => ts.isNumericLiteral(node) || ts.isStringLiteral(node) || ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken
    || ts.isBinaryExpression(node) && PLAIN.includes(node.operatorToken.kind);
const isFunction = node => ts.isArrowFunction(node) || ts.isFunctionExpression(node);

/** The names that a pattern such as [a, { b, c: d }] gives values to */
const declaredBy = name => ts.isIdentifier(name) ? [name.text] : name.elements.filter(x => !ts.isOmittedExpression(x)).flatMap(x => declaredBy(x.name));

/** All names in a part of a file, except for one part of that */
function namesIn(node, except = null) {
    const names = new Set(), enter = part => {
        if (part === except) return;
        if (ts.isIdentifier(part)) names.add(part.text);
        ts.forEachChild(part, enter);
    };
    enter(node);
    return names;
}

/** The function that a statement like proof(subject, cases, function* name() { ... }) only keeps, see KEEP */
function keptBy(node) {
    let call = ts.isExpressionStatement(node) ? node.expression : null;
    // PROOFS.push(...casesOf(subject, cases, function* name() { ... }, other))
    if (call && ts.isCallExpression(call) && call.arguments.length === 1 && ts.isSpreadElement(call.arguments[0])) call = call.arguments[0].expression;
    return call && ts.isCallExpression(call) && KEEP.includes(call.expression.text) ? call.arguments.find(x => ts.isFunctionExpression(x) && x.name) ?? null : null;
}

/** Where another file finds one of this directory */
const urlOf = name => new URL(name, import.meta.url).href;

/** formulas.mjs, or a file like that. Each statement at its top has the names in it. runs: those in the part that runs while
 * the file is loaded, or null. isTable: whether what it declares can change. */
export class Formulas {
    #text;
    #statements = [];
    #imports = [];
    #declared = new Map();
    #proofs = new Map();
    #changes = null;

    constructor(text) {
        const file = ts.createSourceFile("formulas.mjs", this.#text = text, ts.ScriptTarget.Latest, false, ts.ScriptKind.JS);
        const refuse = (node, reason) => { throw new Error(`formulas.mjs has ${reason}, which slices.mjs doesn't know: ${node.getText(file).slice(0, 100)}`); };
        if (file.parseDiagnostics.length) throw new Error(`formulas.mjs: ${file.parseDiagnostics[0].messageText}`);
        for (const node of file.statements) {
            const start = node.getStart(file), { end } = node;
            if (ts.isImportDeclaration(node)) {
                const from = node.moduleSpecifier.text, { name, namedBindings } = node.importClause ?? {};
                if (!/^\.\/[\w-]+\.mjs$/.test(from)) refuse(node, "an import from elsewhere");
                if (name || !namedBindings) refuse(node, "an import without names");
                const names = ts.isNamespaceImport(namedBindings) ? [[namedBindings.name.text, "*"]] : namedBindings.elements.map(x => [x.name.text, (x.propertyName ?? x.name).text]);
                this.#imports.push({ start, end, from: from.slice(2), names });
                continue;
            }
            const kept = keptBy(node), names = namesIn(node), statement = { start, end, text: printer.printNode(ts.EmitHint.Unspecified, node, file), names, runs: null, isTable: false };
            for (const name of OUTSIDE) if (names.has(name)) refuse(node, name);
            if (/\bimport\b|\bMath\.random\b/.test(statement.text)) refuse(node, "import() or Math.random");
            let declares = [];
            if (ts.isVariableStatement(node)) {
                const { declarations, flags } = node.declarationList;
                declares = declarations.flatMap(x => declaredBy(x.name));
                statement.isTable = !(flags & ts.NodeFlags.Const) || declarations.some(({ initializer: x }) => !isPlain(x) && !isFunction(x));
            } else if (ts.isClassDeclaration(node)) {
                declares = [node.name.text];
                statement.isTable = true;
            } else if (ts.isFunctionDeclaration(node)) declares = [node.name.text];
            else if (ts.isExportDeclaration(node) || ts.isExportAssignment(node)) refuse(node, "an export without a declaration");
            else statement.runs = namesIn(node, kept);
            if (statement.isTable) statement.runs = names;
            for (const name of declares) this.#declared.set(name, statement);
            // Several calls can have a function with this name.
            if (kept) this.#proofs.set(kept.name.text, [...this.#proofs.get(kept.name.text) ?? [], statement]);
            this.#statements.push(statement);
        }
    }

    /** For each table, the statements that may change it while the file is loaded */
    get #changing() {
        if (this.#changes) return this.#changes;
        const changes = this.#changes = new Map();
        for (const statement of this.#statements) if (statement.runs) {
            for (const x of this.#reached(statement.runs)) if (x.isTable && x !== statement) changes.set(x, [...changes.get(x) ?? [], statement]);
        }
        return changes;
    }

    /** The statements which these names lead to, directly or not */
    #reached(names) {
        const found = new Set(), enter = names => { for (const name of names) if (this.#declared.has(name)) found.add(this.#declared.get(name)); };
        enter(names);
        for (const { names } of found) enter(names); // It grows meanwhile.
        return found;
    }

    /** Only these statements and names with all that they use, as the text of a file, and a hash that ignores comments */
    #slice(start, names) {
        const found = new Set([...start, ...this.#reached(names)]), lists = LISTS.map(name => this.#declared.get(name));
        for (const statement of found) {
            for (const x of this.#reached(statement.names)) found.add(x);
            if (statement.isTable && !lists.includes(statement)) for (const x of this.#changing.get(statement) ?? []) found.add(x);
        }
        const used = new Set([...found].flatMap(x => [...x.names])), key = [];
        let text = "", at = 0;
        const skip = to => {
            text += this.#text.slice(at, to).replace(/[^\n]+/g, "");
            at = to;
        };
        for (const part of [...this.#imports, ...this.#statements].sort((a, b) => a.start - b.start)) {
            skip(part.start);
            if (part.from) {
                const names = part.names.filter(([name]) => used.has(name)), all = names.find(([, other]) => other === "*");
                key.push([part.from, names]);
                if (names.length) text += `import ${all ? `* as ${all[0]}` : `{ ${names.map(([name, other]) => `${other} as ${name}`).join(", ")} }`} from "${urlOf(part.from)}";`;
            } else if (found.has(part)) {
                key.push(part.text);
                text += this.#text.slice(at, part.end);
                at = part.end;
            }
        }
        return { text, key: hash(key) };
    }

    /** The names of all functions that have proofs */
    get functions() { return [...this.#proofs.keys()]; }

    /** The file with the proofs that have this function */
    proof(name) {
        if (!this.#proofs.has(name)) throw new Error(`formulas.mjs has no proof with the function ${name}`);
        return this.#slice(this.#proofs.get(name), ["PROOFS"]);
    }

    /** The file with these names, for somebody who imports them */
    names(names) {
        const missing = names.filter(name => !this.#declared.has(name));
        if (missing.length) throw new Error(`formulas.mjs doesn't declare ${missing}`);
        return this.#slice([], names);
    }
}

const textOf = name => readFileSync(join(import.meta.dirname, name), "utf8");

/** What a file imports from formulas.mjs */
export const importsOf = text => [...text.matchAll(/^import \{([^}]*)\} from "\.\/formulas\.mjs";$/gm)].flatMap(([, names]) => names.split(",").map(x => x.trim().split(" as ")[0]).filter(Boolean));

/** The text of a file of this directory for another place, with another file instead of formulas.mjs */
export const moved = (text, formulas) => text.replace(/^(import [^;]*? from )"\.\/([\w-]+\.mjs)";$/gm, (_, start, name) => `${start}"${name === "formulas.mjs" ? formulas : urlOf(name)}";`);

/** These files of this directory, and all others that a text in one of them names: what it imports, starts or reads */
export function filesOf(names, except = []) {
    const found = new Set(names);
    for (const name of found) if (name.endsWith(".mjs")) { // It grows meanwhile.
        for (const [, other] of textOf(name).matchAll(/["'`](?:\.\/)?([\w-]+\.\w+)["'`]/g)) {
            if (!except.includes(other) && existsSync(join(import.meta.dirname, other))) found.add(other);
        }
    }
    return [...found].sort();
}

/** One hash of files */
export const keyOf = names => hash(names.map(name => [name, textOf(name)]));

/** The parts of a compiled module, see Module in symbolic.mjs */
export class Code {
    #module; #functions; #hashes = new Map(); #data = null;

    constructor(module) {
        this.#module = module;
        this.#functions = new Map(module.all);
    }

    /** What everything can read: all of the module except for its functions, such as static data and where it is */
    get data() { return this.#data ??= hash({ ...this.#module, seen: null }); }

    #function(name) {
        // The numbers of types depend on all other functions. The parameters and the result are there as well.
        if (!this.#hashes.has(name)) this.#hashes.set(name, hash(this.#functions.get(name)?.filter(x => x[0] !== "type") ?? null));
        return this.#hashes.get(name);
    }

    /** These functions, as a hash */
    of(names) { return hash([this.data, [...names].sort().map(name => [name, this.#function(name)])]); }

    /** All of it */
    get all() { return this.of(this.#functions.keys()); }
}

if (import.meta.main) console.log(keyOf(filesOf(process.argv.slice(2))));
