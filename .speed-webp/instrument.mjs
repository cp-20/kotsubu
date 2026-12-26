// node instrument.mjs IN.wat OUT.wat OUT.json: count how often each straight piece of code runs. The json has the operations of each piece by kind.
import { readFileSync, writeFileSync } from "node:fs";
const text = readFileSync(process.argv[2], "utf8"); let at = 0;
const parse = () => { const list = []; for (;;) { while (text[at] <= " ") at++; const c = text[at];
    if (c === ";" ) { while (text[at] !== "\n") at++; } else if (c === "(" && text[at + 1] === ";") { at = text.indexOf(";)", at) + 2; } else if (c === "(") { at++; list.push(parse()); } else if (c === ")" || c === undefined) { at++; return list; }
    else if (c === '"') { let e = at + 1; while (text[e] !== '"') e += text[e] === "\\" ? 2 : 1; list.push(text.slice(at, ++e)); at = e; } else { const s = at; while (at < text.length && !" \n\t()".includes(text[at])) at++; list.push(text.slice(s, at)); } } };
const [mod] = parse(), pieces = [];
const kind = o => { if (/^(v128\.load|.*\.load)/.test(o)) return "load"; if (/store/.test(o)) return "store";
    if (/^(local|global|drop|block|loop|if|then|else|br|br_if|br_table|return|nop|unreachable|call|call_indirect|select|memory|i32\.const|i64\.const|f32\.const|f64\.const|v128\.const|param|result|type|local\.)/.test(o)) return o === "select" ? "scalar" : o === "br_if" || o === "if" ? "branch" : /^call/.test(o) ? "call" : /^memory/.test(o) ? "memory" : null;
    if (/^(v128|i8x16|i16x8|i32x4|i64x2|f32x4|f64x2)\./.test(o)) { const p = o.split(".")[1]; if (/dot|mul/.test(p)) return "mul"; if (/shuffle|swizzle|narrow|extend|splat|lane|shl|shr|bitmask/.test(p)) return "shuffle"; return "vector"; }
    return /^(i32|i64|f32|f64)\./.test(o) ? "scalar" : null; };
const jumps = new Set(["br", "br_if", "br_table", "return", "unreachable"]);
const lists = (body, from, name) => { // body: a list with statements from this index on
    const out = body.slice(0, from); let piece = null;
    const begin = () => { piece = { name, ops: {}, loops: 0 }; const k = pieces.push(piece) - 1; out.push(["global.set", "$_c" + k, ["i64.add", ["global.get", "$_c" + k], ["i64.const", "1"]]]); };
    const walk = x => { // counts the operations, and returns whether control can leave here
        let leaves = false; if (!Array.isArray(x)) return false; const o = x[0];
        if (o === "block" || o === "loop") { const i = x.findIndex((y, j) => j && Array.isArray(y) && y[0] !== "result" && y[0] !== "type"); if (i > 0) { const n = lists(x, i, name); x.length = 0; x.push(...n); } return true; }
        if (o === "if") { piece.ops.branch = (piece.ops.branch ?? 0) + 1; for (let i = 1; i < x.length; i++) if (Array.isArray(x[i])) { if (x[i][0] === "then" || x[i][0] === "else") { if (x[i].length > 1) x[i] = lists(x[i], 1, name); } else if (x[i][0] !== "result") walk(x[i]); } return true; }
        const k = kind(o); if (k) piece.ops[k] = (piece.ops[k] ?? 0) + 1;
        if (jumps.has(o)) leaves = true;
        for (let i = 1; i < x.length; i++) leaves = walk(x[i]) || leaves;
        return leaves; };
    let fresh = true; for (const s of body.slice(from)) { if (fresh) begin(); fresh = walk(s); out.push(s); }
    return out; };
for (let i = 0; i < mod.length; i++) if (Array.isArray(mod[i]) && mod[i][0] === "func") { const f = mod[i], from = f.findIndex((y, j) => j > 1 && Array.isArray(y) && !["param", "result", "local", "type", "export", "import"].includes(y[0])); if (from > 0 && !f.some(y => Array.isArray(y) && y[0] === "import")) mod[i] = lists(f, from, f[1]); }
const first = mod.findIndex(x => Array.isArray(x) && x[0] === "func"); mod.splice(first, 0, ...pieces.map((_, k) => ["global", "$_c" + k, ["export", `"_c${k}"`], ["mut", "i64"], ["i64.const", "0"]]));
const write = x => Array.isArray(x) ? "(" + x.map(write).join(" ") + ")\n" : x; writeFileSync(process.argv[3], write(mod)); writeFileSync(process.argv[4], JSON.stringify(pieces)); console.log(pieces.length + " pieces");
