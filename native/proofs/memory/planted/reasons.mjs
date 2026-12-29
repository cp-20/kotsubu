// Why prove.mjs refuses a function, for the lists of mistakes in this folder
export const gives = "this gives() isn't true", keeps = "keeps() isn't true", number = "the right kind and size of number";
/** A loop or the whole function has a wrong result. */
export const value = /keeps\(\) isn't true after a pass|gives\(\) isn't true at the end/;
/** It calls this function with something wrong. */
export const calls = name => `${name}() is called, but this needs() isn't true`;
/** It changes something that nobody expects. */
export const writes = /changes, but it isn't in writes\(\)|writes\(\) doesn't have everything/;
/** What the proofs of the compiled code say, see ../../../test/prove.mjs */
export const wrong = "is wrong for", silent = "nothing says what";
/** The same for a rounded result, whose proof adds up all errors instead of looking for an example */
export const inexact = "can be wrong by";
/** The same if the result depends on something that the proof hasn't given to the function */
export const elsewhere = "which is no input";
/** It asks for more memory than its entry in the plan has. */
export const request = "the plan has room for this request";
/** Any promise that isn't kept, for mistakes without a reason in the list */
export const some = / this gives\(\)|this needs\(\)|this (?:keeps|promise)|Check ensures clause of contract|:\d+: /;

/** Only an error in the intended proof counts. A limit can also make #print axioms
 *  mention an unfinished proof, which gives a second error at #guard_msgs. */
export function leanRefusal(name, text) {
    const errors = text.split("\n").filter(line => line.startsWith("error: Spec/"));
    const here = `error: ${name.replaceAll(".", "/")}.lean:`;
    if (errors.some(line => !line.startsWith(here) || /maximum recursion depth|heartbeats|timeout|stack overflow|out of memory/i.test(line))) return;
    return errors.filter(line => !line.includes("#guard_msgs")).slice(0, 3).join("\n") || undefined;
}
