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
/** Any promise that isn't kept, for mistakes without a reason in the list */
export const some = / this gives\(\)|this needs\(\)|this (?:keeps|promise)|Check ensures clause of contract|:\d+: /;
