The word RAM of `lax-808846` and the word RAM of cslib-frontier
(formerly ComplexityLib) model the same machine in different ways: the first works with
unsigned words modulo `2 ^ w`, a single memory and separate input and output tapes; the
second has a fixed set of registers, faults on overflow, and receives its input and returns
its output as length-prefixed arrays in memory.

This submission backports the cslib-frontier word RAM, including its list-output semantics, to
Lean `v4.33.0` and proves that it simulates the `lax-808846` RAM with constant overhead. Every
`lax-808846` program `p` compiles to a cslib-frontier program `q` with a constant `C`
such that, for every word width `w`, whenever `p` outputs `y` on input `x` in time `t`, the
program `q` run with word width `2w + 2` returns `y` on `x` within `C (t + 1)` steps. The
input must fit a word of width `w`, and the output must be shorter than `2 ^ (2w + 1)`. As a
corollary, a time bound `T` for computing a function on `lax-808846` transfers to
the time bound `C (T + 1)` on cslib-frontier.

The compiler places the source memory and the output array in disjoint regions of the
target memory, which is why the target word is about twice as wide. It reduces each
instruction's fields modulo `2 ^ w` in a prologue that does not depend on the input, and
then replaces each source instruction by a block of at most twelve target instructions.
