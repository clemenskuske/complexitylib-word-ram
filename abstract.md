The word RAM of `lax-808846` and the word RAM of cslib-frontier
(formerly ComplexityLib) model the same machine in different ways: the first works with
unsigned words modulo `2 ^ w`, a single memory and separate input and output tapes; the
second has a fixed set of registers, faults on overflow, and receives its input and returns
its output as length-prefixed arrays in memory.

This submission backports the cslib-frontier word RAM, including its list-output semantics, to
Lean `v4.33.0` and proves that the two machines simulate each other. Each direction is a
compiler that is fixed before the word width, together with a proof that it preserves inputs
and list outputs and keeps the running time within a linear bound.

**From `lax-808846` to cslib-frontier.** Every `lax-808846` program `p` compiles to a
cslib-frontier program `q` with a constant `C` such that, for every word width `w`, whenever
`p` outputs `y` on input `x` in time `t`, the program `q` run with word width `2w + 2` returns
`y` on `x` within `C (t + 1)` steps. The input must fit a word of width `w`, and the output
must be shorter than `2 ^ (2w + 1)`. As a corollary, a time bound `T` for computing a function
on `lax-808846` transfers to the time bound `C (T + 1)` on cslib-frontier. The target word is
about twice as wide so that `q` can compute the wrap-around arithmetic of `p` exactly, and so
that the memory of `p` and the output array fit side by side.

**From cslib-frontier to `lax-808846`.** Every cslib-frontier program `q` with `r` registers
compiles to a `lax-808846` program `p` with constants `c` and `C` such that, whenever `q`
returns the list `y` on an input `x` that fits width `w` after `n` steps, the program `p` run
with word width `w + c` outputs `y` on `x` within `C (n + |y| + w + 1)` steps. The term `|y|`
is needed because `p` writes its output one word per step. The term `w` pays for
recovering the word width, which `lax-808846` cannot read directly. The input is read through
indexed access as it is needed, so no term in the input length appears.
