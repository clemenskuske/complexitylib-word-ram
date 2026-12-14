import Lax808846.Ram
import Lax321932.WordRAM

/-!
---
title: The Lax word RAM simulates the ComplexityLib word RAM
type: theorem
---
Every program `q` of the ComplexityLib word RAM can be compiled into a single program `p` of
the word RAM of `lax-808846` that computes the same list-valued outputs, with a time overhead
linear in the number of instructions of `q`, the length of the output and the word width.

Precisely: there are a program `p` and constants `c` and `C`, all depending only on `q`, such
that for every word width `w` and every input `x` whose length and entries are below `2 ^ w`,
the following holds. If `q`, started on `x` at word width `w`, returns the list `y` after `n`
instructions, then `p`, started on the same input `x` at word width `w + c`, halts with
output `y` after at most `C (n + |y| + w + 1)` instructions.

# Formalization notes

The program `p` is chosen before the word width, as in the uniformity convention of
`lax-808846`. It runs at the slightly larger width `w + c`: its memory has to hold a constant
number of working cells, among them the registers of `q`, beside the `2 ^ w` memory cells
that `q` can address. The constant `c` grows with the number of registers of `q`.

The input hypothesis is ComplexityLib's own `InputFits`. Without it, `q` could load an
oversized input entry into a register, since loads are not checked, and compute with numbers
that no word of either machine holds.

The output term cannot be avoided: `q` returns its output as an array already in memory,
possibly the input itself after a single instruction, while `p` writes one output entry per
instruction. The width term pays for the instruction of `q` that reads the word width `w`:
the `lax-808846` machine has no such instruction, so `p` recovers its width once, in time
linear in it. The `+ 1` makes the bound meaningful when every other term vanishes.
No term in the input length is needed: `p` reads the input through indexed access, so a
program `q` that inspects only part of its input is simulated in time independent of the
input length.

A run of `q` that faults or does not halt is not covered, and nothing is claimed about it.
-/

namespace Lax321932.BackwardSimulation

open Lax321932.WordRAM

/-- One `lax-808846` program, independent of the word width, reproduces every list-returning
run of `q` on an input that fits a word, with at most `C (n + |y| + w + 1)` instructions for a
run of `n` instructions with output `y`. -/
axiom backward_simulation {r : ℕ} (q : Program r) :
    ∃ (p : Lax808846.Ram.Program) (c C : ℕ),
      ∀ (w : ℕ) (x y : List ℕ) (n : ℕ),
        InputFits w x →
        ExecutesList w q (State.init x) y n →
        ∃ t ≤ C * (n + y.length + w + 1), Lax808846.Ram.RunsTo (w + c) p x y t

end Lax321932.BackwardSimulation
