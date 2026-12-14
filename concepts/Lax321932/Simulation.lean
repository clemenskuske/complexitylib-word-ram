import Lax808846.Ram
import Lax321932.WordRAM

/-!
---
title: The ComplexityLib word RAM simulates the Lax word RAM
type: theorem
---
Every program `p` of the word RAM of `lax-808846` can be compiled into a single program `q`
of the ComplexityLib word RAM that computes the same list-valued outputs with a
constant-factor time overhead.

Precisely: there are a number of registers, a program `q` and a constant `C`, all depending
only on `p`, such that for every word width `w` and every input `x` whose length and entries
are below `2 ^ w`, the following holds. If `p`, started on `x` at word width `w`, halts after
`t` executed instructions with output `y`, and `y` has fewer than `2 ^ (2w + 1)` entries,
then `q`, started on the same input `x` at word width `2w + 2`, returns the list `y` after at
most `C (t + 1)` instructions.

# Formalization notes

The program `q` is chosen before the word width, as in the uniformity convention of
`lax-808846`: it reads the word width at run time rather than having it built in.

The target runs at the larger width `2w + 2` because the ComplexityLib machine faults on
overflow while the source machine wraps around modulo `2 ^ w`: a product of two `w`-bit words
needs `2w` bits before it is reduced, and the simulated memory, the input and the output must
fit into the target's address space.

The two hypotheses on sizes are the natural ones. The source machine reduces oversized input
entries modulo `2 ^ w`, while the target machine receives them unchanged, so the input must
fit the source word. The source output tape is unbounded, while the target output is an
array in memory whose last address must fit a target word; `y.length < 2 ^ (2w + 1)` is half
of the target address space.

The count `t` is the source's own instruction count `RunsTo`, which charges a final `halt`
or exhausted `read` and charges nothing for running past the program. The `+ 1` accounts for
the target's own final `halt`, which a source run of zero instructions also needs.
-/

namespace Lax321932.Simulation

open Lax321932.WordRAM

/-- One target program, independent of the word width, reproduces every run of `p` whose
input fits a source word and whose output fits the target address space, with at most
`C (t + 1)` instructions for a source run of `t` instructions. -/
axiom forward_simulation (p : Lax808846.Ram.Program) :
    ∃ (r : ℕ) (q : Program r) (C : ℕ),
      ∀ (w : ℕ) (x y : List ℕ) (t : ℕ),
        InputFits w x →
        y.length < 2 ^ (2 * w + 1) →
        Lax808846.Ram.RunsTo w p x y t →
        ∃ n ≤ C * (t + 1), ExecutesList (2 * w + 2) q (State.init x) y n

end Lax321932.Simulation
