import Lax808846.RamComputes
import Lax321932.WordRAM

/-!
---
title: Time bounds transfer from the Lax word RAM to the ComplexityLib word RAM
type: theorem
---
If a program `p` of the word RAM of `lax-808846` computes a function `f` within a time bound
`T` on a set `D` of admissible inputs at word width `w`, then a single program `q` of the
ComplexityLib word RAM, depending only on `p`, computes `f` on `D` at word width `2w + 2`
within `C (T(x) + 1)` instructions, where `C` depends only on `p`. As in `Simulation`, each
input must fit a source word and each output must have fewer than `2 ^ (2w + 1)` entries.

# Formalization notes

This is the function-level reading of the run-level statement in `Simulation`: the property
`ComputesInTime` of `lax-808846` carries over, with the same function and a time bound larger
by a constant factor. The target program and the constant are chosen before the word width
and the function.
-/

namespace Lax321932.TimeBound

open Lax321932.WordRAM

/-- Every time-bounded computation of `p` is carried out by one target program within a
constant factor of the time bound. -/
axiom computesInTime_transfer (p : Lax808846.Ram.Program) :
    ∃ (r : ℕ) (q : Program r) (C : ℕ),
      ∀ (w : ℕ) (D : Set (List ℕ)) (f : List ℕ → List ℕ) (T : List ℕ → ℕ),
        Lax808846.RamComputes.ComputesInTime w p D f T →
        ∀ x ∈ D, InputFits w x → (f x).length < 2 ^ (2 * w + 1) →
          ∃ n ≤ C * (T x + 1), ExecutesList (2 * w + 2) q (State.init x) (f x) n

end Lax321932.TimeBound
