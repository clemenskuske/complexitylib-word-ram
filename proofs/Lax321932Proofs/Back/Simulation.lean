import Lax321932Proofs.Back.Prologue
import Lax321932.BackwardSimulation
import Mathlib.Tactic.Linarith

/-!
The backward simulation: every step of a ComplexityLib program is simulated by its block,
every run by the concatenated blocks, and a halt with a result array by the output routine.
-/

namespace Lax321932Proofs.Back

open Lax321932.WordRAM

variable {r W B w : ℕ} {x : List ℕ} {q : Program r}

theorem put_eq {d y : Data r} {i : Fin r} {v : ℕ} (h : d.put w i v = some y) :
    v < 2 ^ w ∧ d.set i v = y := by
  unfold Data.put at h
  split at h
  · exact ⟨‹_›, Option.some.inj h⟩
  · cases h

/-- One source step. -/
theorem sim_step (hG : Geo r W B w) (hx : InputFits w x) {t u : State r} {m : ℕ → ℕ}
    {J : List ℕ} (hR : Rel B w x t.data m x []) (hn : Next w q t u) :
    Step W B w x q (P + K * t.pc) m J (P + K * u.pc) u.data := by
  obtain ⟨pc, dt⟩ := t
  simp only [Next, step] at hn
  rcases h : q[pc]? with _ | ins
  · rw [h] at hn; cases hn
  have hi : pc < q.length := (List.getElem?_eq_some_iff.1 h).1
  have hqi : q[pc] = ins := (List.getElem?_eq_some_iff.1 h).2
  rw [h] at hn
  cases ins with
  | op o =>
    cases he : o.eval w dt with
    | none => simp only [he] at hn; cases hn
    | some y =>
      simp only [he, Outcome.next.injEq] at hn
      subst hn
      cases o with
      | const dd v =>
        obtain ⟨hv, rfl⟩ := put_eq he
        exact block_const hG hi hqi hv hR
      | copy dd s =>
        simp only [Op.eval, Option.some.injEq] at he
        subst he
        exact block_copy hG hi hqi hR
      | alu f dd args =>
        cases f with
        | bin f =>
          have he' : dt.put w dd (f.eval (dt.regs (args (0 : Fin 2)))
            (dt.regs (args (1 : Fin 2)))) = some y := he
          obtain ⟨hv, rfl⟩ := put_eq he'
          exact block_bin hG hi hqi hv hR
        | width =>
          have he' : dt.put w dd w = some y := he
          obtain ⟨-, rfl⟩ := put_eq he'
          exact block_width hG hi hqi hR
      | load dd a =>
        simp only [Op.eval, Option.some.injEq] at he
        subst he
        exact block_load hG hx hi hqi hR
      | store a s =>
        simp only [Op.eval, Option.some.injEq] at he
        subst he
        exact block_store hG hi hqi hR
  | jump t =>
    simp only [Outcome.next.injEq] at hn
    subst hn
    exact block_jump hi hqi hR
  | branch c t =>
    simp only [Outcome.next.injEq] at hn
    subst hn
    cases c with
    | eq a b =>
      have := block_eq (J := J) hG hi hqi hR
      by_cases hc : dt.regs a = dt.regs b
      · simpa [Cond.Holds, hc] using this
      · simpa [Cond.Holds, hc] using this
    | lt a b =>
      have := block_lt (J := J) hG hi hqi hR
      by_cases hc : dt.regs a < dt.regs b
      · simpa [Cond.Holds, hc] using this
      · simpa [Cond.Holds, hc] using this
  | halt a => cases hn
  | rand a b => cases hn

/-- A source run of `n` steps. -/
theorem sim_runs (hG : Geo r W B w) (hx : InputFits w x) {s t : State r} {n : ℕ}
    (h : Runs w q s t n) {J : List ℕ} :
    ∀ m, Rel B w x s.data m x [] → ∃ m' k, k ≤ K * n ∧
      Reach W (compile q) ⟨P + K * s.pc, m, x, J, []⟩ ⟨P + K * t.pc, m', x, J, []⟩ k ∧
      Rel B w x t.data m' x [] := by
  induction h with
  | refl => exact fun m hR => ⟨m, 0, by omega, .refl _, hR⟩
  | tail _ _ _ _ hn ih =>
    intro m hR
    obtain ⟨m₁, k₁, hk₁, h₁, hR₁⟩ := ih m hR
    obtain ⟨m₂, k₂, hk₂, h₂, hR₂⟩ := sim_step (J := J) hG hx hR₁ hn
    exact ⟨m₂, k₁ + k₂, by rw [Nat.mul_succ]; omega, h₁.trans h₂, hR₂⟩

/-- The final state of a source run halts with a `halt` instruction. -/
theorem halt_of_step {t : State r} {v : ℕ} (h : step w q t = .halt v) :
    ∃ a, t.pc < q.length ∧ ∃ hi : t.pc < q.length, q[t.pc] = .halt a ∧ v = t.data.regs a := by
  simp only [step] at h
  rcases e : q[t.pc]? with _ | ins
  · rw [e] at h; cases h
  · obtain ⟨hi, hq⟩ := List.getElem?_eq_some_iff.1 e
    rw [e] at h
    cases ins with
    | op o =>
      cases he : o.eval w t.data <;> simp only [he] at h <;> cases h
    | jump => cases h
    | branch => cases h
    | halt a =>
      simp only [Outcome.halt.injEq] at h
      exact ⟨a, hi, hi, hq, h.symm⟩
    | rand => cases h

theorem compile_simulates (hx : InputFits w x) {y : List ℕ} {n : ℕ}
    (h : ExecutesList w q (State.init x) y n) :
    ∃ t ≤ (4 * wc r + 60) * (n + y.length + w + 1),
      Lax808846.Ram.RunsTo (w + wc r) (compile q) x y t := by
  obtain ⟨t, m, v, hr, hh, ho, hf, rfl⟩ := h
  have hG := geo r w
  obtain ⟨m₀, n₀, hn₀, h₀, hR₀⟩ := prologue_run (q := q) w hx
  obtain ⟨m₁, k₁, hk₁, h₁, hR₁⟩ := sim_runs (J := x) hG hx hr m₀ hR₀
  obtain ⟨a, -, hi, hqa, rfl⟩ := halt_of_step hh
  have hlen : y.length = t.data.mem (t.data.regs a) := by rw [← ho]; simp [outputList]
  have hfit : t.data.regs a + t.data.mem (t.data.regs a) < 2 ^ w := by
    have : Fits w (t.data.regs a + y.length) := hf
    rw [hlen] at this; exact this
  obtain ⟨mf, n₂, hn₂, h₂⟩ := halt_run (J := x) hG hx hi hqa hR₁ hfit
  have hall := (h₀.trans h₁).trans h₂
  refine ⟨n₀ + k₁ + n₂ + 1, ?_, n₀ + k₁ + n₂, _, hall, ?_, ho, ?_⟩
  · have hK : K * m = 11 * m := rfl
    rw [hlen]
    have : 4 * wc r ≤ 4 * wc r * (m + 1 + t.data.mem (t.data.regs a) + w + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul]
    nlinarith
  · simp only [Lax808846.Ram.step, compile_output q (show 27 < 28 by decide)]
    rfl
  · simp only [Lax808846.Ram.terminalCost, compile_length]
    rw [if_pos (by omega)]

/--
---
conclusion: Lax321932.BackwardSimulation.backward_simulation
---
The compiled program `compile q` simulates `q` block by block after a prologue that computes
its layout and the source word width.

# Proof strategy

The target runs at width `W = w + c` with `c = 15 + r`. Fixed cells below `14` hold
constants and scratch, cell `14 + i` holds register `i`, and source memory cell `a` lives at
`B + a` with `B = 2 ^ (W - 1)`, stored as `v + 1` once written and as `0` while untouched, in
which case reading it falls back to `inputLength` or `inputLoad`. A relation `Rel` between
source data and target memory is established by the prologue (`4 W + 9` instructions, a loop
halving `2 ^ W - 1` to find `W`) and preserved by every block of at most `K = 11`
instructions. Since a successful source run never overflows `w` bits, the target's arithmetic
modulo `2 ^ W` is exact; `or`, `xor`, `mod`, `>>>` and both comparisons use the
constant-cost encodings over `and`, `sub`, `div`, `mul` and `shiftl`, with the identities
`x + y = (x ^^^ y) + 2 (x &&& y)` and `(x ||| y) + (x &&& y) = x + y`. The source `halt`
jumps to an output routine that writes the result array in at most `16` instructions per
entry. Summing gives at most `(4 c + 60) (n + |y| + w + 1)` instructions.

# Attribution

The compiler and its correctness proof are new to this submission. The source machine is the
word RAM of cslib-frontier by Erik Demaine and Samuel Schlesinger, backported in
`Lax321932.WordRAM`; the constant-cost encodings of the derived operations are the ones
listed in the formalization notes of `lax-808846`.
-/
theorem backward_simulation {r : ℕ} (q : Program r) :
    ∃ (p : Lax808846.Ram.Program) (c C : ℕ),
      ∀ (w : ℕ) (x y : List ℕ) (n : ℕ),
        InputFits w x →
        ExecutesList w q (State.init x) y n →
        ∃ t ≤ C * (n + y.length + w + 1), Lax808846.Ram.RunsTo (w + c) p x y t :=
  ⟨compile q, wc r, 4 * wc r + 60, fun _ _ _ _ hx h => compile_simulates hx h⟩

end Lax321932Proofs.Back
