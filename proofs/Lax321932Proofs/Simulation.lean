import Lax321932Proofs.Prologue
import Lax321932.Simulation
import Lax321932.TimeBound

/-!
The forward simulation: every source step is carried out by its block, every way the source
stops leads to the final `halt`, and the output array then holds the source output tape.
-/

namespace Lax321932Proofs

open Lax321932.WordRAM Compiler
open Lax808846.Ram (setCell)

variable {p : SProgram} {w : ℕ} {x : List ℕ} {s : Lax808846.Ram.State}
  {d : Data (nregs p.length)}

/-- A step never shortens the output tape. -/
theorem step_out_le {s' : Lax808846.Ram.State} (h : Lax808846.Ram.step w p s = some s') :
    s.out.length ≤ s'.out.length := by
  unfold Lax808846.Ram.step at h
  cases hp : p[s.pc]? with
  | none => simp [hp] at h
  | some ins =>
    rw [hp, Option.bind_some] at h
    cases ins <;> simp only [Lax808846.Ram.Instr.effect, Option.some.injEq,
      reduceCtorEq] at h <;> try (subst h; simp)
    -- `read`
    cases hi : s.inp.head? <;> simp [hi] at h
    subst h; simp

/-- A run never shortens the output tape. -/
theorem run_out_le {k : ℕ} {s₀ s : Lax808846.Ram.State}
    (h : Lax808846.Ram.run w p k s₀ = some s) : s₀.out.length ≤ s.out.length := by
  induction k generalizing s₀ with
  | zero => cases h; exact le_rfl
  | succ k ih =>
    simp only [Lax808846.Ram.run] at h
    cases h₁ : Lax808846.Ram.step w p s₀ with
    | none => simp [h₁] at h
    | some s₁ =>
      rw [h₁, Option.bind_some] at h
      exact (step_out_le h₁).trans (ih h)

theorem pc_lt_of_step {s' : Lax808846.Ram.State} (h : Lax808846.Ram.step w p s = some s') :
    s.pc < p.length := by
  unfold Lax808846.Ram.step at h
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

/-- **One source step**, carried out by its block. -/
theorem sim_step (hR : Rel p w x s d) (hx : x.length < 2 ^ w) (hxv : ∀ v ∈ x, v < 2 ^ w)
    {s' : Lax808846.Ram.State} (hs : Lax808846.Ram.step w p s = some s')
    (hout : 2 * 2 ^ w + s'.out.length < 2 ^ (2 * w + 2)) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨label p s.pc, d⟩ ⟨label p s'.pc, d'⟩ m ∧
      Rel p w x s' d' := by
  have hi := pc_lt_of_step hs
  rw [label_of_le p hi.le]
  unfold Lax808846.Ram.step at hs
  rw [List.getElem?_eq_getElem hi, Option.bind_some] at hs
  cases hp : p[s.pc] with
  | set a v =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_set hi hp rfl hR hx
  | load a b =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_load hi hp hR hx
  | store a b =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_store hi hp hR hx
  | add a b c =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_bin hi .add (· + ·) (by rw [hp]; rfl) (by rw [hp]; rfl) (fun _ _ => rfl)
      (fun u v hu hv => by nlinarith) hR hx
  | sub a b c =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_bin hi .sub (· - ·) (by rw [hp]; rfl) (by rw [hp]; rfl) (fun _ _ => rfl)
      (fun u v hu hv => by have := Nat.sub_le u v; nlinarith) hR hx
  | mul a b c =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_bin hi .mul (· * ·) (by rw [hp]; rfl) (by rw [hp]; rfl) (fun _ _ => rfl)
      (fun u v hu hv => by have := Nat.mul_lt_mul'' hu hv; nlinarith) hR hx
  | div a b c =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_bin hi .div (· / ·) (by rw [hp]; rfl) (by rw [hp]; rfl) (fun _ _ => rfl)
      (fun u v hu hv => by have := Nat.div_le_self u v; nlinarith) hR hx
  | and a b c =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_bin hi .and Nat.land (by rw [hp]; rfl) (by rw [hp]; rfl) (fun _ _ => rfl)
      (fun u v hu hv => by
        show u &&& v < _; have := Nat.and_le_left (n := u) (m := v); nlinarith) hR hx
  | shiftl a b c =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_shiftl hi hp hR hx
  | not a b =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_not hi hp hR hx
  | jump l =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_jump hi hp hR
  | jzero a l =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_jzero hi hp hR
  | jeof l =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_jeof hi hp hR
  | inputLength a =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_inputLength hi hp hR hx
  | inputLoad a b =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_inputLoad hi hp hR hx hxv
  | halt =>
    rw [hp] at hs; simp [Lax808846.Ram.Instr.effect] at hs
  | read a =>
    rw [hp] at hs
    simp only [Lax808846.Ram.Instr.effect] at hs
    have hinp := hR.inp
    have hc : d.regs rCur < x.length := by
      by_contra hc
      rw [hinp, List.drop_eq_nil_of_le (by omega)] at hs
      simp at hs
    rw [hinp, List.head?_drop, List.getElem?_eq_getElem hc, Option.map_some,
      Option.some.injEq] at hs
    subst hs
    rw [List.tail_drop]
    exact block_read hi hp hR hx hxv hc
  | write a =>
    rw [hp] at hs; simp only [Lax808846.Ram.Instr.effect, Option.some.injEq] at hs; subst hs
    exact block_write hi hp hR hx (by simpa using hout)

/-- **A source stop** leads to the final `halt`, with the data unchanged. -/
theorem sim_halt (hR : Rel p w x s d) (hs : Lax808846.Ram.step w p s = none) :
    ∃ m, m ≤ K ∧
      Runs (2 * w + 2) (compile p) ⟨label p s.pc, d⟩ ⟨label p p.length, d⟩ m := by
  by_cases hi : s.pc < p.length
  · rw [label_of_le p hi.le]
    unfold Lax808846.Ram.step at hs
    rw [List.getElem?_eq_getElem hi, Option.bind_some] at hs
    cases hp : p[s.pc] <;> rw [hp] at hs <;>
      simp only [Lax808846.Ram.Instr.effect, reduceCtorEq] at hs
    · exact ⟨1, by decide, block_halt hi hp⟩
    · rename_i a
      refine ⟨1, by decide, block_read_eof hi hp ?_⟩
      rw [← inp_isEmpty hR]
      cases h : s.inp with
      | nil => rfl
      | cons v l => rw [h] at hs; simp at hs
  · refine ⟨0, by decide, ?_⟩
    rw [label_of_ge p (by omega : p.length ≤ s.pc), label_of_ge p le_rfl]
    exact .refl _

/-- **Many source steps.** -/
theorem sim_run (hx : x.length < 2 ^ w) (hxv : ∀ v ∈ x, v < 2 ^ w) :
    ∀ (k : ℕ) (s₀ s : Lax808846.Ram.State) (d₀ : Data (nregs p.length)), Rel p w x s₀ d₀ →
      Lax808846.Ram.run w p k s₀ = some s →
      2 * 2 ^ w + s.out.length < 2 ^ (2 * w + 2) →
      ∃ d m, m ≤ K * k ∧
        Runs (2 * w + 2) (compile p) ⟨label p s₀.pc, d₀⟩ ⟨label p s.pc, d⟩ m ∧
        Rel p w x s d := by
  intro k
  induction k with
  | zero =>
    intro s₀ s d₀ hR h _
    cases h
    exact ⟨d₀, 0, le_rfl, .refl _, hR⟩
  | succ k ih =>
    intro s₀ s d₀ hR h hout
    simp only [Lax808846.Ram.run] at h
    cases h₁ : Lax808846.Ram.step w p s₀ with
    | none => simp [h₁] at h
    | some s₁ =>
      rw [h₁, Option.bind_some] at h
      have hle := run_out_le h
      obtain ⟨d₁, m₁, hm₁, hr₁, hR₁⟩ := sim_step hR hx hxv h₁ (by omega)
      obtain ⟨d₂, m₂, hm₂, hr₂, hR₂⟩ := ih s₁ s d₁ hR₁ h hout
      exact ⟨d₂, m₁ + m₂, by rw [Nat.mul_succ]; omega, Lax321932Proofs.Runs.trans hr₁ hr₂, hR₂⟩

theorem outputList_eq (hR : Rel p w x s d) : outputList d.mem (2 * 2 ^ w) = s.out := by
  unfold outputList
  rw [hR.outLen]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact hR.outVal i h₂

/-- **The forward simulation**, for the compiled program. -/
theorem compile_simulates {x y : List ℕ} {t : ℕ} (hx : InputFits w x)
    (hy : y.length < 2 ^ (2 * w + 1)) (h : Lax808846.Ram.RunsTo w p x y t) :
    ∃ n ≤ (P p + K + 1) * (t + 1),
      ExecutesList (2 * w + 2) (compile p) (State.init x) y n := by
  obtain ⟨hxl, hxv⟩ := hx
  obtain ⟨k, s, hrun, hstop, rfl, rfl⟩ := h
  have hout : 2 * 2 ^ w + s.out.length < 2 ^ (2 * w + 2) := by
    have : 2 * 2 ^ w ≤ 2 ^ (2 * w + 1) := by
      rw [show 2 * 2 ^ w = 2 ^ (w + 1) by ring]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 2 * w + 2 = (2 * w + 1) + 1 by omega, pow_succ]
    omega
  obtain ⟨d₀, hr₀, hR₀⟩ := prologue_runs (p := p) hxl
  obtain ⟨d, m, hm, hr, hR⟩ := sim_run hxl hxv k _ s d₀ hR₀ hrun hout
  obtain ⟨m', hm', hr'⟩ := sim_halt hR hstop
  have h0 : label p (Lax808846.Ram.initState x).pc = P p := by
    show label p 0 = P p
    rw [label_of_le p (Nat.zero_le _)]; simp
  rw [h0] at hr
  refine ⟨P p + m + m' + 1, ?_, ⟨label p p.length, d⟩, P p + m + m', d.regs rOut,
    Lax321932Proofs.Runs.trans (Lax321932Proofs.Runs.trans hr₀ hr) hr', ?_, ?_, ?_, rfl⟩
  · have : K * k ≤ K * (k + Lax808846.Ram.terminalCost p s) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · rw [label_of_ge p le_rfl]; exact step_halt_of (compile_exit p)
  · rw [hR.out]; exact outputList_eq hR
  · rw [hR.out]; exact hout

/--
---
conclusion: Lax321932.Simulation.forward_simulation
---
The compiled program `compile p` simulates `p` block by block after a prologue that
reduces the instruction fields modulo `2 ^ w`.

# Proof strategy

The target keeps source cell `a` at address `2 ^ w + a` and the output tape as a
length-prefixed array at `2 * 2 ^ w`. A simulation relation `Rel` between source states and
target data is established by the prologue and preserved by every block (at most `K = 12`
target instructions per source instruction). Every way the source stops reaches the final
`halt`, which returns the output array. With `C = P + K + 1`, where `P` is the prologue
length, a source run of `t` instructions is simulated in at most `C (t + 1)` instructions.

# Attribution

The compiler and its correctness proof are new to this submission. The target machine is the
word RAM of cslib-frontier by Erik Demaine and Samuel Schlesinger, backported in
`Lax321932.WordRAM`; the source machine is `lax-808846`.
-/
theorem forward_simulation (p : Lax808846.Ram.Program) :
    ∃ (r : ℕ) (q : Program r) (C : ℕ),
      ∀ (w : ℕ) (x y : List ℕ) (t : ℕ),
        InputFits w x →
        y.length < 2 ^ (2 * w + 1) →
        Lax808846.Ram.RunsTo w p x y t →
        ∃ n ≤ C * (t + 1), ExecutesList (2 * w + 2) q (State.init x) y n :=
  ⟨_, compile p, P p + K + 1, fun _ _ _ _ hx hy h => compile_simulates hx hy h⟩

/--
---
conclusion: Lax321932.TimeBound.computesInTime_transfer
---
Apply the forward simulation to each admissible input.

# Proof strategy

`ComputesInTime` gives, for each admissible input, a run of at most `T x` instructions with
output `f x`; the forward simulation turns it into a target run of at most `C (T x + 1)`
instructions.

# Attribution

A direct corollary of `forward_simulation`; new to this submission.
-/
theorem computesInTime_transfer (p : Lax808846.Ram.Program) :
    ∃ (r : ℕ) (q : Program r) (C : ℕ),
      ∀ (w : ℕ) (D : Set (List ℕ)) (f : List ℕ → List ℕ) (T : List ℕ → ℕ),
        Lax808846.RamComputes.ComputesInTime w p D f T →
        ∀ x ∈ D, InputFits w x → (f x).length < 2 ^ (2 * w + 1) →
          ∃ n ≤ C * (T x + 1), ExecutesList (2 * w + 2) q (State.init x) (f x) n := by
  refine ⟨_, compile p, P p + K + 1, fun w D f T hc x hxD hx hy => ?_⟩
  obtain ⟨t, ht, hrun⟩ := hc x hxD
  obtain ⟨n, hn, he⟩ := compile_simulates hx hy hrun
  exact ⟨n, hn.trans (Nat.mul_le_mul_left _ (by omega)), he⟩

end Lax321932Proofs
