import Lax321932Proofs.Back.Compiler

/-!
Execution lemmas for the `lax-808846` machine: runs compose, and each instruction whose
cell operands lie below `2 ^ W` acts as a plain update of the memory function, stated in
continuation-passing style so that straight-line code runs one instruction at a time.
-/

namespace Lax321932Proofs.Back

open Lax808846.Ram (State setCell run)

variable {W : ℕ} {p : LProgram}

/-- `Reach W p s u n`: `n` successful transitions lead from `s` to `u`. -/
def Reach (W : ℕ) (p : LProgram) (s u : State) (n : ℕ) : Prop := run W p n s = some u

theorem Reach.refl (s : State) : Reach W p s s 0 := rfl

theorem run_add (a b : ℕ) (s : State) :
    run W p (a + b) s = (run W p a s).bind (run W p b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [run]
    cases Lax808846.Ram.step W p s with
    | none => rfl
    | some t => simp [ih]

theorem Reach.trans {s t u : State} {m n : ℕ} (h₁ : Reach W p s t m) (h₂ : Reach W p t u n) :
    Reach W p s u (m + n) := by
  unfold Reach at *; rw [run_add, h₁]; exact h₂

/-- One instruction followed by a run. -/
theorem reach_of {s s' u : State} {i : LInstr} {n : ℕ} (hp : p[s.pc]? = some i)
    (he : i.effect W s = some s') (k : Reach W p s' u n) : Reach W p s u (n + 1) := by
  unfold Reach at *
  simp only [run, Lax808846.Ram.step, hp, Option.bind_some, he]
  exact k

theorem setCell_eq {a : ℕ} (ha : a < 2 ^ W) (m : ℕ → ℕ) (v : ℕ) :
    setCell W m a v = Function.update m a (v % 2 ^ W) := by
  funext b
  simp only [setCell, Nat.mod_eq_of_lt ha, Function.update_apply]

/-! ## Single instructions

The state is written out as a constructor application so that successive instructions
compose by unification. -/

variable {pc n : ℕ} {m : ℕ → ℕ} {I J O : List ℕ} {u : State}

section
variable {a b c : ℕ} (ha : a < 2 ^ W)
include ha

theorem r_set (v : ℕ) (hp : p[pc]? = some (.set a v))
    (k : Reach W p ⟨pc + 1, Function.update m a (v % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha]) k

variable (hb : b < 2 ^ W)
include hb

theorem r_load (hmb : m b < 2 ^ W) (hp : p[pc]? = some (.load a b))
    (k : Reach W p ⟨pc + 1, Function.update m a (m (m b) % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hmb]) k

theorem r_not (hp : p[pc]? = some (.not a b))
    (k : Reach W p ⟨pc + 1, Function.update m a ((2 ^ W - 1 - m b) % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha, Nat.mod_eq_of_lt hb]) k

theorem r_inputLoad (hmb : m b < 2 ^ W) (hp : p[pc]? = some (.inputLoad a b))
    (k : Reach W p ⟨pc + 1, Function.update m a ((I[m b]?.getD 0) % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hmb]) k

variable (hc : c < 2 ^ W)
include hc

theorem r_add (hp : p[pc]? = some (.add a b c))
    (k : Reach W p ⟨pc + 1, Function.update m a ((m b + m c) % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc]) k

theorem r_sub (hp : p[pc]? = some (.sub a b c))
    (k : Reach W p ⟨pc + 1, Function.update m a ((m b - m c) % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc]) k

theorem r_mul (hp : p[pc]? = some (.mul a b c))
    (k : Reach W p ⟨pc + 1, Function.update m a ((m b * m c) % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc]) k

theorem r_div (hp : p[pc]? = some (.div a b c))
    (k : Reach W p ⟨pc + 1, Function.update m a ((m b / m c) % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc]) k

theorem r_and (hp : p[pc]? = some (.and a b c))
    (k : Reach W p ⟨pc + 1, Function.update m a ((m b &&& m c) % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc]) k

theorem r_shiftl (hp : p[pc]? = some (.shiftl a b c))
    (k : Reach W p ⟨pc + 1, Function.update m a ((m b * 2 ^ m c) % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc]) k

end

theorem r_store {a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hma : m a < 2 ^ W)
    (hp : p[pc]? = some (.store a b))
    (k : Reach W p ⟨pc + 1, Function.update m (m a) (m b % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq hma, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]) k

theorem r_inputLength {a : ℕ} (ha : a < 2 ^ W) (hp : p[pc]? = some (.inputLength a))
    (k : Reach W p ⟨pc + 1, Function.update m a (I.length % 2 ^ W), I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, setCell_eq ha]) k

theorem r_write {a : ℕ} (ha : a < 2 ^ W) (hp : p[pc]? = some (.write a))
    (k : Reach W p ⟨pc + 1, m, I, J, O ++ [m a % 2 ^ W]⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, Nat.mod_eq_of_lt ha]) k

theorem r_jump {l : ℕ} (hp : p[pc]? = some (.jump l)) (k : Reach W p ⟨l, m, I, J, O⟩ u n) :
    Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect]) k

theorem r_jzero_pos {a l : ℕ} (ha : a < 2 ^ W) (h0 : m a = 0) (hp : p[pc]? = some (.jzero a l))
    (k : Reach W p ⟨l, m, I, J, O⟩ u n) : Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, Nat.mod_eq_of_lt ha, h0]) k

theorem r_jzero_neg {a l : ℕ} (ha : a < 2 ^ W) (h0 : m a ≠ 0) (hp : p[pc]? = some (.jzero a l))
    (k : Reach W p ⟨pc + 1, m, I, J, O⟩ u n) : Reach W p ⟨pc, m, I, J, O⟩ u (n + 1) :=
  reach_of hp (by simp [Lax808846.Ram.Instr.effect, Nat.mod_eq_of_lt ha, h0]) k

end Lax321932Proofs.Back
