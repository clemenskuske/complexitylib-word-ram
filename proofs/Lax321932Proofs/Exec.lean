import Lax321932.WordRAM

/-!
Execution lemmas for the backported word RAM: composing runs, and single steps of each
kind of instruction in continuation-passing style, so that a straight-line block can be
executed one instruction at a time.
-/

namespace Lax321932Proofs

open Lax321932.WordRAM

variable {r w : ℕ} {q : Program r}

/-- A step followed by a run is a run. -/
theorem Runs.head {s t u : State r} {n : ℕ} (h : Next w q s t) (h' : Runs w q t u n) :
    Runs w q s u (n + 1) := by
  induction h' with
  | refl => exact .tail _ _ _ _ (.refl _) h
  | tail _ _ _ _ hn ih => exact .tail _ _ _ _ ih hn

/-- Runs compose, adding their lengths. -/
theorem Runs.trans {s t u : State r} {m n : ℕ} (h₁ : Runs w q s t m) (h₂ : Runs w q t u n) :
    Runs w q s u (m + n) := by
  induction h₂ with
  | refl => exact h₁
  | tail _ _ _ _ hn ih => exact .tail _ _ _ _ ih hn

/-- A data instruction that succeeds. -/
theorem runs_op {pc n : ℕ} {o : Op r} {x y : Data r} {u : State r}
    (hq : q[pc]? = some (.op o)) (h : o.eval w x = some y)
    (k : Runs w q ⟨pc + 1, y⟩ u n) : Runs w q ⟨pc, x⟩ u (n + 1) :=
  Runs.head (by simp only [Next, step, hq, h]) k

/-- An unconditional jump. -/
theorem runs_jump {pc t n : ℕ} {x : Data r} {u : State r}
    (hq : q[pc]? = some (.jump t)) (k : Runs w q ⟨t, x⟩ u n) : Runs w q ⟨pc, x⟩ u (n + 1) :=
  Runs.head (by simp only [Next, step, hq]) k

/-- A branch whose condition holds. -/
theorem runs_branch_pos {pc t n : ℕ} {c : Cond r} {x : Data r} {u : State r}
    (hq : q[pc]? = some (.branch c t)) (hc : c.Holds x)
    (k : Runs w q ⟨t, x⟩ u n) : Runs w q ⟨pc, x⟩ u (n + 1) :=
  Runs.head (by simp only [Next, step, hq, if_pos hc]) k

/-- A branch whose condition fails. -/
theorem runs_branch_neg {pc t n : ℕ} {c : Cond r} {x : Data r} {u : State r}
    (hq : q[pc]? = some (.branch c t)) (hc : ¬c.Holds x)
    (k : Runs w q ⟨pc + 1, x⟩ u n) : Runs w q ⟨pc, x⟩ u (n + 1) :=
  Runs.head (by simp only [Next, step, hq, if_neg hc]) k

theorem step_halt_of {pc : ℕ} {i : Fin r} {x : Data r} (hq : q[pc]? = some (.halt i)) :
    step w q ⟨pc, x⟩ = .halt (x.regs i) := by
  simp only [step, hq]

/-! ## Evaluating data instructions -/

theorem eval_bin {f : BinOp} {d i j : Fin r} {x : Data r}
    (h : f.eval (x.regs i) (x.regs j) < 2 ^ w) :
    (Op.bin f d i j).eval w x = some (x.set d (f.eval (x.regs i) (x.regs j))) := by
  show (if Fits w (f.eval (x.regs i) (x.regs j)) then
    some (x.set d (f.eval (x.regs i) (x.regs j))) else none) = _
  exact if_pos (show Fits w _ from h)

theorem eval_width {d : Fin r} {x : Data r} : (Op.width d).eval w x = some (x.set d w) := by
  simp [Op.width, Op.eval, StandardOp.eval, Data.put, Fits, Nat.lt_two_pow_self]

theorem eval_const {d : Fin r} {v : ℕ} {x : Data r} (h : v < 2 ^ w) :
    (Op.const d v).eval w x = some (x.set d v) := by
  simp [Op.eval, Data.put, Fits, h]

theorem eval_load {d a : Fin r} {x : Data r} :
    (Op.load d a).eval w x = some (x.set d (x.mem (x.regs a))) := rfl

theorem eval_store {a s : Fin r} {x : Data r} :
    (Op.store a s).eval w x = some (x.write (x.regs a) (x.regs s)) := rfl

@[simp] theorem set_regs (x : Data r) (i : Fin r) (v : ℕ) :
    (x.set i v).regs = Function.update x.regs i v := rfl

@[simp] theorem set_mem (x : Data r) (i : Fin r) (v : ℕ) : (x.set i v).mem = x.mem := rfl

@[simp] theorem write_regs (x : Data r) (a v : ℕ) : (x.write a v).regs = x.regs := rfl

@[simp] theorem write_mem (x : Data r) (a v : ℕ) :
    (x.write a v).mem = Function.update x.mem a v := rfl

/-! ## Straight-line code -/

/-- Evaluate a list of data instructions in order, or `none` if one faults. -/
def evalOps (w : ℕ) : List (Op r) → Data r → Option (Data r)
  | [], x => some x
  | o :: os, x => (o.eval w x).bind (evalOps w os)

theorem evalOps_append (a b : List (Op r)) (x : Data r) :
    evalOps w (a ++ b) x = (evalOps w a x).bind (evalOps w b) := by
  induction a generalizing x with
  | nil => rfl
  | cons o a ih =>
    simp only [List.cons_append, evalOps]
    cases o.eval w x <;> simp [ih]

/-- Straight-line code that evaluates without fault runs instruction by instruction. -/
theorem runs_ops {os : List (Op r)} {pc : ℕ} {x y : Data r}
    (hq : ∀ k (h : k < os.length), q[pc + k]? = some (.op os[k]))
    (h : evalOps w os x = some y) : Runs w q ⟨pc, x⟩ ⟨pc + os.length, y⟩ os.length := by
  induction os generalizing pc x with
  | nil => cases h; exact .refl _
  | cons o os ih =>
    simp only [evalOps] at h
    cases hx : o.eval w x with
    | none => simp [hx] at h
    | some x₁ =>
      rw [hx, Option.bind_some] at h
      have h0 := hq 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      have := ih (pc := pc + 1) (x := x₁) (fun k hk => by
        have := hq (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) h
      have e : pc + (o :: os).length = pc + 1 + os.length := by simp; omega
      rw [e]
      exact runs_op h0 hx this

theorem set_set (x : Data r) (i : Fin r) (u v : ℕ) : (x.set i u).set i v = x.set i v := by
  simp only [Data.set, Function.update_idem]

theorem set_self (x : Data r) (i : Fin r) : x.set i (x.regs i) = x := by
  cases x; simp only [Data.set, Function.update_eq_self]

end Lax321932Proofs
