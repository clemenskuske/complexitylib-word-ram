import Lax321932Proofs.Compiler

/-!
Where the compiled program keeps what: the instruction at each program counter, and the
registers and their distinctness.
-/

namespace Lax321932Proofs.Compiler

open Lax321932.WordRAM

variable (p : SProgram)

theorem getElem?_compile {pc : ℕ} (h : pc ≤ P p + K * p.length) :
    (compile p)[pc]? = some (fetch p pc) := by
  simp [compile, Nat.lt_succ_of_le h]

theorem fetch_prologue {pc : ℕ} (h : pc < P p) :
    fetch p pc = .op ((prologue p).getD pc (.copy rZ rZ)) := by
  simp [fetch, h]

theorem fetch_block {i o : ℕ} (hi : i < p.length) (ho : o < K) :
    fetch p (P p + K * i + o) = (block p i p[i]).getD o (.jump (label p (i + 1))) := by
  unfold K at *
  have h1 : ¬ (P p + 12 * i + o < P p) := by omega
  have h2 : P p + 12 * i + o < P p + 12 * p.length := by omega
  have h3 : (P p + 12 * i + o - P p) / 12 = i := by omega
  have h4 : (P p + 12 * i + o - P p) % 12 = o := by omega
  simp only [fetch, K, if_neg h1, if_pos h2, h3, h4, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem fetch_exit : fetch p (P p + K * p.length) = .halt rOut := by
  simp [fetch]

theorem label_of_le {l : ℕ} (h : l ≤ p.length) : label p l = P p + K * l := by
  simp [label, Nat.min_eq_left h]

theorem label_of_ge {l : ℕ} (h : p.length ≤ l) : label p l = P p + K * p.length := by
  simp [label, Nat.min_eq_right h]

/-- The instruction at offset `o` of block `i`. -/
theorem compile_block {i o : ℕ} (hi : i < p.length) (ho : o < K) :
    (compile p)[P p + K * i + o]? =
      some ((block p i p[i]).getD o (.jump (label p (i + 1)))) := by
  rw [getElem?_compile p (by unfold K at *; nlinarith), fetch_block p hi ho]

theorem compile_exit : (compile p)[P p + K * p.length]? = some (.halt rOut) := by
  rw [getElem?_compile p le_rfl, fetch_exit]

theorem compile_prologue {pc : ℕ} (h : pc < (prologue p).length) :
    (compile p)[pc]? = some (.op (prologue p)[pc]) := by
  rw [getElem?_compile p (by unfold P at *; omega), fetch_prologue p h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-! ## Registers -/

variable {n : ℕ}

@[simp] theorem rZ_val : (rZ : Fin (nregs n)).val = 0 := rfl
@[simp] theorem rOne_val : (rOne : Fin (nregs n)).val = 1 := rfl
@[simp] theorem rTwo_val : (rTwo : Fin (nregs n)).val = 2 := rfl
@[simp] theorem rW_val : (rW : Fin (nregs n)).val = 3 := rfl
@[simp] theorem rB_val : (rB : Fin (nregs n)).val = 4 := rfl
@[simp] theorem rOut_val : (rOut : Fin (nregs n)).val = 5 := rfl
@[simp] theorem rBm1_val : (rBm1 : Fin (nregs n)).val = 6 := rfl
@[simp] theorem rLen_val : (rLen : Fin (nregs n)).val = 7 := rfl
@[simp] theorem rCur_val : (rCur : Fin (nregs n)).val = 8 := rfl
@[simp] theorem rT1_val : (rT1 : Fin (nregs n)).val = 9 := rfl
@[simp] theorem rT2_val : (rT2 : Fin (nregs n)).val = 10 := rfl
@[simp] theorem rT3_val : (rT3 : Fin (nregs n)).val = 11 := rfl
@[simp] theorem rT4_val : (rT4 : Fin (nregs n)).val = 12 := rfl

theorem slot_val {i j : ℕ} (hi : i < n) (hj : j < 3) :
    (slot i j : Fin (nregs n)).val = 13 + 3 * i + j := by
  simp only [slot]
  exact Nat.mod_eq_of_lt (by unfold nregs; omega)

theorem slot_inj {i j i' j' : ℕ} (hi : i < n) (hj : j < 3) (hi' : i' < n) (hj' : j' < 3)
    (h : (slot i j : Fin (nregs n)) = slot i' j') : i = i' ∧ j = j' := by
  have := congrArg Fin.val h
  rw [slot_val hi hj, slot_val hi' hj'] at this
  omega

/-- A register with number below thirteen is fixed, not a literal register. -/
theorem slot_ne {i j : ℕ} (hi : i < n) (hj : j < 3) (t : Fin (nregs n)) (ht : t.val < 13) :
    (slot i j : Fin (nregs n)) ≠ t := by
  intro h
  have := congrArg Fin.val h
  rw [slot_val hi hj] at this
  omega

end Lax321932Proofs.Compiler
