import Lax321932Proofs.Layout

/-!
The simulation relation between a source state and the target data at a block boundary,
and how it survives the target updates that blocks perform.
-/

namespace Lax321932Proofs.Compiler

open Lax321932.WordRAM

/-- Reading a register other than the one just updated. -/
theorem upd_ne {n : ℕ} (f : Fin (nregs n) → ℕ) {t u : Fin (nregs n)} (v : ℕ)
    (h : u.val ≠ t.val) : Function.update f t v u = f u :=
  Function.update_of_ne (fun e => h (congrArg Fin.val e)) _ _

/-- Discharge `u.val ≠ t.val` for two distinct registers. -/
macro "regs_disch" : tactic => `(tactic| first
  | (simp only [rZ_val, rOne_val, rTwo_val, rW_val, rB_val, rOut_val, rBm1_val, rLen_val,
      rCur_val, rT1_val, rT2_val, rT3_val, rT4_val]; decide)
  | (simp only [rZ_val, rOne_val, rTwo_val, rW_val, rB_val, rOut_val, rBm1_val, rLen_val,
      rCur_val, rT1_val, rT2_val, rT3_val, rT4_val]
     first
      | (rw [slot_val (by assumption) (by first | decide | assumption)]; omega)
      | (rw [slot_val (by assumption) (by first | decide | assumption),
          slot_val (by assumption) (by first | decide | assumption)]; omega)))

/-- Simplify register reads through updates. -/
macro "regs_simp" : tactic => `(tactic|
  simp (disch := regs_disch) only [set_regs, set_mem, write_regs, write_mem,
    Function.update_self, upd_ne])

/-- The target data `d` represents the source state `s` on input `x` at source width `w`. -/
structure Rel (p : SProgram) (w : ℕ) (x : List ℕ) (s : Lax808846.Ram.State)
    (d : Data (nregs p.length)) : Prop where
  z : d.regs rZ = 0
  one : d.regs rOne = 1
  wr : d.regs rW = w
  b : d.regs rB = 2 ^ w
  out : d.regs rOut = 2 * 2 ^ w
  bm1 : d.regs rBm1 = 2 ^ w - 1
  len : d.regs rLen = x.length
  cur : d.regs rCur ≤ x.length
  slots : ∀ i (hi : i < p.length) j, j < 3 → d.regs (slot i j) = field p[i] j % 2 ^ w
  input : s.input = x
  inp : s.inp = x.drop (d.regs rCur)
  memIn : ∀ i (hi : i < x.length), d.mem (i + 1) = x[i]
  memWork : ∀ a < 2 ^ w, d.mem (2 ^ w + a) = s.mem a
  srcMem : ∀ a, s.mem a < 2 ^ w
  outLen : d.mem (2 * 2 ^ w) = s.out.length
  outVal : ∀ i (hi : i < s.out.length), d.mem (2 * 2 ^ w + 1 + i) = s.out[i]

variable {p : SProgram} {w : ℕ} {x : List ℕ} {s : Lax808846.Ram.State}
  {d : Data (nregs p.length)}

/-- Setting a scratch register keeps the relation. -/
theorem Rel.setT {t : Fin (nregs p.length)} (ht : 9 ≤ t.val ∧ t.val < 13) (h : Rel p w x s d)
    (v : ℕ) : Rel p w x s (d.set t v) := by
  have ne : ∀ u : Fin (nregs p.length), u.val < 9 → u ≠ t := fun u hu e => by
    subst e; omega
  have e : ∀ u : Fin (nregs p.length), u.val < 9 →
      (d.set t v).regs u = d.regs u := fun u hu => by
    simp only [set_regs]; exact Function.update_of_ne (ne u hu) _ _
  exact
    { z := (e rZ (by simp)).trans h.z
      one := (e rOne (by simp)).trans h.one
      wr := (e rW (by simp)).trans h.wr
      b := (e rB (by simp)).trans h.b
      out := (e rOut (by simp)).trans h.out
      bm1 := (e rBm1 (by simp)).trans h.bm1
      len := (e rLen (by simp)).trans h.len
      cur := (e rCur (by simp)).symm ▸ h.cur
      slots := fun i hi j hj => by
        simp only [set_regs]
        rw [Function.update_of_ne (slot_ne hi hj t ht.2)]
        exact h.slots i hi j hj
      input := h.input
      inp := (e rCur (by simp)).symm ▸ h.inp
      memIn := h.memIn
      memWork := h.memWork
      srcMem := h.srcMem
      outLen := h.outLen
      outVal := h.outVal }

/-- Changing only the program counter of the source state keeps the relation. -/
theorem Rel.pc (h : Rel p w x s d) (pc : ℕ) : Rel p w x { s with pc := pc } d :=
  { h with }

/-- Writing a source cell. -/
theorem Rel.writeCell (h : Rel p w x s d) (hx : x.length < 2 ^ w) {a v : ℕ} (ha : a < 2 ^ w)
    (hv : v < 2 ^ w) (pc : ℕ) :
    Rel p w x { s with pc := pc, mem := fun b => if b = a then v else s.mem b }
      (d.write (2 ^ w + a) v) := by
  refine { h with memIn := ?_, memWork := ?_, srcMem := ?_, outLen := ?_, outVal := ?_ } <;>
    simp only [write_mem]
  · intro i hi
    rw [Function.update_of_ne (by omega)]
    exact h.memIn i hi
  · intro b hb
    by_cases e : b = a
    · subst e; simp
    · rw [Function.update_of_ne (by omega)]; simp [e, h.memWork b hb]
  · intro b; split <;> simp_all [h.srcMem b]
  · rw [Function.update_of_ne (by omega)]; exact h.outLen
  · intro i hi
    rw [Function.update_of_ne (by omega)]; exact h.outVal i hi

/-- Writing a source cell with `setCell`. -/
theorem Rel.setCell (h : Rel p w x s d) (hx : x.length < 2 ^ w) (a v pc : ℕ) :
    Rel p w x { s with pc := pc, mem := Lax808846.Ram.setCell w s.mem a v }
      (d.write (2 ^ w + a % 2 ^ w) (v % 2 ^ w)) :=
  h.writeCell hx (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.mod_lt _ (Nat.two_pow_pos w)) pc

/-- Writing a source cell with `setCell`, with the target address and value given up to
equality. -/
theorem Rel.setCell' (h : Rel p w x s d) (hx : x.length < 2 ^ w) {a v pc addr val : ℕ}
    (ha : addr = 2 ^ w + a % 2 ^ w) (hv : val = v % 2 ^ w) :
    Rel p w x { s with pc := pc, mem := Lax808846.Ram.setCell w s.mem a v }
      (d.write addr val) := by
  subst ha hv; exact h.setCell hx a v pc

/-- Consuming input entries. -/
theorem Rel.setCur (h : Rel p w x s d) {c : ℕ} (hc : c ≤ x.length) :
    Rel p w x { s with inp := x.drop c } (d.set rCur c) := by
  have ne : ∀ u : Fin (nregs p.length), u.val ≠ 8 → u ≠ rCur := fun u hu e => by
    subst e; simp at hu
  have e : ∀ u : Fin (nregs p.length), u.val ≠ 8 →
      (d.set rCur c).regs u = d.regs u := fun u hu => by
    simp only [set_regs]; exact Function.update_of_ne (ne u hu) _ _
  exact
    { z := (e rZ (by simp)).trans h.z
      one := (e rOne (by simp)).trans h.one
      wr := (e rW (by simp)).trans h.wr
      b := (e rB (by simp)).trans h.b
      out := (e rOut (by simp)).trans h.out
      bm1 := (e rBm1 (by simp)).trans h.bm1
      len := (e rLen (by simp)).trans h.len
      cur := by simp [hc]
      slots := fun i hi j hj => by
        rw [e _ (by rw [slot_val hi hj]; omega)]
        exact h.slots i hi j hj
      input := h.input
      inp := by simp
      memIn := h.memIn
      memWork := h.memWork
      srcMem := h.srcMem
      outLen := h.outLen
      outVal := h.outVal }

/-- Appending an entry to the output tape. -/
theorem Rel.writeOut (h : Rel p w x s d) (hx : x.length < 2 ^ w) {v : ℕ} (pc : ℕ) :
    Rel p w x { s with pc := pc, out := s.out ++ [v] }
      ((d.write (2 * 2 ^ w + 1 + s.out.length) v).write (2 * 2 ^ w) (s.out.length + 1)) := by
  refine { h with memIn := ?_, memWork := ?_, outLen := ?_, outVal := ?_ } <;>
    simp only [write_mem]
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h.memIn i hi
  · intro b hb
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h.memWork b hb
  · simp
  · intro i hi
    rw [Function.update_of_ne (by omega)]
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne (by omega), List.getElem_append_left hi]
      exact h.outVal i hi
    · simp

end Lax321932Proofs.Compiler
