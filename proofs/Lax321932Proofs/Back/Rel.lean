import Lax321932Proofs.Back.Exec

/-!
The simulation relation between source data and target memory at a block boundary, and how
it survives the target updates that blocks perform.
-/

namespace Lax321932Proofs.Back

open Lax321932.WordRAM

/-- The initial contents of source memory cell `a` on input `x`. -/
def initMem (x : List ℕ) (a : ℕ) : ℕ := if a = 0 then x.length else x.getD (a - 1) 0

/-- Target cell contents `e` encode source cell `a` holding `v`: either untouched, and `v` is
the initial value, or `v + 1`. -/
def Enc (x : List ℕ) (e v a : ℕ) : Prop := (e = 0 ∧ v = initMem x a) ∨ e = v + 1

/-- The sizes of the layout: the working cells lie below `B`, and the simulated memory
`B, …, B + 2 ^ w - 1` below `2 ^ W`, and `B` is at least `2 ^ w`. -/
structure Geo (r W B w : ℕ) : Prop where
  cells : 14 + r ≤ B
  wide : 2 ^ w ≤ B
  top : B + 2 ^ w ≤ 2 ^ W

/-- Target memory `m`, input `I` and output `O` represent source data `d` on input `x`. -/
structure Rel {r : ℕ} (B w : ℕ) (x : List ℕ) (d : Data r) (m : ℕ → ℕ) (I O : List ℕ) :
    Prop where
  input : I = x
  out : O = []
  z : m cZ = 0
  one : m cOne = 1
  two : m cTwo = 2
  b : m cB = B
  wd : m cW = w
  regs : ∀ i : Fin r, m (reg i) = d.regs i
  mem : ∀ a < 2 ^ w, Enc x (m (B + a)) (d.mem a) a
  regFit : ∀ i, d.regs i < 2 ^ w
  memFit : ∀ a, d.mem a < 2 ^ w

variable {r W B w : ℕ} {x : List ℕ} {d : Data r} {m : ℕ → ℕ} {I O : List ℕ}

/-- Updating a scratch cell keeps the relation. -/
theorem Rel.scratch (hG : Geo r W B w) (h : Rel B w x d m I O) {k : ℕ} (hk : 6 ≤ k)
    (hk' : k ≤ 13) (v : ℕ) : Rel B w x d (Function.update m k v) I O := by
  have hc := hG.cells
  refine
    { input := h.input, out := h.out
      z := by rw [Function.update_of_ne (by omega)]; exact h.z
      one := by rw [Function.update_of_ne (by omega)]; exact h.one
      two := by rw [Function.update_of_ne (by omega)]; exact h.two
      b := by rw [Function.update_of_ne (by omega)]; exact h.b
      wd := by rw [Function.update_of_ne (by omega)]; exact h.wd
      regs := fun i => by
        rw [Function.update_of_ne (by simp only [reg]; omega)]; exact h.regs i
      mem := fun a ha => by
        rw [Function.update_of_ne (by omega)]; exact h.mem a ha
      regFit := h.regFit
      memFit := h.memFit }

/-- Setting a source register. -/
theorem Rel.setReg (hG : Geo r W B w) (h : Rel B w x d m I O) (i : Fin r) {v : ℕ}
    (hv : v < 2 ^ w) : Rel B w x (d.set i v) (Function.update m (reg i) v) I O := by
  have hc := hG.cells
  have hi := i.isLt
  refine
    { input := h.input, out := h.out
      z := by rw [Function.update_of_ne (by simp only [reg]; omega)]; exact h.z
      one := by rw [Function.update_of_ne (by simp only [reg]; omega)]; exact h.one
      two := by rw [Function.update_of_ne (by simp only [reg]; omega)]; exact h.two
      b := by rw [Function.update_of_ne (by simp only [reg]; omega)]; exact h.b
      wd := by rw [Function.update_of_ne (by simp only [reg]; omega)]; exact h.wd
      regs := fun j => by
        by_cases e : j = i
        · subst e; simp [Data.set]
        · have : reg j ≠ reg i := fun h' => e (Fin.ext (by simp only [reg] at h'; omega))
          rw [Function.update_of_ne this]
          simp [Data.set, Function.update_of_ne e, h.regs j]
      mem := fun a ha => by
        rw [Function.update_of_ne (by simp only [reg]; omega)]; exact h.mem a ha
      regFit := fun j => by
        by_cases e : j = i
        · subst e; simp [Data.set, hv]
        · simp [Data.set, Function.update_of_ne e, h.regFit j]
      memFit := h.memFit }

/-- Storing into a source memory cell. -/
theorem Rel.write (hG : Geo r W B w) (h : Rel B w x d m I O) {a v : ℕ} (ha : a < 2 ^ w)
    (hv : v < 2 ^ w) : Rel B w x (d.write a v) (Function.update m (B + a) (v + 1)) I O := by
  have hc := hG.cells
  refine
    { input := h.input, out := h.out
      z := by rw [Function.update_of_ne (by omega)]; exact h.z
      one := by rw [Function.update_of_ne (by omega)]; exact h.one
      two := by rw [Function.update_of_ne (by omega)]; exact h.two
      b := by rw [Function.update_of_ne (by omega)]; exact h.b
      wd := by rw [Function.update_of_ne (by omega)]; exact h.wd
      regs := fun i => by
        rw [Function.update_of_ne (by simp only [reg]; have := i.isLt; omega)]
        exact h.regs i
      mem := fun b hb => by
        by_cases e : b = a
        · subst e; right; simp [Data.write]
        · rw [Function.update_of_ne (by omega)]
          simpa [Data.write, Function.update_of_ne e] using h.mem b hb
      regFit := h.regFit
      memFit := fun b => by
        by_cases e : b = a
        · subst e; simp [Data.write, hv]
        · simp [Data.write, Function.update_of_ne e, h.memFit b] }

/-- The relation only depends on the cells below `6` and from `14` on. -/
theorem Rel.agree (hG : Geo r W B w) (h : Rel B w x d m I O) {m' : ℕ → ℕ} (e : ∀ c, c < 6 ∨ 14 ≤ c → m' c = m c) :
    Rel B w x d m' I O where
  input := h.input
  out := h.out
  z := (e _ (by omega)).trans h.z
  one := (e _ (by omega)).trans h.one
  two := (e _ (by omega)).trans h.two
  b := (e _ (by omega)).trans h.b
  wd := (e _ (by omega)).trans h.wd
  regs i := (e _ (by simp only [reg]; omega)).trans (h.regs i)
  mem a ha := by
    rw [e _ (by right; have := hG.cells; omega)]; exact h.mem a ha
  regFit := h.regFit
  memFit := h.memFit

/-- Setting a source register, as an equation on the value. -/
theorem Rel.setReg_eq (hG : Geo r W B w) (h : Rel B w x d m I O) (i : Fin r) {v v' : ℕ}
    (hv : v < 2 ^ w) (e : v' = v) : Rel B w x (d.set i v) (Function.update m (reg i) v') I O :=
  by subst e; exact h.setReg hG i hv

/-- Storing into a source memory cell, as equations on address and value. -/
theorem Rel.write_eq (hG : Geo r W B w) (h : Rel B w x d m I O) {a v a' v' : ℕ}
    (ha : a < 2 ^ w) (hv : v < 2 ^ w) (e₁ : a' = B + a) (e₂ : v' = v + 1) :
    Rel B w x (d.write a v) (Function.update m a' v') I O :=
  by subst e₁ e₂; exact h.write hG ha hv

end Lax321932Proofs.Back
