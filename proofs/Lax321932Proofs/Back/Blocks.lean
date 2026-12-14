import Lax321932Proofs.Back.Decode
import Mathlib.Data.Nat.Bitwise

/-!
Each block simulates its source instruction: from the start of block `i` it reaches the
start of the block of the next source instruction in at most `K` instructions, with the
relation re-established for the source data after the instruction.
-/

namespace Lax321932Proofs.Back

open Lax321932.WordRAM

theorem add_eq_xor_add_and (x y : ℕ) : x + y = (x ^^^ y) + 2 * (x &&& y) := by
  induction x using Nat.binaryRec generalizing y with
  | zero => simp
  | bit a m ih =>
    induction y using Nat.binaryRec with
    | zero => simp
    | bit b n _ =>
      rw [Nat.xor_bit, Nat.land_bit, Nat.bit_val, Nat.bit_val, Nat.bit_val, Nat.bit_val]
      have := ih n
      cases a <;> cases b <;> simp <;> omega

theorem or_add_and (x y : ℕ) : (x ||| y) + (x &&& y) = x + y := by
  induction x using Nat.binaryRec generalizing y with
  | zero => simp
  | bit a m ih =>
    induction y using Nat.binaryRec with
    | zero => simp
    | bit b n _ =>
      rw [Nat.lor_bit, Nat.land_bit, Nat.bit_val, Nat.bit_val, Nat.bit_val, Nat.bit_val]
      have := ih n
      cases a <;> cases b <;> simp <;> omega

variable {r W B w : ℕ} {x : List ℕ} {q : Program r}

/-- From target program counter `pc` with memory `m`, the target reaches `pc'` in at most `K`
instructions, with a memory that represents `d'`. -/
def Step (W B w : ℕ) (x : List ℕ) (q : Program r) (pc : ℕ) (m : ℕ → ℕ) (J : List ℕ)
    (pc' : ℕ) (d' : Data r) : Prop :=
  ∃ m' k, k ≤ K ∧ Reach W (compile q) ⟨pc, m, x, J, []⟩ ⟨pc', m', x, J, []⟩ k ∧
    Rel B w x d' m' x []

theorem blk_intro {pc pc' k : ℕ} {m m' : ℕ → ℕ} {J : List ℕ} {d' : Data r}
    (h : Reach W (compile q) ⟨pc, m, x, J, []⟩ ⟨pc', m', x, J, []⟩ k) (hk : k ≤ K)
    (hR : Rel B w x d' m' x []) : Step W B w x q pc m J pc' d' :=
  ⟨m', k, hk, h, hR⟩

/-- Simplify reads through updates of distinct cells, registers included. -/
macro "upd" : tactic => `(tactic|
  simp (disch := first | omega | (simp only [reg]; omega)) only [Function.update_self,
    Function.update_of_ne, Nat.mod_eq_of_lt, Nat.add_sub_cancel, Nat.add_zero])

/-- Keep the relation through the scratch updates of a block. -/
macro "scratch" hG:term : tactic => `(tactic|
  repeat (first | assumption | refine Rel.scratch $hG ?_ (by omega) (by omega) _))

variable {d : Data r} {m : ℕ → ℕ} {J : List ℕ} {i : ℕ}

theorem block_const (hG : Geo r W B w) (hi : i < q.length) {dd : Fin r} {v : ℕ}
    (hqi : q[i] = .op (.const dd v)) (hv : v < 2 ^ w) (hR : Rel B w x d m x []) :
    Step W B w x q (P + K * i) m J (P + K * (i + 1)) (d.set dd v) := by
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  have hc := hG.cells; have ht := hG.top; have hd := dd.isLt
  have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
    r_set (by simp only [reg]; omega) v (hq 0 (by decide)) (r_jump (hq 1 (by decide)) (.refl _))
  exact blk_intro chain (by decide) (hR.setReg_eq hG dd hv (Nat.mod_eq_of_lt (by omega)))

theorem block_copy (hG : Geo r W B w) (hi : i < q.length) {dd s : Fin r}
    (hqi : q[i] = .op (.copy dd s)) (hR : Rel B w x d m x []) :
    Step W B w x q (P + K * i) m J (P + K * (i + 1)) (d.set dd (d.regs s)) := by
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  have hc := hG.cells; have ht := hG.top; have hd := dd.isLt; have hs := s.isLt
  have hf := hR.regFit s
  have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
    r_add (by simp only [reg]; omega) (by simp only [reg]; omega) (by omega) (hq 0 (by decide))
      (r_jump (hq 1 (by decide)) (.refl _))
  refine blk_intro chain (by decide) (hR.setReg_eq hG dd hf ?_)
  rw [hR.regs, hR.z]; upd

theorem block_width (hG : Geo r W B w) (hi : i < q.length) {dd : Fin r} {args}
    (hqi : q[i] = .op (.alu .width dd args)) (hR : Rel B w x d m x []) :
    Step W B w x q (P + K * i) m J (P + K * (i + 1)) (d.set dd w) := by
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  have hc := hG.cells; have ht := hG.top; have hd := dd.isLt
  have hw : w < 2 ^ w := Nat.lt_two_pow_self
  have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
    r_add (by simp only [reg]; omega) (by omega) (by omega) (hq 0 (by decide))
      (r_jump (hq 1 (by decide)) (.refl _))
  refine blk_intro chain (by decide) (hR.setReg_eq hG dd hw ?_)
  rw [hR.wd, hR.z]; upd

theorem block_store (hG : Geo r W B w) (hi : i < q.length) {a s : Fin r}
    (hqi : q[i] = .op (.store a s)) (hR : Rel B w x d m x []) :
    Step W B w x q (P + K * i) m J (P + K * (i + 1)) (d.write (d.regs a) (d.regs s)) := by
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  have hc := hG.cells; have ht := hG.top; have ha := a.isLt; have hs := s.isLt
  have hfa := hR.regFit a; have hfs := hR.regFit s
  have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
    r_add (by omega) (by omega) (by simp only [reg]; omega) (hq 0 (by decide))
      (r_add (by omega) (by simp only [reg]; omega) (by omega) (hq 1 (by decide))
      (r_store (by omega) (by omega) ?_ (hq 2 (by decide))
      (r_jump (hq 3 (by decide)) (.refl _))))
  · refine blk_intro chain (by decide) (Rel.write_eq hG ?_ hfa hfs ?_ ?_)
    · scratch hG
    · upd; rw [hR.b, hR.regs]; upd
    · upd; rw [hR.one, hR.regs]; upd
  · upd; rw [hR.b, hR.regs]; (try upd); omega

theorem block_load (hG : Geo r W B w) (hx : InputFits w x) (hi : i < q.length) {dd a : Fin r}
    (hqi : q[i] = .op (.load dd a)) (hR : Rel B w x d m x []) :
    Step W B w x q (P + K * i) m J (P + K * (i + 1)) (d.set dd (d.mem (d.regs a))) := by
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  have hc := hG.cells; have hd := dd.isLt; have ha := a.isLt
  have hq' : ∀ k < 11, (compile q)[P + K * i + k]? =
      some ((decode (reg a) (reg dd) (P + K * i)).getD k .halt) := fun k hk => by
    rw [hq k (by unfold K; omega)]
    simp only [block, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < (decode (reg a) (reg dd) (P + K * i)).length by
        simp [decode]; omega), Option.getD_some]
  obtain ⟨m', k, hk, hrun, h1, h2⟩ := decode_run (J := J) (O := []) hG hx hq'
    (by simp only [reg]; omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
    hR.b hR.one (hR.regs a) (hR.regFit a) (hR.mem _ (hR.regFit a)) (hR.memFit _)
  rw [show P + K * i + 11 = P + K * (i + 1) by unfold K; omega] at hrun
  refine blk_intro hrun hk (Rel.agree hG (hR.setReg hG dd (hR.memFit _)) fun c hc' => ?_)
  by_cases e : c = reg dd
  · subst e; rw [h1, Function.update_self]
  · rw [Function.update_of_ne e]; exact h2 c e (by omega) (by omega) (by omega)

theorem block_jump (hi : i < q.length) {t : ℕ} (hqi : q[i] = .jump t)
    (hR : Rel B w x d m x []) : Step W B w x q (P + K * i) m J (P + K * t) d := by
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  exact blk_intro (r_jump (hq 0 (by decide)) (.refl _)) (by decide) hR

theorem block_eq (hG : Geo r W B w) (hi : i < q.length) {a b : Fin r} {t : ℕ}
    (hqi : q[i] = .branch (.eq a b) t) (hR : Rel B w x d m x []) :
    Step W B w x q (P + K * i) m J
      (if d.regs a = d.regs b then P + K * t else P + K * (i + 1)) d := by
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  have hc := hG.cells; have ht := hG.top; have ha := a.isLt; have hb := b.isLt
  have hfa := hR.regFit a; have hfb := hR.regFit b
  split_ifs with h
  · have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_sub (by omega) (by simp only [reg]; omega) (by simp only [reg]; omega) (hq 0 (by decide))
        (r_sub (by omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
          (hq 1 (by decide))
        (r_add (by omega) (by omega) (by omega) (hq 2 (by decide))
        (r_jzero_pos (by omega) ?_ (hq 3 (by decide)) (.refl _))))
    · exact blk_intro chain (by decide) (by scratch hG)
    · upd; rw [hR.regs, hR.regs]; upd; omega
  · have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_sub (by omega) (by simp only [reg]; omega) (by simp only [reg]; omega) (hq 0 (by decide))
        (r_sub (by omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
          (hq 1 (by decide))
        (r_add (by omega) (by omega) (by omega) (hq 2 (by decide))
        (r_jzero_neg (by omega) ?_ (hq 3 (by decide))
        (r_jump (hq 4 (by decide)) (.refl _)))))
    · exact blk_intro chain (by decide) (by scratch hG)
    · upd; rw [hR.regs, hR.regs]; upd; omega

theorem block_lt (hG : Geo r W B w) (hi : i < q.length) {a b : Fin r} {t : ℕ}
    (hqi : q[i] = .branch (.lt a b) t) (hR : Rel B w x d m x []) :
    Step W B w x q (P + K * i) m J
      (if d.regs a < d.regs b then P + K * t else P + K * (i + 1)) d := by
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  have hc := hG.cells; have ht := hG.top; have ha := a.isLt; have hb := b.isLt
  have hfa := hR.regFit a; have hfb := hR.regFit b
  split_ifs with h
  · have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_sub (by omega) (by simp only [reg]; omega) (by simp only [reg]; omega) (hq 0 (by decide))
        (r_jzero_neg (by omega) ?_ (hq 1 (by decide))
        (r_jump (hq 2 (by decide)) (.refl _)))
    · exact blk_intro chain (by decide) (by scratch hG)
    · upd; rw [hR.regs, hR.regs]; upd; omega
  · have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_sub (by omega) (by simp only [reg]; omega) (by simp only [reg]; omega) (hq 0 (by decide))
        (r_jzero_pos (by omega) ?_ (hq 1 (by decide)) (.refl _))
    · exact blk_intro chain (by decide) (by scratch hG)
    · upd; rw [hR.regs, hR.regs]; upd; omega

theorem block_bin (hG : Geo r W B w) (hi : i < q.length) {f : BinOp} {dd : Fin r}
    {args : Fin (StandardOp.bin f).arity → Fin r}
    (hqi : q[i] = .op (.alu (.bin f) dd args))
    (hfit : f.eval (d.regs (args (0 : Fin 2))) (d.regs (args (1 : Fin 2))) < 2 ^ w)
    (hR : Rel B w x d m x []) :
    Step W B w x q (P + K * i) m J (P + K * (i + 1))
      (d.set dd (f.eval (d.regs (args (0 : Fin 2))) (d.regs (args (1 : Fin 2))))) := by
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  have hc := hG.cells; have ht := hG.top; have hwd := hG.wide; have hd := dd.isLt
  have h0 := (args (0 : Fin 2)).isLt; have h1 := (args (1 : Fin 2)).isLt
  have hA := hR.regFit (args (0 : Fin 2)); have hB := hR.regFit (args (1 : Fin 2))
  cases f with
  | add =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_add (by simp only [reg]; omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
        (hq 0 (by decide)) (r_jump (hq 1 (by decide)) (.refl _))
    refine blk_intro chain (by decide) (hR.setReg_eq hG dd hfit ?_)
    simp only [BinOp.eval] at hfit ⊢; rw [hR.regs, hR.regs]; upd
  | sub =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_sub (by simp only [reg]; omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
        (hq 0 (by decide)) (r_jump (hq 1 (by decide)) (.refl _))
    refine blk_intro chain (by decide) (hR.setReg_eq hG dd hfit ?_)
    simp only [BinOp.eval] at hfit ⊢; rw [hR.regs, hR.regs]; upd
  | mul =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_mul (by simp only [reg]; omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
        (hq 0 (by decide)) (r_jump (hq 1 (by decide)) (.refl _))
    refine blk_intro chain (by decide) (hR.setReg_eq hG dd hfit ?_)
    simp only [BinOp.eval] at hfit ⊢; rw [hR.regs, hR.regs]
    exact Nat.mod_eq_of_lt (by omega)
  | div =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_div (by simp only [reg]; omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
        (hq 0 (by decide)) (r_jump (hq 1 (by decide)) (.refl _))
    refine blk_intro chain (by decide) (hR.setReg_eq hG dd hfit ?_)
    simp only [BinOp.eval] at hfit ⊢; rw [hR.regs, hR.regs]
    exact Nat.mod_eq_of_lt (by omega)
  | and =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_and (by simp only [reg]; omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
        (hq 0 (by decide)) (r_jump (hq 1 (by decide)) (.refl _))
    refine blk_intro chain (by decide) (hR.setReg_eq hG dd hfit ?_)
    simp only [BinOp.eval] at hfit ⊢; rw [hR.regs, hR.regs]
    exact Nat.mod_eq_of_lt (by omega)
  | shiftLeft =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_shiftl (by simp only [reg]; omega) (by simp only [reg]; omega)
        (by simp only [reg]; omega) (hq 0 (by decide)) (r_jump (hq 1 (by decide)) (.refl _))
    refine blk_intro chain (by decide) (hR.setReg_eq hG dd hfit ?_)
    simp only [BinOp.eval, Nat.shiftLeft_eq] at hfit ⊢; rw [hR.regs, hR.regs]
    exact Nat.mod_eq_of_lt (by omega)
  | mod =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_div (by omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
        (hq 0 (by decide))
      (r_mul (by omega) (by omega) (by simp only [reg]; omega) (hq 1 (by decide))
      (r_sub (by simp only [reg]; omega) (by simp only [reg]; omega) (by omega)
        (hq 2 (by decide))
      (r_jump (hq 3 (by decide)) (.refl _))))
    refine blk_intro chain (by decide) (Rel.setReg_eq hG ?_ dd hfit ?_)
    · scratch hG
    · simp only [BinOp.eval] at hfit ⊢
      have e1 := Nat.div_le_self (d.regs (args (0 : Fin 2))) (d.regs (args (1 : Fin 2)))
      have e2 := Nat.div_mul_le_self (d.regs (args (0 : Fin 2))) (d.regs (args (1 : Fin 2)))
      have e3 := Nat.div_add_mod (d.regs (args (0 : Fin 2))) (d.regs (args (1 : Fin 2)))
      rw [Nat.mul_comm] at e3
      upd; rw [hR.regs, hR.regs]; upd; omega
  | or =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_and (by omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
        (hq 0 (by decide))
      (r_sub (by omega) (by simp only [reg]; omega) (by omega) (hq 1 (by decide))
      (r_add (by simp only [reg]; omega) (by simp only [reg]; omega) (by omega)
        (hq 2 (by decide))
      (r_jump (hq 3 (by decide)) (.refl _))))
    refine blk_intro chain (by decide) (Rel.setReg_eq hG ?_ dd hfit ?_)
    · scratch hG
    · simp only [BinOp.eval] at hfit ⊢
      have e1 := Nat.and_le_left (n := d.regs (args (0 : Fin 2))) (m := d.regs (args (1 : Fin 2)))
      have e2 := Nat.and_le_right (n := d.regs (args (0 : Fin 2))) (m := d.regs (args (1 : Fin 2)))
      have e3 := or_add_and (d.regs (args (0 : Fin 2))) (d.regs (args (1 : Fin 2)))
      upd; rw [hR.regs, hR.regs]; upd; omega
  | xor =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_and (by omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
        (hq 0 (by decide))
      (r_sub (by omega) (by simp only [reg]; omega) (by omega) (hq 1 (by decide))
      (r_add (by omega) (by simp only [reg]; omega) (by omega) (hq 2 (by decide))
      (r_sub (by simp only [reg]; omega) (by omega) (by omega) (hq 3 (by decide))
      (r_jump (hq 4 (by decide)) (.refl _)))))
    refine blk_intro chain (by decide) (Rel.setReg_eq hG ?_ dd hfit ?_)
    · scratch hG
    · simp only [BinOp.eval] at hfit ⊢
      have e1 := Nat.and_le_left (n := d.regs (args (0 : Fin 2))) (m := d.regs (args (1 : Fin 2)))
      have e2 := Nat.and_le_right (n := d.regs (args (0 : Fin 2))) (m := d.regs (args (1 : Fin 2)))
      have e3 := add_eq_xor_add_and (d.regs (args (0 : Fin 2))) (d.regs (args (1 : Fin 2)))
      upd; rw [hR.regs, hR.regs]; upd; omega
  | shiftRight =>
    have chain : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩ _ _ :=
      r_set (by omega) 1 (hq 0 (by decide))
      (r_shiftl (by omega) (by omega) (by simp only [reg]; omega) (hq 1 (by decide))
      (r_div (by simp only [reg]; omega) (by simp only [reg]; omega) (by omega)
        (hq 2 (by decide))
      (r_jump (hq 3 (by decide)) (.refl _))))
    refine blk_intro chain (by decide) (Rel.setReg_eq hG ?_ dd hfit ?_)
    · scratch hG
    · simp only [BinOp.eval, Nat.shiftRight_eq_div_pow] at hfit ⊢
      upd; rw [hR.regs, hR.regs]
      rw [Nat.one_mul]
      by_cases hbW : d.regs (args (1 : Fin 2)) < W
      · have := Nat.pow_lt_pow_right (a := 2) (by decide) hbW
        rw [Nat.mod_eq_of_lt this]
        have := Nat.div_le_self (d.regs (args (0 : Fin 2))) (2 ^ d.regs (args (1 : Fin 2)))
        exact Nat.mod_eq_of_lt (by omega)
      · have hdvd : 2 ^ W ∣ 2 ^ d.regs (args (1 : Fin 2)) := Nat.pow_dvd_pow 2 (by omega)
        have hle : 2 ^ W ≤ 2 ^ d.regs (args (1 : Fin 2)) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.div_zero, Nat.zero_mod,
          Nat.div_eq_of_lt (by omega)]

end Lax321932Proofs.Back
