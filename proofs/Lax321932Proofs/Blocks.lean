import Lax321932Proofs.Sim

namespace Lax321932Proofs.Compiler

open Lax321932.WordRAM
open Lax808846.Ram (setCell)

variable {p : SProgram} {w : ℕ} {x : List ℕ} {s : Lax808846.Ram.State}
  {d : Data (nregs p.length)}

theorem pow_W (w : ℕ) : 2 ^ (2 * w + 2) = 4 * (2 ^ w * 2 ^ w) := by
  rw [show 2 * w + 2 = w + w + 2 by omega, pow_add, pow_add]; ring

theorem exists_block {pc₀ pc₁ m : ℕ} {s' : Lax808846.Ram.State} {d' : Data (nregs p.length)}
    (h : Runs (2 * w + 2) (compile p) ⟨pc₀, d⟩ ⟨pc₁, d'⟩ m) (hm : m ≤ K)
    (hR : Rel p w x s' d') :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨pc₀, d⟩ ⟨pc₁, d'⟩ m ∧ Rel p w x s' d' :=
  ⟨d', m, hm, h, hR⟩

theorem block_set {i a v : ℕ} (hi : i < p.length) (hp : p[i] = .set a v) (hpc : s.pc = i)
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x { s with pc := s.pc + 1, mem := Lax808846.Ram.setCell w s.mem a v } d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.one_le_two_pow (n := w)
  have hW := pow_W w
  have s0 := hR.slots i hi 0 (by decide)
  have s1 := hR.slots i hi 1 (by decide)
  simp only [hp, field, fields] at s0 s1
  apply exists_block
  · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
      (runs_op (hq 1 (by decide)) eval_store
      (runs_jump (hq 2 (by decide)) (.refl _)))
    simp only [BinOp.eval, hR.b, s0]
    have := Nat.mod_lt a (Nat.two_pow_pos w); nlinarith
  · decide
  · have e1 : ∀ v', (d.set rT1 v').regs (slot i 1) = d.regs (slot i 1) := fun v' => by
      simp only [set_regs]; exact Function.update_of_ne (slot_ne hi (by decide) _ (by simp)) _ _
    simp only [set_regs, Function.update_self, BinOp.eval, e1, s0, s1, hR.b]
    exact (hR.setT (by simp) _).setCell hx a v _

theorem block_bin {i a b c : ℕ} (hi : i < p.length) (f : BinOp) (g : ℕ → ℕ → ℕ)
    (hblock : block p i p[i] = block.binBlock p i f)
    (hf : fields p[i] = (a, b, c))
    (hfg : ∀ u v, f.eval u v = g u v)
    (hg : ∀ u v, u < 2 ^ w → v < 2 ^ w → g u v < 4 * (2 ^ w * 2 ^ w))
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x
        { s with pc := s.pc + 1, mem := setCell w s.mem a (g (s.mem (b % 2 ^ w)) (s.mem (c % 2 ^ w))) }
        d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hblock] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  have s0 := hR.slots i hi 0 (by decide)
  have s1 := hR.slots i hi 1 (by decide)
  have s2 := hR.slots i hi 2 (by decide)
  simp only [field, hf] at s0 s1 s2
  have m1 := hR.memWork (b % 2 ^ w) (Nat.mod_lt _ hB)
  have m2 := hR.memWork (c % 2 ^ w) (Nat.mod_lt _ hB)
  have u1 := hR.srcMem (b % 2 ^ w)
  have u2 := hR.srcMem (c % 2 ^ w)
  have ma := Nat.mod_lt a hB
  have mb := Nat.mod_lt b hB
  have mc := Nat.mod_lt c hB
  apply exists_block
  · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
      (runs_op (hq 1 (by decide)) eval_load
      (runs_op (hq 2 (by decide)) (eval_bin ?_)
      (runs_op (hq 3 (by decide)) eval_load
      (runs_op (hq 4 (by decide)) (eval_bin ?_)
      (runs_op (hq 5 (by decide)) (eval_bin ?_)
      (runs_op (hq 6 (by decide)) (eval_bin ?_)
      (runs_op (hq 7 (by decide)) eval_store
      (runs_jump (hq 8 (by decide)) (.refl _)))))))))
    all_goals (try regs_simp)
    all_goals (try simp only [hfg])
    all_goals (try simp only [BinOp.eval, hR.b, s0, s1, s2, m1, m2])
    · rw [hW]; nlinarith
    · rw [hW]; nlinarith
    · rw [hW]; exact hg _ _ u1 u2
    · rw [hW]; have := Nat.mod_lt (g (s.mem (b % 2 ^ w)) (s.mem (c % 2 ^ w))) hB; nlinarith
    · rw [hW]; nlinarith
  · decide
  · regs_simp
    simp only [hfg]
    simp only [BinOp.eval, hR.b, s0, s1, s2, m1, m2]
    refine Rel.setCell' ?_ hx rfl rfl
    repeat refine Rel.setT (by simp) ?_ _
    exact hR

/-- Common facts at the start of block `i`. -/
theorem slots_of {i : ℕ} (hi : i < p.length) {a b c : ℕ} (hf : fields p[i] = (a, b, c))
    (hR : Rel p w x s d) :
    d.regs (slot i 0) = a % 2 ^ w ∧ d.regs (slot i 1) = b % 2 ^ w ∧
      d.regs (slot i 2) = c % 2 ^ w := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [hR.slots i hi _ (by decide)]; simp [field, hf]

theorem block_load {i a b : ℕ} (hi : i < p.length) (hp : p[i] = .load a b)
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x
        { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem (s.mem (b % 2 ^ w) % 2 ^ w)) }
        d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  obtain ⟨s0, s1, -⟩ := slots_of hi (a := a) (b := b) (c := 0) (by simp [hp, fields]) hR
  have u1 := hR.srcMem (b % 2 ^ w)
  have m1 := hR.memWork (b % 2 ^ w) (Nat.mod_lt _ hB)
  have m2 := hR.memWork (s.mem (b % 2 ^ w)) u1
  have ma := Nat.mod_lt a hB
  have mb := Nat.mod_lt b hB
  apply exists_block
  · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
      (runs_op (hq 1 (by decide)) eval_load
      (runs_op (hq 2 (by decide)) (eval_bin ?_)
      (runs_op (hq 3 (by decide)) eval_load
      (runs_op (hq 4 (by decide)) (eval_bin ?_)
      (runs_op (hq 5 (by decide)) eval_store
      (runs_jump (hq 6 (by decide)) (.refl _)))))))
    all_goals (try regs_simp)
    all_goals simp only [BinOp.eval, hR.b, s0, s1, m1]
    all_goals rw [hW]; nlinarith
  · decide
  · regs_simp
    simp only [BinOp.eval, hR.b, s0, s1, m1, m2]
    refine Rel.setCell' ?_ hx rfl ?_
    · repeat refine Rel.setT (by simp) ?_ _
      exact hR
    · rw [Nat.mod_eq_of_lt u1, Nat.mod_eq_of_lt (hR.srcMem _)]

theorem block_store {i a b : ℕ} (hi : i < p.length) (hp : p[i] = .store a b)
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x
        { s with pc := s.pc + 1, mem := setCell w s.mem (s.mem (a % 2 ^ w)) (s.mem (b % 2 ^ w)) }
        d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  obtain ⟨s0, s1, -⟩ := slots_of hi (a := a) (b := b) (c := 0) (by simp [hp, fields]) hR
  have u0 := hR.srcMem (a % 2 ^ w)
  have u1 := hR.srcMem (b % 2 ^ w)
  have m0 := hR.memWork (a % 2 ^ w) (Nat.mod_lt _ hB)
  have m1 := hR.memWork (b % 2 ^ w) (Nat.mod_lt _ hB)
  have ma := Nat.mod_lt a hB
  have mb := Nat.mod_lt b hB
  apply exists_block
  · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
      (runs_op (hq 1 (by decide)) eval_load
      (runs_op (hq 2 (by decide)) (eval_bin ?_)
      (runs_op (hq 3 (by decide)) (eval_bin ?_)
      (runs_op (hq 4 (by decide)) eval_load
      (runs_op (hq 5 (by decide)) eval_store
      (runs_jump (hq 6 (by decide)) (.refl _)))))))
    all_goals (try regs_simp)
    all_goals simp only [BinOp.eval, hR.b, s0, s1, m0]
    all_goals rw [hW]; nlinarith
  · decide
  · regs_simp
    simp only [BinOp.eval, hR.b, s0, s1, m0, m1]
    refine Rel.setCell' ?_ hx ?_ ?_
    · repeat refine Rel.setT (by simp) ?_ _
      exact hR
    · rw [Nat.mod_eq_of_lt u0]
    · rw [Nat.mod_eq_of_lt u1]

theorem block_not {i a b : ℕ} (hi : i < p.length) (hp : p[i] = .not a b)
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x
        { s with pc := s.pc + 1, mem := setCell w s.mem a (2 ^ w - 1 - s.mem (b % 2 ^ w)) }
        d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  obtain ⟨s0, s1, -⟩ := slots_of hi (a := a) (b := b) (c := 0) (by simp [hp, fields]) hR
  have u1 := hR.srcMem (b % 2 ^ w)
  have m1 := hR.memWork (b % 2 ^ w) (Nat.mod_lt _ hB)
  have ma := Nat.mod_lt a hB
  have mb := Nat.mod_lt b hB
  apply exists_block
  · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
      (runs_op (hq 1 (by decide)) eval_load
      (runs_op (hq 2 (by decide)) (eval_bin ?_)
      (runs_op (hq 3 (by decide)) (eval_bin ?_)
      (runs_op (hq 4 (by decide)) eval_store
      (runs_jump (hq 5 (by decide)) (.refl _))))))
    all_goals (try regs_simp)
    all_goals simp only [BinOp.eval, hR.b, hR.bm1, s0, s1, m1]
    all_goals rw [hW]
    all_goals first | nlinarith | (have : 2 ^ w - 1 - s.mem (b % 2 ^ w) ≤ 2 ^ w := by omega
                                   nlinarith)
  · decide
  · regs_simp
    simp only [BinOp.eval, hR.b, hR.bm1, s0, s1, m1]
    refine Rel.setCell' ?_ hx rfl ?_
    · repeat refine Rel.setT (by simp) ?_ _
      exact hR
    · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem block_inputLength {i a : ℕ} (hi : i < p.length) (hp : p[i] = .inputLength a)
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x { s with pc := s.pc + 1, mem := setCell w s.mem a s.input.length } d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  obtain ⟨s0, -, -⟩ := slots_of hi (a := a) (b := 0) (c := 0) (by simp [hp, fields]) hR
  have ma := Nat.mod_lt a hB
  apply exists_block
  · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
      (runs_op (hq 1 (by decide)) eval_store
      (runs_jump (hq 2 (by decide)) (.refl _)))
    simp only [BinOp.eval, hR.b, s0]
    rw [hW]; nlinarith
  · decide
  · regs_simp
    simp only [BinOp.eval, hR.b, s0, hR.len]
    refine Rel.setCell' ?_ hx rfl ?_
    · repeat refine Rel.setT (by simp) ?_ _
      exact hR
    · rw [hR.input, Nat.mod_eq_of_lt hx]

theorem block_shiftl {i a b c : ℕ} (hi : i < p.length) (hp : p[i] = .shiftl a b c)
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x
        { s with pc := s.pc + 1,
                 mem := setCell w s.mem a (s.mem (b % 2 ^ w) * 2 ^ s.mem (c % 2 ^ w)) } d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  obtain ⟨s0, s1, s2⟩ := slots_of hi (a := a) (b := b) (c := c) (by simp [hp, fields]) hR
  have u1 := hR.srcMem (b % 2 ^ w)
  have m1 := hR.memWork (b % 2 ^ w) (Nat.mod_lt _ hB)
  have m2 := hR.memWork (c % 2 ^ w) (Nat.mod_lt _ hB)
  have ma := Nat.mod_lt a hB
  have mb := Nat.mod_lt b hB
  have mc := Nat.mod_lt c hB
  by_cases hv : s.mem (c % 2 ^ w) < w
  · have hpow : 2 ^ s.mem (c % 2 ^ w) < 2 ^ w := Nat.pow_lt_pow_right (by decide) hv
    have hprod : s.mem (b % 2 ^ w) * 2 ^ s.mem (c % 2 ^ w) < 2 ^ w * 2 ^ w :=
      Nat.mul_lt_mul'' u1 hpow
    apply exists_block
    · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
        (runs_op (hq 1 (by decide)) eval_load
        (runs_op (hq 2 (by decide)) (eval_bin ?_)
        (runs_op (hq 3 (by decide)) eval_load
        (runs_op (hq 4 (by decide)) (eval_bin ?_)
        (runs_branch_pos (hq 5 (by decide)) ?_
        (runs_op (hq 8 (by decide)) (eval_bin ?_)
        (runs_op (hq 9 (by decide)) (eval_bin ?_)
        (runs_op (hq 10 (by decide)) eval_store
        (runs_jump (hq 11 (by decide)) (.refl _))))))))))
      all_goals (try simp only [Cond.Holds])
      all_goals (try regs_simp)
      all_goals simp only [BinOp.eval, hR.b, hR.wr, s0, s1, s2, m1, m2, Nat.shiftLeft_eq]
      all_goals first | exact hv | (rw [hW]; nlinarith) |
        (have := Nat.mod_lt (s.mem (b % 2 ^ w) * 2 ^ s.mem (c % 2 ^ w)) hB
         rw [hW]; nlinarith)
    · decide
    · regs_simp
      simp only [BinOp.eval, hR.b, s0, s1, s2, m1, m2, Nat.shiftLeft_eq]
      refine Rel.setCell' ?_ hx rfl rfl
      repeat refine Rel.setT (by simp) ?_ _
      exact hR
  · apply exists_block
    · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
        (runs_op (hq 1 (by decide)) eval_load
        (runs_op (hq 2 (by decide)) (eval_bin ?_)
        (runs_op (hq 3 (by decide)) eval_load
        (runs_op (hq 4 (by decide)) (eval_bin ?_)
        (runs_branch_neg (hq 5 (by decide)) ?_
        (runs_op (hq 6 (by decide)) eval_store
        (runs_jump (hq 7 (by decide)) (.refl _))))))))
      all_goals (try simp only [Cond.Holds])
      all_goals (try regs_simp)
      all_goals simp only [BinOp.eval, hR.b, hR.wr, s0, s1, s2, m1, m2]
      all_goals first | exact hv | (rw [hW]; nlinarith)
    · decide
    · regs_simp
      simp only [BinOp.eval, hR.b, hR.z, s0, s1, s2, m1, m2]
      refine Rel.setCell' ?_ hx rfl ?_
      · repeat refine Rel.setT (by simp) ?_ _
        exact hR
      · refine (Nat.mod_eq_zero_of_dvd ?_).symm
        exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by omega)) _

theorem block_jump {i l : ℕ} (hi : i < p.length) (hp : p[i] = .jump l)
    (hR : Rel p w x s d) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩ ⟨label p l, d'⟩ m ∧
      Rel p w x { s with pc := l } d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  exact exists_block (runs_jump (hq 0 (by decide)) (.refl _)) (by decide) (hR.pc l)

theorem block_jzero {i a l : ℕ} (hi : i < p.length) (hp : p[i] = .jzero a l)
    (hR : Rel p w x s d) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (if s.mem (a % 2 ^ w) = 0 then l else i + 1), d'⟩ m ∧
      Rel p w x { s with pc := if s.mem (a % 2 ^ w) = 0 then l else s.pc + 1 } d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  obtain ⟨s0, -, -⟩ := slots_of hi (a := a) (b := 0) (c := 0) (by simp [hp, fields]) hR
  have m0 := hR.memWork (a % 2 ^ w) (Nat.mod_lt _ hB)
  have ma := Nat.mod_lt a hB
  have hfit : BinOp.add.eval (d.regs rB) (d.regs (slot i 0)) < 2 ^ (2 * w + 2) := by
    simp only [BinOp.eval, hR.b, s0]; rw [hW]; nlinarith
  have hR' := (hR.setT (t := rT1) (by simp) (BinOp.add.eval (d.regs rB) (d.regs (slot i 0))))
  by_cases h0 : s.mem (a % 2 ^ w) = 0
  · simp only [if_pos h0]
    refine exists_block
      (runs_op (hq 0 (by decide)) (eval_bin hfit)
      (runs_op (hq 1 (by decide)) eval_load
      (runs_branch_pos (hq 2 (by decide)) ?_ (.refl _)))) (by decide)
      ((hR'.setT (by simp) _).pc l)
    simp only [Cond.Holds]; regs_simp; simp only [BinOp.eval, hR.b, s0, m0, hR.z, h0]
  · simp only [if_neg h0]
    refine exists_block
      (runs_op (hq 0 (by decide)) (eval_bin hfit)
      (runs_op (hq 1 (by decide)) eval_load
      (runs_branch_neg (hq 2 (by decide)) ?_
      (runs_jump (hq 3 (by decide)) (.refl _))))) (by decide)
      ((hR'.setT (by simp) _).pc _)
    simp only [Cond.Holds]; regs_simp; simp only [BinOp.eval, hR.b, s0, m0, hR.z]
    exact h0

theorem inp_isEmpty (hR : Rel p w x s d) : s.inp.isEmpty = true ↔ d.regs rCur = d.regs rLen := by
  rw [hR.inp, hR.len, List.isEmpty_iff, List.drop_eq_nil_iff]
  have := hR.cur
  omega

theorem block_jeof {i l : ℕ} (hi : i < p.length) (hp : p[i] = .jeof l)
    (hR : Rel p w x s d) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (if s.inp.isEmpty then l else i + 1), d'⟩ m ∧
      Rel p w x { s with pc := if s.inp.isEmpty then l else s.pc + 1 } d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  by_cases h0 : s.inp.isEmpty = true
  · simp only [h0, if_true]
    exact exists_block (runs_branch_pos (hq 0 (by decide)) ((inp_isEmpty hR).1 h0) (.refl _))
      (by decide) (hR.pc l)
  · simp only [h0, Bool.false_eq_true, if_false]
    exact exists_block
      (runs_branch_neg (hq 0 (by decide)) (fun h => h0 ((inp_isEmpty hR).2 h))
      (runs_jump (hq 1 (by decide)) (.refl _))) (by decide) (hR.pc _)

theorem block_inputLoad {i a b : ℕ} (hi : i < p.length) (hp : p[i] = .inputLoad a b)
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w) (hxv : ∀ v ∈ x, v < 2 ^ w) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x
        { s with pc := s.pc + 1,
                 mem := setCell w s.mem a (s.input[s.mem (b % 2 ^ w) % 2 ^ w]?.getD 0) } d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  obtain ⟨s0, s1, -⟩ := slots_of hi (a := a) (b := b) (c := 0) (by simp [hp, fields]) hR
  have u1 := hR.srcMem (b % 2 ^ w)
  have m1 := hR.memWork (b % 2 ^ w) (Nat.mod_lt _ hB)
  have ma := Nat.mod_lt a hB
  have mb := Nat.mod_lt b hB
  rw [Nat.mod_eq_of_lt u1]
  by_cases hv : s.mem (b % 2 ^ w) < x.length
  · have mi := hR.memIn _ hv
    have xv := hxv _ (List.getElem_mem hv)
    apply exists_block
    · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
        (runs_op (hq 1 (by decide)) eval_load
        (runs_op (hq 2 (by decide)) (eval_bin ?_)
        (runs_branch_pos (hq 3 (by decide)) ?_
        (runs_op (hq 6 (by decide)) (eval_bin ?_)
        (runs_op (hq 7 (by decide)) eval_load
        (runs_op (hq 8 (by decide)) eval_store
        (runs_jump (hq 9 (by decide)) (.refl _))))))))
      all_goals (try simp only [Cond.Holds])
      all_goals (try regs_simp)
      all_goals simp only [BinOp.eval, hR.b, hR.len, hR.one, s0, s1, m1]
      all_goals first | exact hv | (rw [hW]; nlinarith)
    · decide
    · regs_simp
      simp only [BinOp.eval, hR.b, hR.one, s0, s1, m1, mi]
      refine Rel.setCell' ?_ hx rfl ?_
      · repeat refine Rel.setT (by simp) ?_ _
        exact hR
      · rw [hR.input, List.getElem?_eq_getElem hv, Option.getD_some, Nat.mod_eq_of_lt xv]
  · apply exists_block
    · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
        (runs_op (hq 1 (by decide)) eval_load
        (runs_op (hq 2 (by decide)) (eval_bin ?_)
        (runs_branch_neg (hq 3 (by decide)) ?_
        (runs_op (hq 4 (by decide)) eval_store
        (runs_jump (hq 5 (by decide)) (.refl _))))))
      all_goals (try simp only [Cond.Holds])
      all_goals (try regs_simp)
      all_goals simp only [BinOp.eval, hR.b, hR.len, s0, s1, m1]
      all_goals first | exact hv | (rw [hW]; nlinarith)
    · decide
    · regs_simp
      simp only [BinOp.eval, hR.b, hR.z, s0, s1, m1]
      refine Rel.setCell' ?_ hx rfl ?_
      · repeat refine Rel.setT (by simp) ?_ _
        exact hR
      · rw [hR.input, List.getElem?_eq_none (by omega)]; rfl

theorem block_read {i a : ℕ} (hi : i < p.length) (hp : p[i] = .read a)
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w) (hxv : ∀ v ∈ x, v < 2 ^ w)
    (hc : d.regs rCur < x.length) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x
        { s with pc := s.pc + 1, mem := setCell w s.mem a x[d.regs rCur],
                 inp := x.drop (d.regs rCur + 1) } d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  obtain ⟨s0, -, -⟩ := slots_of hi (a := a) (b := 0) (c := 0) (by simp [hp, fields]) hR
  have mi := hR.memIn _ hc
  have ma := Nat.mod_lt a hB
  apply exists_block
  · refine runs_branch_neg (hq 0 (by decide)) ?_
      (runs_op (hq 1 (by decide)) (eval_bin ?_)
      (runs_op (hq 2 (by decide)) eval_load
      (runs_op (hq 3 (by decide)) (eval_bin ?_)
      (runs_op (hq 4 (by decide)) eval_store
      (runs_op (hq 5 (by decide)) (eval_bin ?_)
      (runs_jump (hq 6 (by decide)) (.refl _)))))))
    all_goals (try simp only [Cond.Holds])
    all_goals (try regs_simp)
    all_goals simp only [BinOp.eval, hR.b, hR.len, hR.one, s0, mi]
    all_goals first | omega | (rw [hW]; nlinarith)
  · decide
  · regs_simp
    simp only [BinOp.eval, hR.b, hR.one, s0, mi]
    have xv : x[d.regs rCur] < 2 ^ w := hxv _ (List.getElem_mem hc)
    refine Rel.setCur (x := x) (c := d.regs rCur + 1)
      (s := { s with pc := s.pc + 1, mem := setCell w s.mem a x[d.regs rCur] }) ?_ (by omega)
    refine Rel.setCell' ?_ hx rfl (Nat.mod_eq_of_lt xv).symm
    repeat refine Rel.setT (by simp) ?_ _
    exact hR

theorem block_write {i a : ℕ} (hi : i < p.length) (hp : p[i] = .write a)
    (hR : Rel p w x s d) (hx : x.length < 2 ^ w)
    (hout : 2 * 2 ^ w + (s.out.length + 1) < 2 ^ (2 * w + 2)) :
    ∃ d' m, m ≤ K ∧ Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩
      ⟨label p (i + 1), d'⟩ m ∧
      Rel p w x { s with pc := s.pc + 1, out := s.out ++ [s.mem (a % 2 ^ w) % 2 ^ w] } d' := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  obtain ⟨s0, -, -⟩ := slots_of hi (a := a) (b := 0) (c := 0) (by simp [hp, fields]) hR
  have u0 := hR.srcMem (a % 2 ^ w)
  have m0 := hR.memWork (a % 2 ^ w) (Nat.mod_lt _ hB)
  have ma := Nat.mod_lt a hB
  apply exists_block
  · refine runs_op (hq 0 (by decide)) (eval_bin ?_)
      (runs_op (hq 1 (by decide)) eval_load
      (runs_op (hq 2 (by decide)) eval_load
      (runs_op (hq 3 (by decide)) (eval_bin ?_)
      (runs_op (hq 4 (by decide)) (eval_bin ?_)
      (runs_op (hq 5 (by decide)) (eval_bin ?_)
      (runs_op (hq 6 (by decide)) eval_store
      (runs_op (hq 7 (by decide)) eval_store
      (runs_jump (hq 8 (by decide)) (.refl _)))))))))
    all_goals (try regs_simp)
    all_goals simp only [BinOp.eval, hR.b, hR.out, hR.one, hR.outLen, s0, m0]
    all_goals first | omega | (rw [hW]; nlinarith)
  · decide
  · regs_simp
    simp only [BinOp.eval, hR.b, hR.out, hR.one, hR.outLen, s0, m0]
    rw [Nat.mod_eq_of_lt u0]
    refine (Rel.writeOut ?_ hx _)
    repeat refine Rel.setT (by simp) ?_ _
    exact hR

theorem block_halt {i : ℕ} (hi : i < p.length) (hp : p[i] = .halt) :
    Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩ ⟨label p p.length, d⟩ 1 := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  exact runs_jump (hq 0 (by decide)) (.refl _)

theorem block_read_eof {i a : ℕ} (hi : i < p.length) (hp : p[i] = .read a)
    (hc : d.regs rCur = d.regs rLen) :
    Runs (2 * w + 2) (compile p) ⟨P p + K * i, d⟩ ⟨label p p.length, d⟩ 1 := by
  have hq := fun o (ho : o < K) => compile_block p hi ho
  simp only [hp] at hq
  exact runs_branch_pos (hq 0 (by decide)) hc (.refl _)
