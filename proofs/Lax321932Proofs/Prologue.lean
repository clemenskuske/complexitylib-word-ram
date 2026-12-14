import Lax321932Proofs.Blocks

/-!
The prologue: from the initial target state, it sets up the fixed registers and reduces
every instruction field modulo `B`, reaching the first block in the simulation relation with
the initial source state.
-/

namespace Lax321932Proofs.Compiler

open Lax321932.WordRAM

section Horner

variable {n W B : ℕ}

theorem horner_step (o b B : ℕ) : (o % B + o % B + b) % B = (b + 2 * o) % B := by
  conv_rhs => rw [← Nat.div_add_mod o B]
  rw [show b + 2 * (B * (o / B) + o % B) = (o % B + o % B + b) + B * (2 * (o / B)) by ring,
    Nat.add_mul_mod_self_left]

/-- Horner's rule leaves `ofDigits 2 L % B` in a literal register that starts at zero. -/
theorem horner_eval (dr : Fin (nregs n)) (hdr : 13 ≤ dr.val) (L : List ℕ)
    (hL : ∀ b ∈ L, b < 2) (d : Data (nregs n)) (hZ : d.regs rZ = 0) (hO : d.regs rOne = 1)
    (hBr : d.regs rB = B) (hBpos : 0 < B) (hfit : 2 * B < 2 ^ W) (h0 : d.regs dr = 0) :
    evalOps W (horner dr L) d = some (d.set dr (Nat.ofDigits 2 L % B)) := by
  have ne : ∀ t : Fin (nregs n), t.val < 13 → t ≠ dr := fun t ht e => by subst e; omega
  have rself : ∀ u, (d.set dr u).regs dr = u := fun u => by simp
  have rB' : ∀ u, (d.set dr u).regs rB = B := fun u => by
    simp only [set_regs]; rw [Function.update_of_ne (ne _ (by simp))]; exact hBr
  induction L with
  | nil =>
    simp only [horner, evalOps, Nat.ofDigits, Nat.zero_mod]
    rw [← h0, set_self]
  | cons b L ih =>
    have hb : b < 2 := hL b (by simp)
    rw [horner, evalOps_append, ih (fun c hc => hL c (by simp [hc])), Option.bind_some]
    set v := Nat.ofDigits 2 L % B
    have hv : v < B := Nat.mod_lt _ hBpos
    have rbit : ∀ u, (d.set dr u).regs (if b = 0 then rZ else rOne) = b := fun u => by
      simp only [set_regs]
      split
      · rw [Function.update_of_ne (ne _ (by simp))]; simp_all
      · rw [Function.update_of_ne (ne _ (by simp))]; simp only [hO]; omega
    have e1 : (Op.bin .add dr dr dr).eval W (d.set dr v) = some (d.set dr (v + v)) := by
      rw [eval_bin (by rw [rself]; simp only [BinOp.eval]; omega), set_set, rself]; rfl
    have e2 : (Op.bin .add dr dr (if b = 0 then rZ else rOne)).eval W (d.set dr (v + v)) =
        some (d.set dr (v + v + b)) := by
      rw [eval_bin (by rw [rself, rbit]; simp only [BinOp.eval]; omega), set_set, rself, rbit]
      rfl
    have e3 : (Op.bin .mod dr dr rB).eval W (d.set dr (v + v + b)) =
        some (d.set dr ((v + v + b) % B)) := by
      have := Nat.mod_le (v + v + b) B
      have hf : BinOp.mod.eval ((d.set dr (v + v + b)).regs dr)
          ((d.set dr (v + v + b)).regs rB) < 2 ^ W := by
        rw [rself, rB']; simp only [BinOp.eval]; omega
      rw [eval_bin hf, set_set, rself, rB']
      rfl
    simp only [evalOps, e1, e2, e3, Option.bind_some]
    rw [horner_step, Nat.ofDigits_cons]

end Horner

variable {p : SProgram} {w : ℕ} {x : List ℕ}

/-- The fixed registers after the prologue, and the untouched initial memory. -/
structure Fixed (p : SProgram) (w : ℕ) (x : List ℕ) (d : Data (nregs p.length)) : Prop where
  z : d.regs rZ = 0
  one : d.regs rOne = 1
  wr : d.regs rW = w
  b : d.regs rB = 2 ^ w
  out : d.regs rOut = 2 * 2 ^ w
  bm1 : d.regs rBm1 = 2 ^ w - 1
  len : d.regs rLen = x.length
  cur : d.regs rCur = 0
  mem : d.mem = (Data.init x : Data (nregs p.length)).mem

/-- After the literal registers of the first `k` source instructions are set. -/
structure Lits (p : SProgram) (w : ℕ) (x : List ℕ) (k : ℕ) (d : Data (nregs p.length)) :
    Prop extends Fixed p w x d where
  lits : ∀ i (hi : i < p.length) j, j < 3 →
    d.regs (slot i j) = if i < k then field p[i] j % 2 ^ w else 0

theorem Fixed.setSlot {d : Data (nregs p.length)} (h : Fixed p w x d) {i j : ℕ}
    (hi : i < p.length) (hj : j < 3) (v : ℕ) : Fixed p w x (d.set (slot i j) v) := by
  have e : ∀ t : Fin (nregs p.length), t.val < 13 → (d.set (slot i j) v).regs t = d.regs t :=
    fun t ht => by
      simp only [set_regs]; exact Function.update_of_ne (slot_ne hi hj t ht).symm _ _
  exact ⟨(e rZ (by simp)).trans h.z, (e rOne (by simp)).trans h.one,
    (e rW (by simp)).trans h.wr, (e rB (by simp)).trans h.b, (e rOut (by simp)).trans h.out,
    (e rBm1 (by simp)).trans h.bm1, (e rLen (by simp)).trans h.len,
    (e rCur (by simp)).trans h.cur, h.mem⟩

theorem slot_val_ge {n i j : ℕ} (hi : i < n) (hj : j < 3) :
    13 ≤ (slot i j : Fin (nregs n)).val := by
  rw [slot_val hi hj]; omega

theorem digits_lt_two (m : ℕ) : ∀ b ∈ Nat.digits 2 m, b < 2 :=
  fun _ hb => Nat.digits_lt_base (by decide) hb

theorem pow_fit (w : ℕ) : 2 * 2 ^ w < 2 ^ (2 * w + 2) := by
  rw [pow_W]; have := Nat.one_le_two_pow (n := w); nlinarith

/-- Setting the literal registers of instruction `k`. -/
theorem slotOps_eval {k : ℕ} (hk : k < p.length) {d : Data (nregs p.length)}
    (h : Lits p w x k d) :
    ∃ d', evalOps (2 * w + 2) (slotOps p k) d = some d' ∧ Lits p w x (k + 1) d' := by
  have hB := Nat.two_pow_pos w
  have hfit := pow_fit w
  have hget : p.getD k .halt = p[k] := by simp [List.getD_eq_getElem?_getD, hk]
  set v0 := Nat.ofDigits 2 (Nat.digits 2 (field p[k] 0)) % 2 ^ w
  set v1 := Nat.ofDigits 2 (Nat.digits 2 (field p[k] 1)) % 2 ^ w
  set v2 := Nat.ofDigits 2 (Nat.digits 2 (field p[k] 2)) % 2 ^ w
  have z0 : ∀ j, j < 3 → d.regs (slot k j) = 0 := fun j hj => by
    rw [h.lits k hk j hj, if_neg (lt_irrefl k)]
  have F1 := h.toFixed.setSlot hk (j := 0) (by decide) v0
  have F2 := F1.setSlot hk (j := 1) (by decide) v1
  have F3 := F2.setSlot hk (j := 2) (by decide) v2
  have ne : ∀ j j', j < 3 → j' < 3 → j ≠ j' →
      (slot k j : Fin (nregs p.length)) ≠ slot k j' := fun j j' hj hj' hne e =>
    hne (slot_inj hk hj hk hj' e).2
  refine ⟨((d.set (slot k 0) v0).set (slot k 1) v1).set (slot k 2) v2, ?_, ?_⟩
  · rw [slotOps, hget, evalOps_append, evalOps_append,
      horner_eval _ (slot_val_ge hk (by decide)) _ (digits_lt_two _) d h.z h.one h.b hB hfit
        (z0 0 (by decide)), Option.bind_some,
      horner_eval _ (slot_val_ge hk (by decide)) _ (digits_lt_two _) _ F1.z F1.one F1.b hB hfit
        (by simp only [set_regs]; rw [Function.update_of_ne (ne 1 0 (by decide) (by decide)
          (by decide))]; exact z0 1 (by decide)), Option.bind_some,
      horner_eval _ (slot_val_ge hk (by decide)) _ (digits_lt_two _) _ F2.z F2.one F2.b hB hfit
        (by simp only [set_regs]; rw [Function.update_of_ne (ne 2 1 (by decide) (by decide)
          (by decide)), Function.update_of_ne (ne 2 0 (by decide) (by decide) (by decide))]
            exact z0 2 (by decide))]
  · refine { F3 with lits := ?_ }
    intro i hi j hj
    simp only [set_regs]
    by_cases hik : i = k
    · subst hik
      simp only [lt_add_one, if_true, v0, v1, v2, Nat.ofDigits_digits]
      rcases j with _ | _ | _ | j
      · rw [Function.update_of_ne (ne 0 2 (by decide) (by decide) (by decide)),
          Function.update_of_ne (ne 0 1 (by decide) (by decide) (by decide)),
          Function.update_self]
      · rw [Function.update_of_ne (ne 1 2 (by decide) (by decide) (by decide)),
          Function.update_self]
      · rw [Function.update_self]
      · omega
    · have hs : ∀ j', j' < 3 → (slot i j : Fin (nregs p.length)) ≠ slot k j' :=
        fun j' hj' e => hik (slot_inj hi hj hk hj' e).1
      rw [Function.update_of_ne (hs 2 (by decide)), Function.update_of_ne (hs 1 (by decide)),
        Function.update_of_ne (hs 0 (by decide)), h.lits i hi j hj]
      by_cases hlt : i < k
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]

/-- Setting the literal registers of the first `k` instructions. -/
theorem slots_eval {k : ℕ} (hk : k ≤ p.length) {d : Data (nregs p.length)}
    (h : Lits p w x 0 d) :
    ∃ d', evalOps (2 * w + 2) ((List.range k).flatMap (slotOps p)) d = some d' ∧
      Lits p w x k d' := by
  induction k with
  | zero => exact ⟨d, rfl, h⟩
  | succ k ih =>
    obtain ⟨d₁, h₁, H₁⟩ := ih (by omega)
    obtain ⟨d₂, h₂, H₂⟩ := slotOps_eval (by omega) H₁
    refine ⟨d₂, ?_, H₂⟩
    rw [List.range_succ, List.flatMap_append, evalOps_append, h₁, Option.bind_some,
      List.flatMap_singleton, h₂]

theorem exists_eval {os : List (Op (nregs p.length))} {d₀ d : Data (nregs p.length)} {k : ℕ}
    (h : evalOps (2 * w + 2) os d₀ = some d) (h' : Lits p w x k d) :
    ∃ d, evalOps (2 * w + 2) os d₀ = some d ∧ Lits p w x k d := ⟨d, h, h'⟩

/-- The header sets up the fixed registers. -/
theorem header_eval :
    ∃ d, evalOps (2 * w + 2) header (Data.init x : Data (nregs p.length)) = some d ∧
      Lits p w x 0 d := by
  have hB := Nat.two_pow_pos w
  have hW := pow_W w
  have h2 : 2 < 2 ^ (2 * w + 2) := by rw [hW]; nlinarith
  have hw : w < 2 ^ w := Nat.lt_two_pow_self
  apply exists_eval
  · simp only [header, evalOps, eval_width, Option.bind_some]
    rw [eval_const h2, Option.bind_some, eval_bin ?_, Option.bind_some, eval_bin ?_,
      Option.bind_some, eval_const (by omega), Option.bind_some, eval_bin ?_, Option.bind_some,
      eval_bin ?_, Option.bind_some, eval_bin ?_, Option.bind_some, eval_load]
    · rfl
    all_goals (try regs_simp)
    all_goals simp only [BinOp.eval, Nat.shiftLeft_eq, one_mul, Nat.add_sub_cancel,
      show 2 * w / 2 = w by omega]
    all_goals first | omega | (rw [hW]; nlinarith [Nat.sub_le (2 ^ w) 1])
  · constructor
    · constructor <;> (try regs_simp) <;>
        simp [BinOp.eval, Nat.shiftLeft_eq, show 2 * w / 2 = w by omega, Data.init]
      omega
    · intro i hi j hj
      regs_simp
      simp [Data.init]

/-- The prologue reaches the first block in the simulation relation. -/
theorem prologue_runs (hx : x.length < 2 ^ w) :
    ∃ d, Runs (2 * w + 2) (compile p) (State.init x) ⟨P p, d⟩ (P p) ∧
      Rel p w x (Lax808846.Ram.initState x) d := by
  have hB := Nat.two_pow_pos w
  obtain ⟨d₁, h₁, H₁⟩ := header_eval (p := p) (w := w) (x := x)
  obtain ⟨d₂, h₂, H₂⟩ := slots_eval (k := p.length) le_rfl H₁
  have he : evalOps (2 * w + 2) (prologue p) (Data.init x) = some d₂ := by
    rw [prologue, evalOps_append, h₁, Option.bind_some, h₂]
  have hr := runs_ops (q := compile p) (pc := 0)
    (fun k hk => by rw [Nat.zero_add]; exact compile_prologue p hk) he
  rw [Nat.zero_add] at hr
  refine ⟨d₂, hr, ?_⟩
  have hmem := H₂.mem
  exact
    { z := H₂.z, one := H₂.one, wr := H₂.wr, b := H₂.b, out := H₂.out, bm1 := H₂.bm1,
      len := H₂.len
      cur := by rw [H₂.cur]; omega
      slots := fun i hi j hj => by rw [H₂.lits i hi j hj, if_pos hi]
      input := rfl
      inp := by rw [H₂.cur]; rfl
      memIn := fun i hi => by
        rw [hmem]; simp [Data.init, List.getD_eq_getElem?_getD, hi]
      memWork := fun a ha => by
        rw [hmem]; simp only [Data.init]
        rw [if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      srcMem := fun _ => hB
      outLen := by
        rw [hmem]; simp only [Data.init]
        rw [if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      outVal := fun i hi => by simp [Lax808846.Ram.initState] at hi }

end Lax321932Proofs.Compiler
