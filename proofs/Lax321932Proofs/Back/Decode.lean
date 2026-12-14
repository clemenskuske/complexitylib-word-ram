import Lax321932Proofs.Back.Rel

/-!
The `decode` routine reads a simulated memory cell: a stored value `v + 1` gives `v`, and an
untouched cell gives its initial value, read from the input.
-/

namespace Lax321932Proofs.Back

open Lax321932.WordRAM

variable {r W B w : ℕ} {x : List ℕ} {p : LProgram}

theorem initMem_lt (hx : InputFits w x) (a : ℕ) : initMem x a < 2 ^ w := by
  unfold initMem
  split_ifs
  · exact hx.1
  · rw [List.getD_eq_getElem?_getD]
    cases h : x[a - 1]? with
    | none => simp [Nat.two_pow_pos]
    | some v => exact hx.2 v (List.mem_of_getElem? h)

theorem decode_intro {base dst v : ℕ} {m m' : ℕ → ℕ} {J O : List ℕ} {k : ℕ}
    (h : Reach W p ⟨base, m, x, J, O⟩ ⟨base + 11, m', x, J, O⟩ k) (hk : k ≤ 11)
    (h1 : m' dst = v) (h2 : ∀ c, c ≠ dst → c ≠ 10 → c ≠ 11 → c ≠ 12 → m' c = m c) :
    ∃ m' k, k ≤ 11 ∧ Reach W p ⟨base, m, x, J, O⟩ ⟨base + 11, m', x, J, O⟩ k ∧
      m' dst = v ∧ ∀ c, c ≠ dst → c ≠ 10 → c ≠ 11 → c ≠ 12 → m' c = m c :=
  ⟨m', k, hk, h, h1, h2⟩

/-- Simplify reads through updates of distinct cells. -/
macro "upd_simp" : tactic => `(tactic|
  simp (disch := omega) only [Function.update_self, Function.update_of_ne, Nat.mod_eq_of_lt,
    Nat.add_sub_cancel])

theorem decode_run (hG : Geo r W B w) (hx : InputFits w x) {base a dst A v : ℕ}
    {m : ℕ → ℕ} {J O : List ℕ}
    (hq : ∀ k < 11, p[base + k]? = some ((decode a dst base).getD k .halt))
    (ha : a < 14 + r) (ha' : a ≠ 10 ∧ a ≠ 11 ∧ a ≠ 12) (hdst : dst < 14 + r)
    (hmB : m cB = B) (hm1 : m cOne = 1) (hA : m a = A) (hAw : A < 2 ^ w)
    (henc : Enc x (m (B + A)) v A) (hv : v < 2 ^ w) :
    ∃ m' k, k ≤ 11 ∧ Reach W p ⟨base, m, x, J, O⟩ ⟨base + 11, m', x, J, O⟩ k ∧
      m' dst = v ∧ ∀ c, c ≠ dst → c ≠ 10 → c ≠ 11 → c ≠ 12 → m' c = m c := by
  have hc := hG.cells
  have ht := hG.top
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hlen : x.length < 2 ^ w := hx.1
  obtain ⟨ha10, ha11, ha12⟩ := ha'
  rcases henc with ⟨he, rfl⟩ | he
  · by_cases hA0 : A = 0
    · subst hA0
      rw [Nat.add_zero] at he
      have chain : Reach W p ⟨base, m, x, J, O⟩ _ _ := r_add (by omega) (by omega) (by omega) (hq 0 (by decide))
          (r_load (by omega) (by omega) ?_ (hq 1 (by decide))
          (r_jzero_pos (by omega) ?_ (hq 2 (by decide))
          (r_jzero_pos (by omega) ?_ (hq 5 (by decide))
          (r_inputLength (by omega) (hq 9 (by decide))
          (r_jump (hq 10 (by decide)) (.refl _))))))
      · refine decode_intro chain (by decide) ?_ ?_
        · upd_simp; simp [initMem]
        · intro c h0 h10 h11 h12; upd_simp
      all_goals try upd_simp
      all_goals try simp only [hmB, hA, Nat.add_zero, he]
      all_goals try upd_simp
      all_goals try omega
    · have chain : Reach W p ⟨base, m, x, J, O⟩ _ _ := r_add (by omega) (by omega) (by omega) (hq 0 (by decide))
          (r_load (by omega) (by omega) ?_ (hq 1 (by decide))
          (r_jzero_pos (by omega) ?_ (hq 2 (by decide))
          (r_jzero_neg (by omega) ?_ (hq 5 (by decide))
          (r_sub (by omega) (by omega) (by omega) (hq 6 (by decide))
          (r_inputLoad (by omega) (by omega) ?_ (hq 7 (by decide))
          (r_jump (hq 8 (by decide)) (.refl _)))))))
      · refine decode_intro chain (by decide) ?_ ?_
        · have hlt := initMem_lt hx A
          upd_simp
          try simp only [hA, hm1]
          try upd_simp
          simp only [initMem, if_neg hA0] at hlt ⊢
          rw [List.getD_eq_getElem?_getD] at hlt ⊢
          exact Nat.mod_eq_of_lt (by omega)
        · intro c h0 h10 h11 h12; upd_simp
      all_goals try upd_simp
      all_goals try simp only [hmB, hA, hm1, he]
      all_goals try upd_simp
      all_goals try omega
  · have chain : Reach W p ⟨base, m, x, J, O⟩ _ _ := r_add (by omega) (by omega) (by omega) (hq 0 (by decide))
        (r_load (by omega) (by omega) ?_ (hq 1 (by decide))
        (r_jzero_neg (by omega) ?_ (hq 2 (by decide))
        (r_sub (by omega) (by omega) (by omega) (hq 3 (by decide))
        (r_jump (hq 4 (by decide)) (.refl _)))))
    · refine decode_intro chain (by decide) ?_ ?_
      · upd_simp; simp only [hmB, hA, he, hm1]; upd_simp
      · intro c h0 h10 h11 h12; upd_simp
    all_goals try upd_simp
    all_goals try simp only [hmB, hA, he]
    all_goals try upd_simp
    all_goals try omega

end Lax321932Proofs.Back
