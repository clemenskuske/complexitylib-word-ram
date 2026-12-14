import Lax321932Proofs.Back.Output

/-!
The prologue: from the initial state it computes the constants and the source width `w` by
halving `2 ^ W - 1` until it vanishes, and establishes the relation for the initial source
data.
-/

namespace Lax321932Proofs.Back

open Lax321932.WordRAM

variable {r : ℕ} {q : Program r} {W : ℕ} {x J : List ℕ}

/-- The width loop: `j` more rounds until `cV` vanishes, counting them in `cW`. -/
theorem prologue_loop (hWW : W < 2 ^ W) (h16 : 16 ≤ 2 ^ W) :
    ∀ j (m : ℕ → ℕ), j ≤ W → m cV = 2 ^ j - 1 → m cW = W - j → m cTwo = 2 → m cOne = 1 →
      ∃ m' n, n ≤ 4 * j + 1 ∧
        Reach W (compile q) ⟨6, m, x, J, []⟩ ⟨10, m', x, J, []⟩ n ∧ m' cW = W ∧
          ∀ c, c ≠ cV → c ≠ cW → m' c = m c := by
  have hq := fun pc (h : pc < P) => compile_prologue q h
  intro j
  induction j with
  | zero =>
    intro m _ hV hW _ _
    exact ⟨m, 1, le_rfl, r_jzero_pos (by omega) (by simpa using hV) (hq 6 (by decide)) (.refl _),
      by omega, fun _ _ _ => rfl⟩
  | succ j ih =>
    intro m hj hV hW hT hO
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hpos := Nat.one_le_two_pow (n := j)
    have hjW : 2 ^ (j + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hj
    obtain ⟨m', n, hn, hrun, hW', hm'⟩ := ih
      (Function.update (Function.update m cV ((m cV / m cTwo) % 2 ^ W)) cW
        ((Function.update m cV ((m cV / m cTwo) % 2 ^ W) cW +
          Function.update m cV ((m cV / m cTwo) % 2 ^ W) cOne) % 2 ^ W))
      (by omega)
      (by
        rw [Function.update_of_ne (by omega), Function.update_self, hV, hT]
        rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (by
        rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hW, hO, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hT])
      (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hO])
    refine ⟨m', n + 4, by omega, ?_, hW', fun c h5 h6 => ?_⟩
    · exact r_jzero_neg (by omega) (by omega) (hq 6 (by decide))
        (r_div (by omega) (by omega) (by omega) (hq 7 (by decide))
        (r_add (by omega) (by omega) (by omega) (hq 8 (by decide))
        (r_jump (hq 9 (by decide)) hrun)))
    · rw [hm' c h5 h6, Function.update_of_ne h6, Function.update_of_ne h5]

/-- The layout at source width `w`. -/
theorem geo (r w : ℕ) : Geo r (w + wc r) (2 ^ (w + 14 + r)) w where
  cells := by
    have h1 := Nat.lt_two_pow_self (n := 14 + r)
    have h2 : 2 ^ (14 + r) ≤ 2 ^ (w + 14 + r) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  wide := Nat.pow_le_pow_right (by decide) (by omega)
  top := by
    have : 2 ^ (w + wc r) = 2 * 2 ^ (w + 14 + r) := by
      rw [show w + wc r = (w + 14 + r) + 1 by simp [wc]; omega, Nat.pow_succ]; omega
    have : 2 ^ w ≤ 2 ^ (w + 14 + r) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- The prologue establishes the relation for the initial source data. -/
theorem prologue_run (w : ℕ) (hx : InputFits w x) :
    ∃ m n, n ≤ 4 * (w + wc r) + 9 ∧
      Reach (w + wc r) (compile q) (Lax808846.Ram.initState x) ⟨P, m, x, x, []⟩ n ∧
      Rel (2 ^ (w + 14 + r)) w x (Data.init x : Data r) m x [] := by
  set W := w + wc r with hWdef
  set B := 2 ^ (w + 14 + r)
  have hG := geo r w
  have hc := hG.cells; have hwd := hG.wide
  have hW2 : 2 ^ W = 2 * B := by
    rw [hWdef, show w + wc r = (w + 14 + r) + 1 by simp [wc]; omega, Nat.pow_succ]; omega
  have hWW : W < 2 ^ W := Nat.lt_two_pow_self
  have hcW : wc r ≤ W := by omega
  have hq := fun pc (h : pc < P) => compile_prologue q h
  -- the straight-line part before the loop
  let m0 : ℕ → ℕ := fun _ => 0
  let m1 := Function.update m0 cM ((2 ^ W - 1 - m0 cZ) % 2 ^ W)
  let m2 := Function.update m1 cOne (1 % 2 ^ W)
  let m3 := Function.update m2 cTwo (2 % 2 ^ W)
  let m4 := Function.update m3 cB ((m3 cM / m3 cTwo) % 2 ^ W)
  let m5 := Function.update m4 cB ((m4 cB + m4 cOne) % 2 ^ W)
  let m6 := Function.update m5 cV ((m5 cM + m5 cZ) % 2 ^ W)
  have e0 : ∀ c, c ≠ cM → c ≠ cOne → c ≠ cTwo → c ≠ cB → c ≠ cV → m6 c = 0 := by
    intro c h3 h1 h2 h4 h6
    simp only [m6, m5, m4, m3, m2, m1, m0, Function.update_of_ne h3, Function.update_of_ne h1,
      Function.update_of_ne h2, Function.update_of_ne h4, Function.update_of_ne h6]
  have ez : m6 cZ = 0 := e0 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have e1 : m6 cOne = 1 := by
    simp only [m6, m5, m4, m3, m2, m1]
    upd
  have e2 : m6 cTwo = 2 := by
    simp only [m6, m5, m4, m3, m2, m1]
    upd
  have e4 : m6 cB = B := by
    simp only [m6, m5, m4, m3, m2, m1, m0]
    upd
    omega
  have e6 : m6 cV = 2 ^ W - 1 := by
    simp only [m6, m5, m4, m3, m2, m1, m0]
    upd
    omega
  have head : Reach W (compile q) (Lax808846.Ram.initState x) ⟨6, m6, x, x, []⟩ 6 :=
    r_not (by omega) (by omega) (hq 0 (by decide))
      (r_set (by omega) 1 (hq 1 (by decide))
      (r_set (by omega) 2 (hq 2 (by decide))
      (r_div (by omega) (by omega) (by omega) (hq 3 (by decide))
      (r_add (by omega) (by omega) (by omega) (hq 4 (by decide))
      (r_add (by omega) (by omega) (by omega) (hq 5 (by decide)) (.refl _))))))
  obtain ⟨m7, n, hn, hloop, hW7, h7⟩ := prologue_loop (q := q) (x := x) (J := x) hWW (by omega) W m6 le_rfl
    e6 (by rw [e0 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega) e2 e1
  have tail : Reach W (compile q) ⟨10, m7, x, x, []⟩ ⟨P, _, x, x, []⟩ 2 :=
    r_set (by omega) (wc r) (hq 10 (by decide))
      (r_sub (by omega) (by omega) (by omega) (hq 11 (by decide)) (.refl _))
  refine ⟨_, 6 + n + 2, by omega, (head.trans hloop).trans tail, ?_⟩
  have hfix : ∀ c, c ≠ cV → c ≠ cW → c ≠ cC →
      Function.update (Function.update m7 cC (wc r % 2 ^ W)) cW
        ((Function.update m7 cC (wc r % 2 ^ W) cW - Function.update m7 cC (wc r % 2 ^ W) cC) %
          2 ^ W) c = m6 c := fun c h6 h5 h13 => by
    rw [Function.update_of_ne h5, Function.update_of_ne h13, h7 c h6 h5]
  exact
    { input := rfl
      out := rfl
      z := by rw [hfix _ (by omega) (by omega) (by omega)]; exact ez
      one := by rw [hfix _ (by omega) (by omega) (by omega)]; exact e1
      two := by rw [hfix _ (by omega) (by omega) (by omega)]; exact e2
      b := by rw [hfix _ (by omega) (by omega) (by omega)]; exact e4
      wd := by
        rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self, hW7,
          Nat.mod_eq_of_lt (show wc r < 2 ^ W by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      regs := fun i => by
        rw [hfix _ (by simp only [reg]; omega) (by simp only [reg]; omega)
          (by simp only [reg]; omega)]
        exact e0 _ (by simp only [reg]; omega) (by simp only [reg]; omega)
          (by simp only [reg]; omega) (by simp only [reg]; omega) (by simp only [reg]; omega)
      mem := fun a ha => by
        left
        rw [hfix _ (by omega) (by omega) (by omega)]
        exact ⟨e0 _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
      regFit := fun _ => Nat.two_pow_pos w
      memFit := initMem_lt hx }

end Lax321932Proofs.Back
