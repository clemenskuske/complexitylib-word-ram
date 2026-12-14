import Lax321932Proofs.Back.Blocks
import Mathlib.Tactic.IntervalCases

/-!
The output routine: from the header address in `cPtr`, write the length-prefixed array of the
simulated memory to the output tape and halt.
-/

namespace Lax321932Proofs.Back

open Lax321932.WordRAM

variable {r W B w : ℕ} {x : List ℕ} {q : Program r}

/-- What the output routine needs of the memory: the constants it reads and the simulated
memory. -/
structure MemRel (B w : ℕ) (x : List ℕ) (d : Data r) (m : ℕ → ℕ) : Prop where
  b : m cB = B
  one : m cOne = 1
  mem : ∀ a < 2 ^ w, Enc x (m (B + a)) (d.mem a) a
  memFit : ∀ a, d.mem a < 2 ^ w

theorem Rel.memRel {d : Data r} {m : ℕ → ℕ} {I O : List ℕ} (h : Rel B w x d m I O) :
    MemRel B w x d m := ⟨h.b, h.one, h.mem, h.memFit⟩

theorem MemRel.agree (hG : Geo r W B w) {d : Data r} {m m' : ℕ → ℕ} (h : MemRel B w x d m)
    (e : ∀ c, c < 7 ∨ 13 ≤ c → m' c = m c) : MemRel B w x d m' := by
  have hc := hG.cells
  exact ⟨(e _ (by omega)).trans h.b, (e _ (by omega)).trans h.one,
    fun a ha => by rw [e _ (by omega)]; exact h.mem a ha, h.memFit⟩

theorem output_head {E k : ℕ} (hk : k < 11) (dflt : LInstr) :
    (output E).getD k dflt = (decode cPtr cLen E).getD k .halt := by
  interval_cases k <;> rfl

theorem output_body {E k : ℕ} (hk : k < 11) (dflt : LInstr) :
    (output E).getD (13 + k) dflt = (decode cPtr cVal (E + 13)).getD k .halt := by
  interval_cases k <;> rfl

/-- The prefix of `k` entries of the array at `v`. -/
def outPrefix (mem : ℕ → ℕ) (v k : ℕ) : List ℕ := (List.range k).map fun i => mem (v + 1 + i)

/-- The loop of the output routine, with `j` entries still to write. -/
theorem output_loop (hG : Geo r W B w) (hx : InputFits w x) {d : Data r} {v : ℕ}
    (hfit : v + d.mem v < 2 ^ w) {J : List ℕ} :
    ∀ j k (m : ℕ → ℕ), k + j = d.mem v → MemRel B w x d m → m cPtr = v + k →
      m cLen = j →
      ∃ mf n, n ≤ 16 * j + 1 ∧
        Reach W (compile q) ⟨P + K * q.length + 11, m, x, J, outPrefix d.mem v k⟩
          ⟨P + K * q.length + 27, mf, x, J, outPrefix d.mem v (d.mem v)⟩ n := by
  have hc := hG.cells; have ht := hG.top
  set E := P + K * q.length
  have hq : ∀ o < 28, (compile q)[E + o]? = some ((output E).getD o .halt) :=
    fun o ho => compile_output q ho
  intro j
  induction j with
  | zero =>
    intro k m hk hM hp hl
    refine ⟨m, 1, by omega, ?_⟩
    rw [show k = d.mem v by omega]
    exact r_jzero_pos (by omega) hl (hq 11 (by decide)) (.refl _)
  | succ j ih =>
    intro k m hk hM hp hl
    have hq' : ∀ o < 11, (compile q)[E + 13 + o]? =
        some ((decode cPtr cVal (E + 13)).getD o .halt) := fun o ho => by
      rw [show E + 13 + o = E + (13 + o) by omega, hq _ (by omega), output_body ho]
    have hm1 : Function.update m cPtr ((m cPtr + m cOne) % 2 ^ W) cOne = 1 := by
      rw [Function.update_of_ne (by omega)]; exact hM.one
    have hmB : Function.update m cPtr ((m cPtr + m cOne) % 2 ^ W) cB = B := by
      rw [Function.update_of_ne (by omega)]; exact hM.b
    have hA : Function.update m cPtr ((m cPtr + m cOne) % 2 ^ W) cPtr = v + k + 1 := by
      rw [Function.update_self, hp, hM.one, Nat.mod_eq_of_lt (by omega)]
    have henc := hM.mem (v + k + 1) (by omega)
    obtain ⟨m', n', hn', hrun, h1, h2⟩ := decode_run (J := J)
      (O := outPrefix d.mem v k) hG hx hq' (by omega) (by omega) (by omega) hmB hm1 hA
      (by omega) (by rwa [Function.update_of_ne (by omega)]) (hM.memFit _)
    have hval : d.mem (v + k + 1) < 2 ^ W := by have := hM.memFit (v + k + 1); omega
    have hM' : MemRel B w x d (Function.update m' cLen ((m' cLen - m' cOne) % 2 ^ W)) := by
      refine hM.agree hG fun c hc' => ?_
      rw [Function.update_of_ne (by omega), h2 c (by omega) (by omega) (by omega) (by omega),
        Function.update_of_ne (by omega)]
    have hm'1 : m' cOne = 1 := by rw [h2 _ (by omega) (by omega) (by omega) (by omega), hm1]
    have hm'L : m' cLen = j + 1 := by
      rw [h2 _ (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega), hl]
    have hm'P : m' cPtr = v + (k + 1) := by
      rw [h2 _ (by omega) (by omega) (by omega) (by omega), hA]; omega
    obtain ⟨mf, n, hn, hloop⟩ := ih (k + 1)
      (Function.update m' cLen ((m' cLen - m' cOne) % 2 ^ W)) (by omega) hM'
      (by rw [Function.update_of_ne (by omega)]; exact hm'P)
      (by rw [Function.update_self, hm'L, hm'1, Nat.add_sub_cancel]
          exact Nat.mod_eq_of_lt (by omega))
    have hout : outPrefix d.mem v k ++ [m' cVal % 2 ^ W] = outPrefix d.mem v (k + 1) := by
      rw [h1, Nat.mod_eq_of_lt hval]
      simp only [outPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rw [show v + 1 + k = v + k + 1 by omega]
    refine ⟨mf, 2 + n' + (n + 3), by omega, ?_⟩
    have tail : Reach W (compile q) ⟨E + 24, m', x, J, outPrefix d.mem v k⟩ _ (n + 3) :=
      r_write (by omega) (hq 24 (by decide))
        (r_sub (by omega) (by omega) (by omega) (hq 25 (by decide))
        (r_jump (hq 26 (by decide)) (hout ▸ hloop)))
    have head : Reach W (compile q) ⟨E + 11, m, x, J, outPrefix d.mem v k⟩
        ⟨E + 13, Function.update m cPtr ((m cPtr + m cOne) % 2 ^ W), x, J,
          outPrefix d.mem v k⟩ 2 :=
      r_jzero_neg (by omega) (by omega) (hq 11 (by decide))
        (r_add (by omega) (by omega) (by omega) (hq 12 (by decide)) (.refl _))
    exact (head.trans hrun).trans tail

/-- A source `halt` with result address `v`: the target writes the array at `v` and reaches
the final `halt`. -/
theorem halt_run (hG : Geo r W B w) (hx : InputFits w x) {i : ℕ} (hi : i < q.length)
    {a : Fin r} {d : Data r} {m : ℕ → ℕ} {J : List ℕ} (hqi : q[i] = .halt a)
    (hR : Rel B w x d m x []) (hfit : d.regs a + d.mem (d.regs a) < 2 ^ w) :
    ∃ mf n, n ≤ 16 * d.mem (d.regs a) + 14 ∧
      Reach W (compile q) ⟨P + K * i, m, x, J, []⟩
        ⟨P + K * q.length + 27, mf, x, J, outputList d.mem (d.regs a)⟩ n := by
  have hc := hG.cells; have ht := hG.top; have ha := a.isLt
  have hq := fun o (ho : o < K) => compile_block q hi ho
  simp only [hqi] at hq
  set E := P + K * q.length
  have hfa : (d.regs a) < 2 ^ w := hR.regFit a
  have head : Reach W (compile q) ⟨P + K * i, m, x, J, []⟩
      ⟨E, Function.update m cPtr ((m (reg a) + m cZ) % 2 ^ W), x, J, []⟩ 2 :=
    r_add (by omega) (by simp only [reg]; omega) (by omega) (hq 0 (by decide))
      (r_jump (hq 1 (by decide)) (.refl _))
  have hq' : ∀ o < 11, (compile q)[E + o]? = some ((decode cPtr cLen E).getD o .halt) :=
    fun o ho => by rw [compile_output q (by omega), output_head ho]
  have hA : Function.update m cPtr ((m (reg a) + m cZ) % 2 ^ W) cPtr = (d.regs a) := by
    rw [Function.update_self, hR.regs, hR.z, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hM1 : MemRel B w x d (Function.update m cPtr ((m (reg a) + m cZ) % 2 ^ W)) :=
    hR.memRel.agree hG fun c hc' => Function.update_of_ne (by omega) _ _
  obtain ⟨m', n', hn', hrun, h1, h2⟩ := decode_run (J := J) (O := []) hG hx hq'
    (by omega) (by omega) (by omega) hM1.b hM1.one hA hfa (hM1.mem (d.regs a) hfa) (hM1.memFit _)
  have hM2 : MemRel B w x d m' :=
    hM1.agree hG fun c hc' => h2 c (by omega) (by omega) (by omega) (by omega)
  obtain ⟨mf, n, hn, hloop⟩ := output_loop (q := q) (J := J) hG hx hfit (d.mem (d.regs a)) 0 m'
    (by omega) hM2 (by rw [h2 _ (by omega) (by omega) (by omega) (by omega), hA, Nat.add_zero]) h1
  exact ⟨mf, 2 + n' + n, by omega, (head.trans hrun).trans hloop⟩

end Lax321932Proofs.Back
