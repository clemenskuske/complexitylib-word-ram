import Lax808846.Ram
import Lax321932.WordRAM

/-!
The compiler from ComplexityLib programs to `lax-808846` programs.

The target runs at word width `W = w + c`, where `w` is the source width and
`c = 15 + r` for a source program with `r` registers. Its memory holds:

* fixed working cells `0, …, 13` (constants, scratch, output loop state);
* source register `i` at cell `14 + i`;
* source memory cell `a < 2 ^ w` at cell `B + a`, where `B = 2 ^ (W - 1)`, encoded as `0`
  while the source cell still holds its initial value and as `v + 1` once `v` was stored.

An untouched cell is read from the input through `inputLength` and `inputLoad`, so the input
is never copied. The prologue computes `B` and the source width `w`; source instruction `i`
becomes the block of `K` instructions at `P + K * i`; a final routine writes the result
array to the output tape.
-/

namespace Lax321932Proofs.Back

open Lax321932.WordRAM

/-- Target instructions. -/
abbrev LInstr := Lax808846.Ram.Instr

/-- Target programs. -/
abbrev LProgram := Lax808846.Ram.Program

/-! ## Cells -/

/-- Always `0`: never written. -/
scoped notation "cZ" => (0 : ℕ)
/-- Always `1`. -/
scoped notation "cOne" => (1 : ℕ)
/-- Always `2`. -/
scoped notation "cTwo" => (2 : ℕ)
/-- `2 ^ W - 1`. -/
scoped notation "cM" => (3 : ℕ)
/-- The base `B` of the simulated memory. -/
scoped notation "cB" => (4 : ℕ)
/-- The source word width `w`. -/
scoped notation "cW" => (5 : ℕ)
/-- The loop variable of the prologue. -/
scoped notation "cV" => (6 : ℕ)
/-- The address of the next output entry. -/
scoped notation "cPtr" => (7 : ℕ)
/-- The number of output entries still to write. -/
scoped notation "cLen" => (8 : ℕ)
/-- The output entry being written. -/
scoped notation "cVal" => (9 : ℕ)
/-- Scratch. -/
scoped notation "cT1" => (10 : ℕ)
/-- Scratch. -/
scoped notation "cT2" => (11 : ℕ)
/-- Scratch. -/
scoped notation "cT3" => (12 : ℕ)
/-- The constant `c`. -/
scoped notation "cC" => (13 : ℕ)

/-- The cell of source register `i`. -/
def reg {r : ℕ} (i : Fin r) : ℕ := 14 + i.val

/-- The width offset `c` for `r` source registers. -/
def wc (r : ℕ) : ℕ := 15 + r

/-! ## Code -/

/-- The prologue: compute `2 ^ W - 1`, `B`, and by a loop of `W` rounds the width `W`, then
`w = W - c`. -/
def prologue (r : ℕ) : List LInstr :=
  [.not cM cZ, .set cOne 1, .set cTwo 2, .div cB cM cTwo, .add cB cB cOne, .add cV cM cZ,
    .jzero cV 10, .div cV cV cTwo, .add cW cW cOne, .jump 6,
    .set cC (wc r), .sub cW cW cC]

/-- The length of the prologue. -/
def P : ℕ := 12

/-- The block length. -/
def K : ℕ := 11

/-- Read the simulated memory cell whose address is in cell `a` into cell `d`; the code
starts at `base` and continues at `base + 11`. -/
def decode (a d base : ℕ) : List LInstr :=
  [.add cT1 cB a, .load cT2 cT1, .jzero cT2 (base + 5), .sub d cT2 cOne, .jump (base + 11),
    .jzero a (base + 9), .sub cT3 a cOne, .inputLoad d cT3, .jump (base + 11),
    .inputLength d, .jump (base + 11)]

/-- A binary operation from cells `i` and `j` into cell `d`. -/
def binCode (f : BinOp) (d i j : ℕ) : List LInstr :=
  match f with
  | .add => [.add d i j]
  | .sub => [.sub d i j]
  | .mul => [.mul d i j]
  | .div => [.div d i j]
  | .mod => [.div cT1 i j, .mul cT1 cT1 j, .sub d i cT1]
  | .and => [.and d i j]
  | .or => [.and cT1 i j, .sub cT1 j cT1, .add d i cT1]
  | .xor => [.and cT1 i j, .sub cT2 j cT1, .add cT2 i cT2, .sub d cT2 cT1]
  | .shiftLeft => [.shiftl d i j]
  | .shiftRight => [.set cT1 1, .shiftl cT1 cT1 j, .div d i cT1]

/-- The block of source instruction `ins` at position `i` of a program of length `len`. -/
def block {r : ℕ} (len i : ℕ) : Instr r → List LInstr
  | .op (.const d v) => [.set (reg d) v, .jump (P + K * (i + 1))]
  | .op (.copy d s) => [.add (reg d) (reg s) cZ, .jump (P + K * (i + 1))]
  | .op (.alu (.bin f) d args) =>
    binCode f (reg d) (reg (args (0 : Fin 2))) (reg (args (1 : Fin 2))) ++
      [.jump (P + K * (i + 1))]
  | .op (.alu .width d _) => [.add (reg d) cW cZ, .jump (P + K * (i + 1))]
  | .op (.load d a) => decode (reg a) (reg d) (P + K * i)
  | .op (.store a s) =>
    [.add cT1 cB (reg a), .add cT2 (reg s) cOne, .store cT1 cT2, .jump (P + K * (i + 1))]
  | .jump t => [.jump (P + K * t)]
  | .branch (.eq a b) t =>
    [.sub cT1 (reg a) (reg b), .sub cT2 (reg b) (reg a), .add cT1 cT1 cT2,
      .jzero cT1 (P + K * t), .jump (P + K * (i + 1))]
  | .branch (.lt a b) t =>
    [.sub cT1 (reg b) (reg a), .jzero cT1 (P + K * (i + 1)), .jump (P + K * t)]
  | .halt a => [.add cPtr (reg a) cZ, .jump (P + K * len)]
  | .rand _ _ => [.halt]

/-- The output routine at `E`: write the array whose header address is in `cPtr`. -/
def output (E : ℕ) : List LInstr :=
  decode cPtr cLen E ++ [.jzero cLen (E + 27), .add cPtr cPtr cOne] ++
    decode cPtr cVal (E + 13) ++ [.write cVal, .sub cLen cLen cOne, .jump (E + 11), .halt]

/-- The target instruction at program counter `pc`. -/
def fetch {r : ℕ} (q : Program r) (pc : ℕ) : LInstr :=
  if pc < P then (prologue r).getD pc .halt
  else if pc < P + K * q.length then
    (block q.length ((pc - P) / K) (q.getD ((pc - P) / K) (.jump 0))).getD ((pc - P) % K)
      (.jump (P + K * ((pc - P) / K + 1)))
  else (output (P + K * q.length)).getD (pc - (P + K * q.length)) .halt

/-- The compiled program. -/
def compile {r : ℕ} (q : Program r) : LProgram :=
  (List.range (P + K * q.length + 28)).map (fetch q)

/-! ## Layout -/

variable {r : ℕ} (q : Program r)

theorem getElem?_compile {pc : ℕ} (h : pc < P + K * q.length + 28) :
    (compile q)[pc]? = some (fetch q pc) := by
  simp [compile, h]

theorem compile_prologue {pc : ℕ} (h : pc < P) :
    (compile q)[pc]? = some ((prologue r).getD pc .halt) := by
  rw [getElem?_compile q (by omega)]; simp [fetch, h]

theorem compile_block {i o : ℕ} (hi : i < q.length) (ho : o < K) :
    (compile q)[P + K * i + o]? =
      some ((block q.length i q[i]).getD o (.jump (P + K * (i + 1)))) := by
  unfold K at *
  have h1 : ¬ (P + 11 * i + o < P) := by omega
  have h2 : P + 11 * i + o < P + 11 * q.length := by omega
  have h3 : (P + 11 * i + o - P) / 11 = i := by omega
  have h4 : (P + 11 * i + o - P) % 11 = o := by omega
  rw [getElem?_compile q (by unfold K; omega)]
  simp only [fetch, K, if_neg h1, if_pos h2, h3, h4, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem compile_output {o : ℕ} (ho : o < 28) :
    (compile q)[P + K * q.length + o]? = some ((output (P + K * q.length)).getD o .halt) := by
  have h1 : ¬ (P + K * q.length + o < P) := by omega
  have h2 : ¬ (P + K * q.length + o < P + K * q.length) := by omega
  rw [getElem?_compile q (by omega)]
  simp only [fetch, if_neg h1, if_neg h2, Nat.add_sub_cancel_left]

theorem compile_length : (compile q).length = P + K * q.length + 28 := by
  simp [compile]

end Lax321932Proofs.Back
