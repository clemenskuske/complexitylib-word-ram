import Lax808846.Ram
import Lax321932Proofs.Exec
import Mathlib.Data.Nat.Digits.Defs

/-!
The compiler from `lax-808846` word-RAM programs to programs of the backported ComplexityLib
word RAM.

At target width `W = 2w + 2` the compiled program keeps this layout, with `B = 2 ^ w`:

* addresses `0, …, |x|`: the input, as initialized by the target machine;
* addresses `B + a` for `a < B`: the source memory cell `a`;
* address `2B`: the length of the source output tape, followed by its entries.

A prologue recovers `w` from the width, computes `B`, and reduces every numeric field of
every source instruction modulo `B` into its own register, by Horner's rule on the binary
digits of the field. Source instruction `i` then becomes a block of at most `K` target
instructions at label `P + K i`; a block that falls through jumps to the next label. Every
way the source machine can stop leads to the final instruction, which halts with the
address `2B` of the output array.
-/

namespace Lax321932Proofs.Compiler

open Lax321932.WordRAM

/-- Source instructions. -/
abbrev SInstr := Lax808846.Ram.Instr

/-- Source programs. -/
abbrev SProgram := Lax808846.Ram.Program

/-- The number of registers for a source program of `n` instructions: thirteen fixed
registers and three literal registers per source instruction. -/
def nregs (n : ℕ) : ℕ := 3 * n + 13

section Registers

variable {n : ℕ}

/-- Register holding `0`. -/
def rZ : Fin (nregs n) := ⟨0, by unfold nregs; omega⟩
/-- Register holding `1`. -/
def rOne : Fin (nregs n) := ⟨1, by unfold nregs; omega⟩
/-- Register holding `2` during the prologue. -/
def rTwo : Fin (nregs n) := ⟨2, by unfold nregs; omega⟩
/-- Register holding the source width `w`. -/
def rW : Fin (nregs n) := ⟨3, by unfold nregs; omega⟩
/-- Register holding `B = 2 ^ w`. -/
def rB : Fin (nregs n) := ⟨4, by unfold nregs; omega⟩
/-- Register holding `2B`, the address of the output array. -/
def rOut : Fin (nregs n) := ⟨5, by unfold nregs; omega⟩
/-- Register holding `B - 1`. -/
def rBm1 : Fin (nregs n) := ⟨6, by unfold nregs; omega⟩
/-- Register holding the input length. -/
def rLen : Fin (nregs n) := ⟨7, by unfold nregs; omega⟩
/-- Register holding the number of input entries consumed by `read`. -/
def rCur : Fin (nregs n) := ⟨8, by unfold nregs; omega⟩
/-- Scratch register. -/
def rT1 : Fin (nregs n) := ⟨9, by unfold nregs; omega⟩
/-- Scratch register. -/
def rT2 : Fin (nregs n) := ⟨10, by unfold nregs; omega⟩
/-- Scratch register. -/
def rT3 : Fin (nregs n) := ⟨11, by unfold nregs; omega⟩
/-- Scratch register. -/
def rT4 : Fin (nregs n) := ⟨12, by unfold nregs; omega⟩

/-- The register holding field `j` of source instruction `i`, reduced modulo `B`. -/
def slot (i j : ℕ) : Fin (nregs n) :=
  ⟨(13 + 3 * i + j) % nregs n, Nat.mod_lt _ (by unfold nregs; omega)⟩

end Registers

/-- The numeric fields of a source instruction: cell addresses and the literal of `set`.
Program labels are not fields. -/
def fields : SInstr → ℕ × ℕ × ℕ
  | .set a v => (a, v, 0)
  | .load a b => (a, b, 0)
  | .store a b => (a, b, 0)
  | .add a b c => (a, b, c)
  | .sub a b c => (a, b, c)
  | .mul a b c => (a, b, c)
  | .div a b c => (a, b, c)
  | .and a b c => (a, b, c)
  | .shiftl a b c => (a, b, c)
  | .not a b => (a, b, 0)
  | .jump _ => (0, 0, 0)
  | .jzero a _ => (a, 0, 0)
  | .jeof _ => (0, 0, 0)
  | .inputLength a => (a, 0, 0)
  | .inputLoad a b => (a, b, 0)
  | .halt => (0, 0, 0)
  | .read a => (a, 0, 0)
  | .write a => (a, 0, 0)

/-- Field `j` of a source instruction. -/
def field (ins : SInstr) : ℕ → ℕ
  | 0 => (fields ins).1
  | 1 => (fields ins).2.1
  | _ => (fields ins).2.2

section Code

variable {n : ℕ}

/-- Horner's rule on the binary digits `L` (least significant first), reducing modulo `B`
after every digit: starting from `0`, register `d` ends up holding `ofDigits 2 L % B`. -/
def horner (d : Fin (nregs n)) : List ℕ → List (Op (nregs n))
  | [] => []
  | b :: L => horner d L ++
      [Op.bin .add d d d, Op.bin .add d d (if b = 0 then rZ else rOne), Op.bin .mod d d rB]

/-- Recover `w` from the target width `2w + 2`, and set up the fixed registers. -/
def header : List (Op (nregs n)) :=
  [Op.width rW, Op.const rTwo 2, Op.bin .sub rW rW rTwo, Op.bin .div rW rW rTwo,
    Op.const rOne 1, Op.bin .shiftLeft rB rOne rW, Op.bin .add rOut rB rB,
    Op.bin .sub rBm1 rB rOne, Op.load rLen rZ]

end Code

variable (p : SProgram)

/-- Reduce the three fields of source instruction `i` into their registers. -/
def slotOps (i : ℕ) : List (Op (nregs p.length)) :=
  horner (slot i 0) (Nat.digits 2 (field (p.getD i .halt) 0)) ++
  horner (slot i 1) (Nat.digits 2 (field (p.getD i .halt) 1)) ++
  horner (slot i 2) (Nat.digits 2 (field (p.getD i .halt) 2))

/-- The straight-line prologue. -/
def prologue : List (Op (nregs p.length)) :=
  header ++ (List.range p.length).flatMap (slotOps p)

/-- The block length. -/
def K : ℕ := 12

/-- The length of the prologue. -/
def P : ℕ := (prologue p).length

/-- The target label of source label `l`; every label past the program goes to the final
`halt`. -/
def label (l : ℕ) : ℕ := P p + K * min l p.length

/-- The block of source instruction `ins` at position `i`. A block shorter than `K` is
padded with jumps to the next label. -/
def block (i : ℕ) : SInstr → List (Instr (nregs p.length))
  | .set _ _ => [.op (.bin .add rT1 rB (slot i 0)), .op (.store rT1 (slot i 1))]
  | .load _ _ =>
    [.op (.bin .add rT1 rB (slot i 1)), .op (.load rT2 rT1), .op (.bin .add rT2 rB rT2),
      .op (.load rT3 rT2), .op (.bin .add rT1 rB (slot i 0)), .op (.store rT1 rT3)]
  | .store _ _ =>
    [.op (.bin .add rT1 rB (slot i 0)), .op (.load rT2 rT1), .op (.bin .add rT2 rB rT2),
      .op (.bin .add rT1 rB (slot i 1)), .op (.load rT3 rT1), .op (.store rT2 rT3)]
  | .add _ _ _ => binBlock .add
  | .sub _ _ _ => binBlock .sub
  | .mul _ _ _ => binBlock .mul
  | .div _ _ _ => binBlock .div
  | .and _ _ _ => binBlock .and
  | .shiftl _ _ _ =>
    [.op (.bin .add rT1 rB (slot i 1)), .op (.load rT2 rT1), .op (.bin .add rT1 rB (slot i 2)),
      .op (.load rT3 rT1), .op (.bin .add rT1 rB (slot i 0)),
      .branch (.lt rT3 rW) (P p + K * i + 8), .op (.store rT1 rZ), .jump (label p (i + 1)),
      .op (.bin .shiftLeft rT2 rT2 rT3), .op (.bin .mod rT2 rT2 rB), .op (.store rT1 rT2)]
  | .not _ _ =>
    [.op (.bin .add rT1 rB (slot i 1)), .op (.load rT2 rT1), .op (.bin .sub rT2 rBm1 rT2),
      .op (.bin .add rT1 rB (slot i 0)), .op (.store rT1 rT2)]
  | .jump l => [.jump (label p l)]
  | .jzero _ l =>
    [.op (.bin .add rT1 rB (slot i 0)), .op (.load rT2 rT1), .branch (.eq rT2 rZ) (label p l)]
  | .jeof l => [.branch (.eq rCur rLen) (label p l)]
  | .inputLength _ => [.op (.bin .add rT1 rB (slot i 0)), .op (.store rT1 rLen)]
  | .inputLoad _ _ =>
    [.op (.bin .add rT1 rB (slot i 1)), .op (.load rT2 rT1), .op (.bin .add rT1 rB (slot i 0)),
      .branch (.lt rT2 rLen) (P p + K * i + 6), .op (.store rT1 rZ), .jump (label p (i + 1)),
      .op (.bin .add rT2 rT2 rOne), .op (.load rT3 rT2), .op (.store rT1 rT3)]
  | .halt => [.jump (label p p.length)]
  | .read _ =>
    [.branch (.eq rCur rLen) (label p p.length), .op (.bin .add rT1 rCur rOne),
      .op (.load rT2 rT1), .op (.bin .add rT1 rB (slot i 0)), .op (.store rT1 rT2),
      .op (.bin .add rCur rCur rOne)]
  | .write _ =>
    [.op (.bin .add rT1 rB (slot i 0)), .op (.load rT2 rT1), .op (.load rT3 rOut),
      .op (.bin .add rT4 rOut rOne), .op (.bin .add rT4 rT4 rT3), .op (.bin .add rT3 rT3 rOne),
      .op (.store rT4 rT2), .op (.store rOut rT3)]
where
  /-- A binary operation: load both operands, apply it, reduce modulo `B`, and store. -/
  binBlock (f : BinOp) : List (Instr (nregs p.length)) :=
    [.op (.bin .add rT1 rB (slot i 1)), .op (.load rT2 rT1), .op (.bin .add rT1 rB (slot i 2)),
      .op (.load rT3 rT1), .op (.bin f rT2 rT2 rT3), .op (.bin .mod rT2 rT2 rB),
      .op (.bin .add rT1 rB (slot i 0)), .op (.store rT1 rT2)]

/-- The target instruction at program counter `pc`. -/
def fetch (pc : ℕ) : Instr (nregs p.length) :=
  if pc < P p then .op ((prologue p).getD pc (.copy rZ rZ))
  else if pc < P p + K * p.length then
    (block p ((pc - P p) / K) (p.getD ((pc - P p) / K) .halt)).getD ((pc - P p) % K)
      (.jump (label p ((pc - P p) / K + 1)))
  else .halt rOut

/-- The compiled program. -/
def compile : Program (nregs p.length) :=
  (List.range (P p + K * p.length + 1)).map (fetch p)

end Lax321932Proofs.Compiler
