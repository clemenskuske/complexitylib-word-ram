/-
Backported from cslib-frontier (Apache 2.0), files `Computability/WordRAM/Basis.lean`,
`Defs.lean`, `MemorySlice.lean` and `ListOutput.lean` at commit
e01b8d07951c9cf4a0f2d28d41488ca00c77fe44.
Original authors: Erik Demaine, Samuel Schlesinger.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Function.Basic

/-!
---
title: The ComplexityLib word RAM
type: definition
---
A word RAM with word width `w` has finitely many registers and a memory indexed by the
natural numbers. Registers and memory cells hold natural numbers; a number *fits* if it is
below `2 ^ w`. A program is a finite list of instructions over `r` registers:

* data instructions: load a constant, copy a register, apply an operation, and read or write
  the memory cell whose address is held in a register;
* control instructions: jump, branch on equality or unsigned comparison of two registers,
  and halt with the contents of a register as result.

The operations are addition, truncated subtraction, multiplication, division and remainder
(with `x / 0 = 0` and `x % 0 = x`), bitwise and, or and exclusive or, left and right shifts,
and reading the word width `w`. A constant or an operation whose value does not fit a word
*faults*, and so does running off the end of the program. A fault is not a result.
Every instruction costs one unit of time, the final `halt` included.

A run on input `x` starts at instruction `0` with all registers `0`, the length of `x` at
memory address `0`, the entries of `x` at addresses `1, …, |x|`, and every other cell `0`.
A program returns a *list* by halting with an address `v`: the output is the length-prefixed
array `[mem (v + 1), …, mem (v + mem v)]` in the memory at the moment of halting, and the
last address of that array, `v + (length of the output)`, must fit a word.

# Formalization notes

This module is a Lean `v4.33.0` backport of the deterministic word RAM of
[cslib-frontier](https://github.com/cslib-community/cslib-frontier/tree/e01b8d07951c9cf4a0f2d28d41488ca00c77fe44/CslibFrontier/Computability/WordRAM)
(the library formerly called ComplexityLib), commit `e01b8d07`, over its standard basis
`Cslib.WordRAM.Basis.standard`. Upstream builds on Lean `v4.37.0-rc2` and cannot be
required here, so the definitions are transcribed. Every definition keeps its upstream name,
shape and meaning, with these differences, none of which changes a step, a fault, an
instruction count or a list output:

* Upstream parameterizes the machine by a basis of operations. Only the standard basis is
  transcribed, so `Op.alu` takes a `StandardOp` and evaluates it with `StandardOp.eval`.
* Upstream defines `Runs` as `Relation.RelatesInSteps (Next w p)` from cslib. That relation
  is transcribed as the inductive `Runs` with the same two constructors.
* `outputList` inlines upstream's `readMemSlice mem (v + 1) (mem v)`.
* The sampling instruction `Instr.rand` is kept; as upstream, the deterministic `step`
  faults on it.
* Randomized execution, the generic-RAM representation, structured code and the complexity
  classes are not transcribed.

Overflow faults instead of wrapping around: a successful run never relies on arithmetic
modulo `2 ^ w`. Copies, loads and stores do not check that the moved value fits, and the
program counter is unbounded, exactly as upstream.
-/

namespace Lax321932.WordRAM

/-- A natural number fits a `w`-bit word if it is below `2 ^ w`. -/
def Fits (w v : ℕ) : Prop := v < 2 ^ w

/-- Whether a number fits a word is decidable. -/
instance (w v : ℕ) : Decidable (Fits w v) := inferInstanceAs (Decidable (v < 2 ^ w))

/-! ## The standard basis -/

/-- The binary operations of the word RAM. -/
inductive BinOp where
  /-- Addition. -/
  | add
  /-- Truncated subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Division, rounding down, with `x / 0 = 0`. -/
  | div
  /-- Remainder, with `x % 0 = x`. -/
  | mod
  /-- Bitwise and. -/
  | and
  /-- Bitwise or. -/
  | or
  /-- Bitwise exclusive or. -/
  | xor
  /-- Shift left: `x <<< y = x * 2 ^ y`. -/
  | shiftLeft
  /-- Shift right: `x >>> y = x / 2 ^ y`. -/
  | shiftRight

/-- The value of a binary operation on natural numbers. Whether the value fits a word is
checked by the instruction that writes it. -/
def BinOp.eval : BinOp → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shiftLeft, x, y => x <<< y
  | .shiftRight, x, y => x >>> y

/-- The operations of the standard basis: the binary operations, and reading the word
width. -/
inductive StandardOp where
  /-- A binary operation. -/
  | bin (f : BinOp)
  /-- The word width, an operation without arguments. -/
  | width

/-- The number of arguments of a standard operation. -/
def StandardOp.arity : StandardOp → ℕ
  | .bin _ => 2
  | .width => 0

/-- The value of a standard operation at word width `w`; it is always defined. -/
def StandardOp.eval (w : ℕ) : (f : StandardOp) → (Fin f.arity → ℕ) → Option ℕ
  | .bin f, x => some (f.eval (x (0 : Fin 2)) (x (1 : Fin 2)))
  | .width, _ => some w

/-! ## Instructions -/

/-- The conditions on which a program branches. -/
inductive Cond (r : ℕ) where
  /-- Registers `i` and `j` hold equal numbers. -/
  | eq (i j : Fin r)
  /-- Register `i` holds a smaller number than register `j`. -/
  | lt (i j : Fin r)

/-- The data instructions. Registers are named in the instruction; memory is addressed
through the contents of a register. -/
inductive Op (r : ℕ) where
  /-- `const d v` sets register `d` to the constant `v`. -/
  | const (d : Fin r) (v : ℕ)
  /-- `copy d s` sets register `d` to the contents of register `s`. -/
  | copy (d s : Fin r)
  /-- `alu f d args` sets register `d` to the operation `f` applied to the registers
  `args`. -/
  | alu (f : StandardOp) (d : Fin r) (args : Fin f.arity → Fin r)
  /-- `load d a` sets register `d` to the memory cell whose address is in register `a`. -/
  | load (d a : Fin r)
  /-- `store a s` sets the memory cell whose address is in register `a` to register `s`. -/
  | store (a s : Fin r)

/-- `bin f d i j` sets register `d` to the binary operation `f` applied to registers `i`
and `j`. -/
def Op.bin {r : ℕ} (f : BinOp) (d i j : Fin r) : Op r := .alu (.bin f) d ![i, j]

/-- `width d` sets register `d` to the word width. -/
def Op.width {r : ℕ} (d : Fin r) : Op r := .alu .width d ![]

/-- Instructions: data instructions, jumps, conditional branches, halting, and random
sampling. Jump and branch targets are instruction indices. -/
inductive Instr (r : ℕ) where
  /-- Execute a data instruction and proceed to the next instruction. -/
  | op (o : Op r)
  /-- Proceed to instruction `t`. -/
  | jump (t : ℕ)
  /-- Proceed to instruction `t` if `c` holds, and to the next instruction otherwise. -/
  | branch (c : Cond r) (t : ℕ)
  /-- Halt with the contents of register `i` as result. -/
  | halt (i : Fin r)
  /-- Random sampling into register `dst`; a deterministic run faults on it. -/
  | rand (dst src : Fin r)

/-- A program over `r` registers is a list of instructions, indexed by the program
counter. -/
abbrev Program (r : ℕ) := List (Instr r)

/-! ## Data and states -/

/-- The data of a machine: register contents and memory. -/
structure Data (r : ℕ) where
  /-- The contents of the registers. -/
  regs : Fin r → ℕ
  /-- The contents of memory, by address. -/
  mem : ℕ → ℕ

/-- A machine state: the index of the next instruction, and the data. -/
structure State (r : ℕ) where
  /-- The program counter: the index of the next instruction. -/
  pc : ℕ
  /-- Register contents and memory. -/
  data : Data r

variable {r : ℕ}

/-- Set register `i` to `v`. -/
def Data.set (x : Data r) (i : Fin r) (v : ℕ) : Data r := ⟨Function.update x.regs i v, x.mem⟩

/-- Set the memory cell at address `a` to `v`. -/
def Data.write (x : Data r) (a v : ℕ) : Data r := ⟨x.regs, Function.update x.mem a v⟩

/-- Set register `i` to `v` if `v` fits a `w`-bit word, and fault otherwise. -/
def Data.put (w : ℕ) (x : Data r) (i : Fin r) (v : ℕ) : Option (Data r) :=
  if Fits w v then some (x.set i v) else none

/-! ## Semantics -/

/-- Whether a condition holds of the register contents. -/
def Cond.Holds : Cond r → Data r → Prop
  | .eq i j, x => x.regs i = x.regs j
  | .lt i j, x => x.regs i < x.regs j

/-- Whether a condition holds is decidable. -/
instance (c : Cond r) (x : Data r) : Decidable (c.Holds x) :=
  match c with
  | .eq i j => inferInstanceAs (Decidable (x.regs i = x.regs j))
  | .lt i j => inferInstanceAs (Decidable (x.regs i < x.regs j))

/-- The effect of a data instruction at word width `w`, or `none` if it faults. Only
constants and operations can produce a number that does not fit a word, and they fault when
they do. -/
def Op.eval (w : ℕ) : Op r → Data r → Option (Data r)
  | .const d v, x => x.put w d v
  | .copy d s, x => some (x.set d (x.regs s))
  | .alu f d args, x => do
      let value ← StandardOp.eval w f (x.regs ∘ args)
      x.put w d value
  | .load d a, x => some (x.set d (x.mem (x.regs a)))
  | .store a s, x => some (x.write (x.regs a) (x.regs s))

/-- The outcome of a step: the next state, halting with a result, or a fault. -/
inductive Outcome (r : ℕ) where
  /-- The run continues in the given state. -/
  | next (s : State r)
  /-- The run halts with the given result. -/
  | halt (v : ℕ)
  /-- The run faults. -/
  | fault

/-- One step of program `p` at word width `w`: execute the instruction at the program
counter. Running off the end of the program faults. -/
def step (w : ℕ) (p : Program r) (s : State r) : Outcome r :=
  match p[s.pc]? with
  | none => .fault
  | some (.op o) =>
    match o.eval w s.data with
    | some x => .next ⟨s.pc + 1, x⟩
    | none => .fault
  | some (.jump t) => .next ⟨t, s.data⟩
  | some (.branch c t) => .next ⟨if c.Holds s.data then t else s.pc + 1, s.data⟩
  | some (.halt i) => .halt (s.data.regs i)
  | some (.rand _ _) => .fault

/-- One step of `p` at word width `w` leads from `s` to `t`. -/
def Next (w : ℕ) (p : Program r) (s t : State r) : Prop := step w p s = .next t

/-- `Runs w p s t n`: running `p` at word width `w` leads from `s` to `t` in exactly `n`
steps, none of which halts or faults. -/
inductive Runs (w : ℕ) (p : Program r) : State r → State r → ℕ → Prop
  /-- Every state is reached from itself in zero steps. -/
  | refl (s : State r) : Runs w p s s 0
  /-- A run followed by one more step. -/
  | tail (s t u : State r) (n : ℕ) : Runs w p s t n → Next w p t u → Runs w p s u (n + 1)

/-- `Executes w p s v n`: running `p` at word width `w` from `s` halts with result `v` after
exactly `n` instructions, the final `halt` included. -/
def Executes (w : ℕ) (p : Program r) (s : State r) (v n : ℕ) : Prop :=
  ∃ t m, Runs w p s t m ∧ step w p t = .halt v ∧ n = m + 1

/-! ## Inputs and list outputs -/

/-- The initial data on an input: all registers `0`, the input length at address `0` and
the input entries at addresses `1, …, n`, all other memory `0`. -/
def Data.init (input : List ℕ) : Data r where
  regs _ := 0
  mem a := if a = 0 then input.length else input.getD (a - 1) 0

/-- The initial state on an input: the program counter at `0`, and `Data.init input`. -/
def State.init (input : List ℕ) : State r := ⟨0, .init input⟩

/-- An input fits word width `w` if its length and all its entries do. -/
def InputFits (w : ℕ) (input : List ℕ) : Prop :=
  Fits w input.length ∧ ∀ v ∈ input, Fits w v

/-- The length-prefixed array at address `v`: `[mem (v + 1), …, mem (v + mem v)]`. -/
def outputList (mem : ℕ → ℕ) (v : ℕ) : List ℕ :=
  (List.range (mem v)).map fun i => mem (v + 1 + i)

/-- `ExecutesList w p s l n`: running `p` at word width `w` from `s` halts after exactly `n`
instructions, the final `halt` included, with a result address at which the memory just
before halting holds `l` as a length-prefixed array. The last address of the array must fit
a word, including the header address when `l` is empty. -/
def ExecutesList (w : ℕ) (p : Program r) (s : State r) (l : List ℕ) (n : ℕ) : Prop :=
  ∃ t m v, Runs w p s t m ∧ step w p t = .halt v ∧ outputList t.data.mem v = l ∧
    Fits w (v + l.length) ∧ n = m + 1

end Lax321932.WordRAM
