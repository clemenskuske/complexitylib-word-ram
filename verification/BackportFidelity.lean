import Lax321932.WordRAM
import CslibFrontier.Computability.WordRAM.ListOutput

/-!
# Fidelity of the backport

Checked in the upstream environment (cslib-frontier at `e01b8d07`, Lean `v4.37.0-rc2`) against
the unchanged source of `concepts/Lax321932/WordRAM.lean`. It is not part of the submission.

Programs, states and outcomes of the backport translate instruction for instruction into the
upstream machine over `Cslib.WordRAM.Basis.standard`. The translation of programs is a
bijection, and it preserves initial states, every deterministic step including faults, runs
with their exact lengths, halting runs, list outputs and the input-fit condition.
-/

namespace BackportFidelity

open Lax321932.WordRAM

def toBinOp : BinOp → Cslib.WordRAM.BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | .and => .and | .or => .or | .xor => .xor | .shiftLeft => .shiftLeft
  | .shiftRight => .shiftRight

def ofBinOp : Cslib.WordRAM.BinOp → BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | .and => .and | .or => .or | .xor => .xor | .shiftLeft => .shiftLeft
  | .shiftRight => .shiftRight

theorem toBinOp_eval (f : BinOp) (x y : ℕ) : (toBinOp f).eval x y = f.eval x y := by
  cases f <;> rfl

theorem toBinOp_ofBinOp (f : Cslib.WordRAM.BinOp) : toBinOp (ofBinOp f) = f := by
  cases f <;> rfl

def toCond {r : ℕ} : Cond r → Cslib.WordRAM.Cond r
  | .eq i j => .eq i j
  | .lt i j => .lt i j

def ofCond {r : ℕ} : Cslib.WordRAM.Cond r → Cond r
  | .eq i j => .eq i j
  | .lt i j => .lt i j

def toOp {r : ℕ} : Op r → Cslib.WordRAM.Op .standard r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu (.bin f) d args => .alu (.bin (toBinOp f)) d args
  | .alu .width d args => .alu .width d args
  | .load d a => .load d a
  | .store a s => .store a s

def ofOp {r : ℕ} : Cslib.WordRAM.Op .standard r → Op r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu (.bin f) d args => .alu (.bin (ofBinOp f)) d args
  | .alu .width d args => .alu .width d args
  | .load d a => .load d a
  | .store a s => .store a s

def toInstr {r : ℕ} : Instr r → Cslib.WordRAM.Instr .standard r
  | .op o => .op (toOp o)
  | .jump t => .jump t
  | .branch c t => .branch (toCond c) t
  | .halt i => .halt i
  | .rand d s => .rand d s

def ofInstr {r : ℕ} : Cslib.WordRAM.Instr .standard r → Instr r
  | .op o => .op (ofOp o)
  | .jump t => .jump t
  | .branch c t => .branch (ofCond c) t
  | .halt i => .halt i
  | .rand d s => .rand d s

/-- The instruction-for-instruction translation of programs. -/
def toProgram {r : ℕ} (p : Program r) : Cslib.WordRAM.Program .standard r := p.map toInstr

theorem toInstr_ofInstr {r : ℕ} (i : Cslib.WordRAM.Instr .standard r) :
    toInstr (ofInstr i) = i := by
  rcases i with o | t | c | i | ⟨d, s⟩
  · rcases o with ⟨d, v⟩ | ⟨d, s⟩ | ⟨f, d, args⟩ | ⟨d, a⟩ | ⟨a, s⟩
    · rfl
    · rfl
    · rcases f with f | _
      · cases f <;> rfl
      · rfl
    · rfl
    · rfl
  · rfl
  · rcases c <;> rfl
  · rfl
  · rfl

/-- **Every** upstream standard-basis program is the translation of a backported program. -/
theorem toProgram_surjective {r : ℕ} (q : Cslib.WordRAM.Program .standard r) :
    ∃ p : Program r, toProgram p = q :=
  ⟨q.map ofInstr, by simp [toProgram, Function.comp_def, toInstr_ofInstr]⟩

theorem ofInstr_toInstr {r : ℕ} (i : Instr r) : ofInstr (toInstr i) = i := by
  rcases i with o | t | c | i | ⟨d, s⟩
  · rcases o with ⟨d, v⟩ | ⟨d, s⟩ | ⟨f, d, args⟩ | ⟨d, a⟩ | ⟨a, s⟩
    · rfl
    · rfl
    · rcases f with f | _
      · cases f <;> rfl
      · rfl
    · rfl
    · rfl
  · rfl
  · rcases c <;> rfl
  · rfl
  · rfl

theorem toInstr_injective {r : ℕ} : Function.Injective (toInstr (r := r)) :=
  Function.LeftInverse.injective ofInstr_toInstr

/-- The translation of programs is a bijection. -/
theorem toProgram_bijective {r : ℕ} : Function.Bijective (toProgram (r := r)) :=
  ⟨List.map_injective_iff.2 toInstr_injective, toProgram_surjective⟩

def toData {r : ℕ} (x : Data r) : Cslib.WordRAM.Data r := ⟨x.regs, x.mem⟩

def toState {r : ℕ} (s : State r) : Cslib.WordRAM.State r := ⟨s.pc, toData s.data⟩

def ofState {r : ℕ} (s : Cslib.WordRAM.State r) : State r := ⟨s.pc, ⟨s.data.regs, s.data.mem⟩⟩

@[simp] theorem ofState_toState {r : ℕ} (s : State r) : ofState (toState s) = s := rfl

@[simp] theorem toState_ofState {r : ℕ} (s : Cslib.WordRAM.State r) : toState (ofState s) = s :=
  rfl

def toOutcome {r : ℕ} : Outcome r → Cslib.WordRAM.Outcome r
  | .next s => .next (toState s)
  | .halt v => .halt v
  | .fault => .fault

theorem toCond_holds {r : ℕ} (c : Cond r) (x : Data r) :
    (toCond c).Holds (toData x) ↔ c.Holds x := by
  cases c <;> rfl

theorem toData_put {r : ℕ} (w : ℕ) (x : Data r) (d : Fin r) (v : ℕ) :
    (toData x).put w d v = (x.put w d v).map toData := by
  change (if v < 2 ^ w then some _ else none) = (if v < 2 ^ w then some _ else none).map toData
  split <;> rfl

theorem toOp_eval {r : ℕ} (w : ℕ) (o : Op r) (x : Data r) :
    (toOp o).eval w (toData x) = (o.eval w x).map toData := by
  cases o with
  | const d v => exact toData_put w x d v
  | copy d s => rfl
  | load d a => rfl
  | store a s => rfl
  | alu f d args =>
    cases f with
    | width => exact toData_put w x d w
    | bin f =>
      change (toData x).put w d ((toBinOp f).eval (x.regs (args (0 : Fin 2)))
          (x.regs (args (1 : Fin 2)))) =
        (x.put w d (f.eval (x.regs (args (0 : Fin 2))) (x.regs (args (1 : Fin 2))))).map toData
      rw [toBinOp_eval]
      exact toData_put w x d _

/-- **Steps agree**, including faults, on every state. -/
theorem step_eq {r : ℕ} (w : ℕ) (p : Program r) (s : State r) :
    Cslib.WordRAM.step w (toProgram p) (toState s) = toOutcome (step w p s) := by
  have fetch : (toProgram p)[(toState s).pc]? = p[s.pc]?.map toInstr := by
    simp [toProgram, toState]
  simp only [Cslib.WordRAM.step, step, fetch]
  cases h : p[s.pc]? with
  | none => rfl
  | some i =>
    cases i with
    | op o =>
      simp only [Option.map_some, toInstr, toState, toOp_eval]
      cases o.eval w s.data <;> rfl
    | jump t => rfl
    | branch c t => simp only [Option.map_some, toInstr, toOutcome, toState, toCond_holds]
    | halt i => rfl
    | rand d s => rfl

theorem next_iff {r : ℕ} (w : ℕ) (p : Program r) (s t : State r) :
    Cslib.WordRAM.Next w (toProgram p) (toState s) (toState t) ↔ Next w p s t := by
  rw [Cslib.WordRAM.Next, Next, step_eq]
  cases step w p s <;> simp only [toOutcome, Cslib.WordRAM.Outcome.next.injEq,
    Outcome.next.injEq, reduceCtorEq]
  exact ⟨fun h => by simpa using congrArg ofState h, congrArg toState⟩

/-- **Runs agree**, with the same number of steps. -/
theorem runs_iff {r : ℕ} (w : ℕ) (p : Program r) (s t : State r) (n : ℕ) :
    Cslib.WordRAM.Runs w (toProgram p) (toState s) (toState t) n ↔ Runs w p s t n := by
  constructor
  · intro h
    have key : ∀ t' n, Cslib.WordRAM.Runs w (toProgram p) (toState s) t' n →
        Runs w p s (ofState t') n := by
      intro t' n h
      induction h with
      | refl => exact .refl _
      | tail u v m _ hn ih =>
        refine .tail _ _ _ _ ih ((next_iff w p _ _).1 ?_)
        simpa using hn
    simpa using key _ _ h
  · intro h
    induction h with
    | refl => exact .refl _
    | tail u v m _ hn ih => exact .tail _ _ _ _ ih ((next_iff w p _ _).2 hn)

theorem halt_iff {r : ℕ} (w : ℕ) (p : Program r) (s : State r) (v : ℕ) :
    Cslib.WordRAM.step w (toProgram p) (toState s) = .halt v ↔ step w p s = .halt v := by
  rw [step_eq]
  cases step w p s <;> simp [toOutcome]

/-- **Halting runs agree**, with the same result and instruction count. -/
theorem executes_iff {r : ℕ} (w : ℕ) (p : Program r) (s : State r) (v n : ℕ) :
    Cslib.WordRAM.Executes w (toProgram p) (toState s) v n ↔ Executes w p s v n := by
  constructor
  · rintro ⟨t, m, hr, hh, rfl⟩
    rw [← toState_ofState t] at hr hh
    exact ⟨ofState t, m, (runs_iff w p s _ m).1 hr, (halt_iff w p _ v).1 hh, rfl⟩
  · rintro ⟨t, m, hr, hh, rfl⟩
    exact ⟨toState t, m, (runs_iff w p s t m).2 hr, (halt_iff w p t v).2 hh, rfl⟩

/-- The output conventions are the same. -/
theorem outputList_eq (mem : ℕ → ℕ) (v : ℕ) :
    Cslib.WordRAM.outputList mem v = outputList mem v := rfl

/-- **List-valued halting runs agree**, with the same output and instruction count. -/
theorem executesList_iff {r : ℕ} (w : ℕ) (p : Program r) (s : State r) (l : List ℕ) (n : ℕ) :
    Cslib.WordRAM.ExecutesList w (toProgram p) (toState s) l n ↔ ExecutesList w p s l n := by
  constructor
  · rintro ⟨t, m, v, hr, hh, ho, hf, rfl⟩
    rw [← toState_ofState t] at hr hh
    exact ⟨ofState t, m, v, (runs_iff w p s _ m).1 hr, (halt_iff w p _ v).1 hh, ho, hf, rfl⟩
  · rintro ⟨t, m, v, hr, hh, ho, hf, rfl⟩
    exact ⟨toState t, m, v, (runs_iff w p s t m).2 hr, (halt_iff w p t v).2 hh, ho, hf, rfl⟩

/-- **Initial states agree.** -/
theorem toState_init {r : ℕ} (input : List ℕ) :
    toState (State.init input : State r) = Cslib.WordRAM.State.init input := rfl

/-- **The input-fit conditions agree.** -/
theorem inputFits_iff (w : ℕ) (input : List ℕ) :
    Cslib.WordRAM.InputFits w input ↔ InputFits w input := Iff.rfl

end BackportFidelity

#print axioms BackportFidelity.toProgram_bijective
#print axioms BackportFidelity.step_eq
#print axioms BackportFidelity.runs_iff
#print axioms BackportFidelity.executes_iff
#print axioms BackportFidelity.executesList_iff
#print axioms BackportFidelity.inputFits_iff
