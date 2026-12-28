import Lean
import StatementCheck

/-! Prints the restatements in `StatementCheck/` and the definitions that occur in them as Lean
understands them. There is one line for each theorem of the files `Theorems.lean`, `Lemmas.lean` and
`Examples.lean`, with its name and with the expression that Lean has computed from the text of the
statement, and one line for each definition and each structure in the files `Definitions.lean` and
`Examples.lean`, with its type and its value, or with the types of its constructors. The names of the
bound variables are omitted, and the universe levels are normalised. The script
`scripts/check_statements.py` compares these expressions with those at the time when the statements were
compared with the paper. In this way it notices also changes that do not affect the text, such as another
meaning of a symbol. -/

open Lean Elab Command

def levelCode : Level → String
  | .zero => "0"
  | .succ u => s!"S{levelCode u}"
  | .max u v => s!"(max {levelCode u} {levelCode v})"
  | .imax u v => s!"(imax {levelCode u} {levelCode v})"
  | .param n => s!"{n}"
  | .mvar _ => "?"

def binderCode : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

/-- A string that determines the expression up to the names of the bound variables. -/
partial def exprCode : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => "?f"
  | .mvar _ => "?m"
  | .sort u => s!"(Sort {levelCode u.normalize})"
  | .const n us => s!"{n}.\{{us.map fun u ↦ levelCode u.normalize}}"
  | .app f x => s!"({exprCode f} {exprCode x})"
  | .lam _ t b i => s!"(fun {binderCode i} {exprCode t} {exprCode b})"
  | .forallE _ t b i => s!"(forall {binderCode i} {exprCode t} {exprCode b})"
  | .letE _ t v b _ => s!"(let {exprCode t} {exprCode v} {exprCode b})"
  | .lit (.natVal n) => s!"{n}"
  | .lit (.strVal s) => s!"{repr s}"
  | .mdata _ e => exprCode e
  | .proj n i e => s!"(proj {n} {i} {exprCode e})"

/-- The constants of a module, sorted by their names. -/
def constantsOf (env : Environment) (m : Name) : CommandElabM (Array (Name × ConstantInfo)) := do
  let some i := env.header.moduleNames.idxOf? m | throwError "there is no module {m}"
  let mut constants := #[]
  for c in env.header.moduleData[i]!.constNames do
    if let some info := env.find? c then
      unless c.isInternal do constants := constants.push (c, info)
  return constants.qsort fun a b ↦ a.1.toString < b.1.toString

run_cmd do
  let env ← getEnv
  for m in [`StatementCheck.Theorems, `StatementCheck.Lemmas, `StatementCheck.Examples] do
    for (c, info) in ← constantsOf env m do
      if info matches .thmInfo _ then IO.println s!"statement {c} {exprCode info.type}"
  for m in [`StatementCheck.Definitions, `StatementCheck.Examples] do
    for (c, info) in ← constantsOf env m do
      match info with
      | .defnInfo d => IO.println s!"definition {c} {exprCode d.type} := {exprCode d.value}"
      | .inductInfo d =>
        let constructors ← d.ctors.mapM fun k ↦ do
          let some i := env.find? k | throwError "the constant {k} was not found"
          return s!"{k} {exprCode i.type}"
        IO.println s!"definition {c} {exprCode d.type} := {constructors}"
      | _ => pure ()
