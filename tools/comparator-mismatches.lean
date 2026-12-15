module

-- `import all`: in a module, the interpreter runs an imported function only if the import loads
-- its code, and `LeanExport` is not compiled into the toolchain's shared library.
import all LeanExport.Parse
import Lean

/-!
# Every mismatch between the Comparator challenge and the solution

`lake comparator` stops at the first constant that differs between the challenge's and the
solution's export (`Const does not match between challenge and target '…'`). This program walks
the same worklist as Comparator's `compareAt` (`Lake/Check/Compare.lean` in the toolchain): from
the constants of every compared statement, through the types, values, constructors and recursor
rules of every constant reached, following both sides. It reports *every* constant that differs,
with its first differing subterm, and every constant present on one side only.

Like Comparator it compares `ConstantInfo`s with `==`, which ignores binder names and binder
annotations. Those are not reliable in an export anyway: the same Mathlib lemma can come out of
the challenge's and the solution's export with different annotations. A definition copied into the
challenge with a binder made explicit or implicit is therefore accepted by Comparator; the library
failing to build against it is what catches that.

Run it through `tools/comparator-mismatches.sh`, which builds and exports both modules first:

  `lean --run tools/comparator-mismatches.lean CHALLENGE.ndjson SOLUTION.ndjson THEOREM…`

It runs interpreted, so expect a few minutes on the solution's export.
-/

open Lean

/-- The first pair of corresponding subterms of `a` and `b` that differ, if any. -/
partial def firstDiff (a b : Expr) : Option (Expr × Expr) :=
  if a == b then none else
  match a, b with
  | .app f₁ x₁, .app f₂ x₂ => (firstDiff f₁ f₂).orElse fun _ => firstDiff x₁ x₂
  | .lam _ t₁ b₁ _, .lam _ t₂ b₂ _ => (firstDiff t₁ t₂).orElse fun _ => firstDiff b₁ b₂
  | .forallE _ t₁ b₁ _, .forallE _ t₂ b₂ _ => (firstDiff t₁ t₂).orElse fun _ => firstDiff b₁ b₂
  | .letE _ t₁ v₁ b₁ _, .letE _ t₂ v₂ b₂ _ =>
    ((firstDiff t₁ t₂).orElse fun _ => firstDiff v₁ v₂).orElse fun _ => firstDiff b₁ b₂
  | .mdata _ e₁, .mdata _ e₂ => firstDiff e₁ e₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then firstDiff e₁ e₂ else some (a, b)
  | _, _ => some (a, b)

def clip (s : String) (n : Nat := 600) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ " …"

def kindName : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def hintsName : ConstantInfo → String
  | .defnInfo d => match d.hints with
    | .opaque => "opaque" | .abbrev => "abbrev" | .regular n => s!"regular {n}"
  | _ => "-"

def reportDiff (what : String) (a b : Expr) : IO Unit := do
  IO.println s!"  {what} differs"
  if let some (x, y) := firstDiff a b then
    IO.println s!"    challenge: {clip (toString x)}"
    IO.println s!"    solution : {clip (toString y)}"

def report (n : Name) (c s : ConstantInfo) : IO Unit := do
  IO.println s!"MISMATCH {n}  [{kindName c} / {kindName s}]"
  if c.levelParams != s.levelParams then
    IO.println s!"  universe parameters: {c.levelParams} / {s.levelParams}"
  if hintsName c != hintsName s then
    IO.println s!"  reducibility hints: {hintsName c} / {hintsName s}"
  if c.type != s.type then reportDiff "type" c.type s.type
  match c.value? (allowOpaque := true), s.value? (allowOpaque := true) with
  | some cv, some sv => if cv != sv then reportDiff "value" cv sv
  | _, _ => pure ()

/-- The constants `info` refers to, as Comparator's `runForUsedConsts` collects them. -/
def usedConsts (info : ConstantInfo) : Array Name := Id.run do
  let mut deps := info.type.getUsedConstants
  if let some v := info.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
  match info with
  | .inductInfo i => deps := deps ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo i => deps := deps.push i.induct
  | .recInfo i => for r in i.rules do deps := (deps.push r.ctor) ++ r.rhs.getUsedConstants
  | _ => pure ()
  return deps

public def main (args : List String) : IO UInt32 := do
  let challengePath :: solutionPath :: theorems := args
    | IO.eprintln "usage: lean --run tools/comparator-mismatches.lean \
        CHALLENGE.ndjson SOLUTION.ndjson THEOREM…"
      return 2
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengePath .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionPath .read)
  let mut problems := 0
  let mut worklist : Array Name := #[]
  for t in theorems.map String.toName do
    match challenge.constMap[t]?, solution.constMap[t]? with
    | some c, some s =>
      if c.toConstantVal != s.toConstantVal then
        problems := problems + 1
        IO.println s!"STATEMENT differs: {t}"
        reportDiff "statement" c.type s.type
      worklist := worklist ++ c.type.getUsedConstants ++ s.type.getUsedConstants
    | _, _ =>
      problems := problems + 1
      IO.println s!"STATEMENT missing on one side: {t}"
  let mut checked : NameHashSet := {}
  while !worklist.isEmpty do
    let n := worklist.back!
    worklist := worklist.pop
    if checked.contains n then continue
    checked := checked.insert n
    match challenge.constMap[n]?, solution.constMap[n]? with
    | none, none => pure ()
    | none, some _ =>
      problems := problems + 1
      IO.println s!"ONLY IN SOLUTION: {n}"
    | some _, none =>
      problems := problems + 1
      IO.println s!"ONLY IN CHALLENGE: {n}"
    | some c, some s =>
      if c != s then
        problems := problems + 1
        report n c s
      for d in usedConsts c ++ usedConsts s do
        unless checked.contains d do worklist := worklist.push d
  IO.println s!"checked {checked.size} constants: {problems} mismatches"
  return if problems == 0 then 0 else 1
