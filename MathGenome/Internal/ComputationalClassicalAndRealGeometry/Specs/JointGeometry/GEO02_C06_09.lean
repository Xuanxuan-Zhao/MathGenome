import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_09_Describe
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_09_Verify
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Prenex

namespace JointGeometry.Specs.CADQE

open OrderedRing CAD CADProjection CADDescribe
open CAD.Truth (Prefix realPoint)
open CAD.Verify
open _root_.Specs.JointGeometry.GEO13_Cylinders (pointCell)

structure PrenexData (n : ℕ) where
  arity : ℕ
  binders : Prefix arity n
  matrix : Formula ℚ arity

def PrenexData.formula {n : ℕ} (data : PrenexData n) : Formula ℚ n :=
  data.binders.formula data.matrix

def splitPrefix : {n : ℕ} → Formula ℚ n → PrenexData n
  | _, .ex f => let d := splitPrefix f; ⟨d.arity, .step .ex d.binders, d.matrix⟩
  | _, .all f => let d := splitPrefix f; ⟨d.arity, .step .all d.binders, d.matrix⟩
  | n, f => ⟨n, .done, f⟩

def prenex {n : ℕ} (f : Formula ℚ n) : PrenexData n :=
  splitPrefix (_root_.Specs.GEO13_Prenex.convert f)

/-- Free coordinate levels, ordered from the root to the last free level. -/
inductive FreeLevels (k : ℕ) : ℕ → Type
  | done : FreeLevels k k
  | step {n : ℕ} : FreeLevels k (n + 1) → FreeLevels k n

def allFreeLevels : (n : ℕ) → FreeLevels k n → FreeLevels k 0
  | 0, levels => levels
  | n + 1, levels => allFreeLevels n (.step levels)

def FreeLevels.schedule : {n : ℕ} → FreeLevels k n → Schedule k → Schedule n
  | _, .done, s => s
  | _, .step rest, s => .step none (rest.schedule s)

def PrenexData.schedule {n : ℕ} (d : PrenexData n) : Schedule 0 :=
  (allFreeLevels n .done).schedule (Schedule.ofPrefix d.matrix d.binders)

def falseFormula (n : ℕ) : Formula ℚ n := .neg .verum

def disjoin {n : ℕ} (fs : List (Formula ℚ n)) : Formula ℚ n :=
  fs.foldr Formula.disj (falseFormula n)

def sortedCodes {n : ℕ} (codes : Finset (Code n)) : List (Code n) :=
  Code.sortByKey codes (fun p => p.map fun (a, q) => toLex (List.ofFn a, q)) (by
    apply List.map_injective_iff.mpr
    intro a b h
    have hp : (List.ofFn a.1, a.2) = (List.ofFn b.1, b.2) := congrArg ofLex h
    exact Prod.ext (List.ofFn_injective (congrArg Prod.fst hp))
      (congrArg (fun z : List ℕ × ℚ => z.2) hp))

/-- Compute the derivative-family sign labels using only the recorded coordinates. -/
def labelsAt (B : Backend) {n : ℕ} (codes : Finset (Code n)) (s : RawSample n) :
    SignedFamily n :=
  match readPoint B s with
  | none => []
  | some x => (sortedCodes codes).map fun p => (p, B.ops.sign (evalCode B x p))

def trueCells (B : Backend) {k : ℕ} (suffix : Schedule k) :
    {n : ℕ} → FreeLevels k n → SignPath n → RawTree n → List (Formula ℚ k)
  | _, .done, path, t =>
    if t.sample.truth == some true then [describe path] else []
  | _, .step rest, path, .branch _ _ children =>
    let codes := (Code.project (codeFamily (rest.schedule suffix))).1
    children.entries.flatMap fun (_, child) =>
      trueCells B suffix rest (.step path (labelsAt B codes child.sample)) child
  | _, .step _, _, .leaf _ => []

def eliminateFrom (B : Backend) {n : ℕ} (d : PrenexData n) (tree : RawTree 0) : Formula ℚ n :=
  disjoin (trueCells B (Schedule.ofPrefix d.matrix d.binders) (allFreeLevels n .done) .zero tree)

def decideFrom (tree : RawTree 0) : Bool := tree.sample.truth.getD false

/-- Use the supplied initial existential block to select the exact sample at its end. -/
def witnessFrom {k : ℕ} : {n : ℕ} → Prefix k n → RawTree n → Option (RawSample k)
  | _, .done, t => if t.sample.truth == some true then some t.sample else none
  | _, .step .ex rest, .branch _ _ children =>
    ((children.entries.find? fun p => p.2.sample.truth == some true).bind
      fun p => witnessFrom rest p.2)
  | _, _, _ => none

def VerifiedElimination : Prop :=
  ∀ (B : Backend), B.Exact → ∀ {n} (d : PrenexData n) (tree : RawTree 0),
    d.matrix.IsQF → verifier B d.schedule tree = true →
    (eliminateFrom B d tree).IsQF ∧
      ∀ x, (eliminateFrom B d tree).realize (algebraMap ℚ ℝ) x ↔
        d.formula.realize (algebraMap ℚ ℝ) x

def VerifiedDecision : Prop :=
  ∀ (B : Backend), B.Exact → ∀ (d : PrenexData 0) (tree : RawTree 0),
    d.matrix.IsQF → verifier B d.schedule tree = true →
    (decideFrom tree = true ↔ d.formula.realize (algebraMap ℚ ℝ) Fin.elim0)

def VerifiedWitness : Prop :=
  ∀ (B : Backend), B.Exact → ∀ {k} (block : Prefix k 0) (d : PrenexData k)
    (tree : RawTree 0), block.existsOnly → d.matrix.IsQF →
    verifier B (Schedule.ofPrefix d.matrix (block.append d.binders)) tree = true →
    ((witnessFrom block tree).isSome = true ↔ (block.formula d.formula).realize
      (algebraMap ℚ ℝ) Fin.elim0) ∧
    ∀ s, witnessFrom block tree = some s →
      ∃ (h : s.coordinates.length = k) (a : Fin k → RealAlgebraic),
        (s.denote h).Denotes a ∧ d.formula.realize (algebraMap ℚ ℝ) (realPoint a)

/-- A total finite-input procedure supplies the records; its output must pass
the independent checker for the schedule built from the input. -/
def ComputesTrees (B : Backend) (run : Schedule 0 → RawTree 0) : Prop :=
  ∀ s : Schedule 0, s.WellFormed true → verifier B s (run s) = true

def EffectiveQE : Prop :=
  ∃ (B : Backend) (run : Schedule 0 → RawTree 0), Nonempty B.Exact ∧ ComputesTrees B run ∧
    (∀ {n} (f : Formula ℚ n),
      let d := prenex f
      let out := eliminateFrom B d (run d.schedule)
      out.IsQF ∧ ∀ x, out.realize (algebraMap ℚ ℝ) x ↔ f.realize (algebraMap ℚ ℝ) x) ∧
    (∀ f : Formula ℚ 0,
      let d := prenex f
      decideFrom (run d.schedule) = true ↔ f.realize (algebraMap ℚ ℝ) Fin.elim0) ∧
    ∀ {k} (block : Prefix k 0) (f : Formula ℚ k), block.existsOnly →
      let d := prenex f
      let tree := run (Schedule.ofPrefix d.matrix (block.append d.binders))
      ((witnessFrom block tree).isSome = true ↔
        (block.formula f).realize (algebraMap ℚ ℝ) Fin.elim0) ∧
      ∀ s, witnessFrom block tree = some s →
        ∃ (h : s.coordinates.length = k) (a : Fin k → RealAlgebraic),
          (s.denote h).Denotes a ∧ f.realize (algebraMap ℚ ℝ) (realPoint a)

end JointGeometry.Specs.CADQE
