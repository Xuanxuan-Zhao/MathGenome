import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_09
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06_Compare
import Mathlib.Logic.Equiv.Fin.Basic

namespace JointGeometry.ConfigurationSampleSpec

open RealizationSpec RealizationEquationsSpec ProjectiveRealizationSpec OrderedRing
open _root_.JointGeometry.Specs (RealAlgebraic)
open Specs.CAD.Truth (Prefix matrixTruth realPoint)
open Specs.CAD.Verify
open Specs.CADQE
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare (rationalEmbedding rationalSubfield)

abbrev RationalConfiguration (p l : ℕ) :=
  Configuration (⊤ : Subfield ℚ) (Fin p) (Fin l)

/-- Numbered labels and exact rational coefficients. Empty signs impose no chart constraints. -/
structure Input (p l : ℕ) where
  geometry : RationalConfiguration p l
  chart : Fin 3 → Fin 3 → ℚ
  orientations : List (OrientationConstraint (Fin p))

private noncomputable def castFixed (v : NonzeroCoordinates (⊤ : Subfield ℚ)) :
    NonzeroCoordinates rationalSubfield :=
  ⟨fun j => rationalEmbedding.rangeRestrictField (v.val j : ℚ), fun h =>
    v.property (funext fun j => Subtype.ext (rationalEmbedding.injective (by
      change rationalEmbedding (v.val j : ℚ) = rationalEmbedding 0
      rw [map_zero]
      exact congrArg Subtype.val (congrFun h j))))⟩

noncomputable def Input.realGeometry {p l : ℕ} (G : Input p l) :
    Configuration rationalSubfield (Fin p) (Fin l) :=
  ⟨G.geometry.incidences, G.geometry.nonincidences, G.geometry.distinctPoints,
    G.geometry.distinctLines, G.geometry.fixedPoints.map (Prod.map id castFixed),
    G.geometry.fixedLines.map (Prod.map id castFixed)⟩

def Input.ChartMatches {p l : ℕ} (G : Input p l) (chart : OrientedChart ℝ) : Prop :=
  ∀ k j, algebraMap ℚ ℝ (G.chart k j) = chartMatrix chart k j

abbrev repArity (p l : ℕ) := (p + l) * 3

def coordinateIndex {p l : ℕ} : Variables (Fin p) (Fin l) ≃ Fin (repArity p l) :=
  (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def pointRow {p l : ℕ} {F : Type*} (x : Fin (repArity p l) → F) (i : Fin p) : Coordinates F :=
  fun k => x (coordinateIndex (Sum.inl i, k))

def lineRow {p l : ℕ} {F : Type*} (x : Fin (repArity p l) → F) (i : Fin l) : Coordinates F :=
  fun k => x (coordinateIndex (Sum.inr i, k))

def Realizes {p l : ℕ} (G : Input p l) (chart : OrientedChart ℝ)
    (x : Fin (repArity p l) → ℝ) : Prop :=
  ∃ (hp : ∀ i, pointRow (l := l) x i ≠ 0) (hl : ∀ j, lineRow (p := p) x j ≠ 0),
    IsOrientedRealization G.realGeometry chart G.orientations
      (assignmentOfCoordinates (fun i => ⟨pointRow (l := l) x i, hp i⟩)
        (fun j => ⟨lineRow (p := p) x j, hl j⟩)) ∧
    ∀ q ∈ G.orientations, chart (pointRow (l := l) x q.first) 2 = 1 ∧
      chart (pointRow (l := l) x q.second) 2 = 1 ∧ chart (pointRow (l := l) x q.third) 2 = 1

def termSub {n : ℕ} (a b : Term ℚ n) : Term ℚ n := .add a (.neg b)
def termSum {n : ℕ} (ts : List (Term ℚ n)) : Term ℚ n := ts.foldr Term.add (.const 0)

def coordinate {p l : ℕ} (a : Fin p ⊕ Fin l) (k : Fin 3) : Term ℚ (repArity p l) :=
  .var (coordinateIndex (a, k))

def pairing {p l : ℕ} (q : Fin p × Fin l) : Term ℚ (repArity p l) :=
  termSum (List.ofFn fun k => .mul (coordinate (Sum.inr q.2) k) (coordinate (Sum.inl q.1) k))

def minors {n : ℕ} (u v : Fin 3 → Term ℚ n) : List (Term ℚ n) :=
  (List.finRange 3).flatMap fun i =>
    (List.finRange 3).map fun j => termSub (.mul (u i) (v j)) (.mul (u j) (v i))

def fixedRow {n : ℕ} (v : NonzeroCoordinates (⊤ : Subfield ℚ)) : Fin 3 → Term ℚ n :=
  fun j => .const (v.val j : ℚ)

def nonzeroClauses {p l : ℕ} (G : Input p l) : List (List (Term ℚ (repArity p l))) :=
  (List.finRange (p + l)).map (fun i => List.ofFn (coordinate (finSumFinEquiv.symm i))) ++
    G.geometry.nonincidences.map (fun q => [pairing q]) ++
    G.geometry.distinctPoints.map (fun q => minors (coordinate (Sum.inl q.1)) (coordinate (Sum.inl q.2))) ++
    G.geometry.distinctLines.map (fun q => minors (coordinate (Sum.inr q.1)) (coordinate (Sum.inr q.2)))

def chartRow {p l : ℕ} (G : Input p l) (i : Fin p) (k : Fin 3) : Term ℚ (repArity p l) :=
  termSum (List.ofFn fun j => .mul (.const (G.chart k j)) (coordinate (Sum.inl i) j))

/-- Cofactor expansion along the first row. -/
def determinant {n : ℕ} (a b c : Fin 3 → Term ℚ n) : Term ℚ n :=
  .add (termSub (.mul (a 0) (termSub (.mul (b 1) (c 2)) (.mul (b 2) (c 1))))
    (.mul (a 1) (termSub (.mul (b 0) (c 2)) (.mul (b 2) (c 0)))))
    (.mul (a 2) (termSub (.mul (b 0) (c 1)) (.mul (b 1) (c 0))))

def equations {p l : ℕ} (G : Input p l) : List (Term ℚ (repArity p l)) :=
  G.geometry.incidences.map pairing ++
    G.geometry.fixedPoints.flatMap (fun q => minors (coordinate (Sum.inl q.1)) (fixedRow q.2)) ++
    G.geometry.fixedLines.flatMap (fun q => minors (coordinate (Sum.inr q.1)) (fixedRow q.2)) ++
    G.orientations.flatMap (fun q =>
      [termSub (chartRow G q.first 2) (.const 1), termSub (chartRow G q.second 2) (.const 1),
        termSub (chartRow G q.third 2) (.const 1)])

def querySign : SignType → Sign
  | .neg => .negative
  | .zero => .zero
  | .pos => .positive

abbrev arity {p l : ℕ} (G : Input p l) := repArity p l + (nonzeroClauses G).length

def matrix {p l : ℕ} (G : Input p l) : Formula ℚ (arity G) :=
  let lift := fun t : Term ℚ (repArity p l) => t.rename (Fin.castAdd (nonzeroClauses G).length)
  let clause := fun i : Fin (nonzeroClauses G).length =>
    let squares := ((nonzeroClauses G).get i).map fun t => .mul (lift t) (lift t)
    Formula.atom .zero (termSub (.mul (.var (Fin.natAdd (repArity p l) i)) (termSum squares)) (.const 1))
  let test := fun q : OrientationConstraint (Fin p) =>
    Formula.atom (querySign q.sign)
      (lift (determinant (chartRow G q.first) (chartRow G q.second) (chartRow G q.third)))
  (((equations G).map (fun t => Formula.atom .zero (lift t))) ++
    List.ofFn clause ++ G.orientations.map test).foldr Formula.conj .verum

def addExistentials {k : ℕ} : (n : ℕ) → Prefix k n → Prefix k 0
  | 0, block => block
  | n + 1, block => addExistentials n (.step .ex block)

def existentialPrefix (n : ℕ) : Prefix n 0 := addExistentials n .done

def sentence {p l : ℕ} (G : Input p l) : Formula ℚ 0 :=
  (existentialPrefix (arity G)).formula (matrix G)

def representatives {p l : ℕ} {G : Input p l} {F : Type*}
    (x : Fin (arity G) → F) : Fin (repArity p l) → F :=
  x ∘ Fin.castAdd (nonzeroClauses G).length

/-- Re-evaluate the constraints from the raw isolators without using sample-tree labels. -/
def checkSample {p l : ℕ} (B : Backend) (G : Input p l) (s : RawSample (arity G)) : Bool :=
  match readPoint B s with
  | none => false
  | some x => matrixTruth (fun t => B.ops.sign (evalCode B x (termCode t))) (matrix G)

/-- Follow true existential children, then verify the isolated coordinates independently. -/
def solve {p l : ℕ} (B : Backend) (run : Schedule 0 → RawTree 0) (G : Input p l) :
    Option (RawSample (arity G)) :=
  let block := existentialPrefix (arity G)
  let t := run (Schedule.ofPrefix (matrix G) block)
  (witnessFrom block t).filter (checkSample B G)

def ValidSample {p l : ℕ} (G : Input p l) (s : RawSample (arity G))
    (a : Fin (arity G) → RealAlgebraic) : Prop :=
  ∃ h : s.coordinates.length = arity G, (s.denote h).Denotes a

def MatrixQF : Prop := ∀ {p l} (G : Input p l), (matrix G).IsQF

def EncodingCorrect : Prop := ∀ {p l} (G : Input p l) (chart : OrientedChart ℝ),
  G.ChartMatches chart → ∀ x : Fin (repArity p l) → ℝ,
    (∃ y : Fin (arity G) → ℝ, representatives (G := G) y = x ∧
      (matrix G).realize (algebraMap ℚ ℝ) y) ↔ Realizes G chart x

def SentenceCorrect : Prop := ∀ {p l} (G : Input p l) (chart : OrientedChart ℝ),
  G.ChartMatches chart →
    ((sentence G).realize (algebraMap ℚ ℝ) Fin.elim0 ↔
      ∃ a, IsOrientedRealization G.realGeometry chart G.orientations a)

def CheckCorrect : Prop := ∀ (B : Backend), B.Exact → ∀ {p l} (G : Input p l) s,
  checkSample B G s = true ↔
    ∃ a, ValidSample G s a ∧ (matrix G).realize (algebraMap ℚ ℝ) (realPoint a)

def SampleRealizes : Prop := ∀ {p l} (G : Input p l) (chart : OrientedChart ℝ),
  G.ChartMatches chart → ∀ a : Fin (arity G) → RealAlgebraic,
    (matrix G).realize (algebraMap ℚ ℝ) (realPoint a) →
    Realizes G chart (representatives (G := G) (realPoint a))

def SamplingFor (B : Backend) (run : Schedule 0 → RawTree 0) : Prop :=
    ∀ {p l} (G : Input p l) (chart : OrientedChart ℝ), G.ChartMatches chart →
      ((solve B run G).isSome = true ↔
        ∃ a, IsOrientedRealization G.realGeometry chart G.orientations a) ∧
      ∀ s, solve B run G = some s → checkSample B G s = true ∧
        ∃ a, ValidSample G s a ∧ Realizes G chart (representatives (G := G) (realPoint a))

def EffectiveConfigurationSampling : Prop :=
  ∃ (B : Backend) (run : Schedule 0 → RawTree 0), Nonempty B.Exact ∧ ComputesTrees B run ∧
    SamplingFor B run

def MatrixType := ∀ {p l} (G : Input p l), Formula ℚ (arity G)
def SentenceType := ∀ {p l}, Input p l → Formula ℚ 0
def CheckType := ∀ {p l}, Backend → (G : Input p l) → RawSample (arity G) → Bool
def SolveType := ∀ {p l}, Backend → (Schedule 0 → RawTree 0) →
  (G : Input p l) → Option (RawSample (arity G))

end JointGeometry.ConfigurationSampleSpec
