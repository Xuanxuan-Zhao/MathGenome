import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_Degrees
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_Reduction

namespace Specs.JointGeometry.UnboundedIdeal

open _root_.JointGeometry.BoundedIdeal
open _root_.JointGeometry.BoundedIdeal.Coded (Input polynomial solve decode)
open _root_.JointGeometry.BoundedIdeal.UnitCertificate
open MvPolynomial (X)

/-- A bounded certificate for a rational query proves ideal membership at every bound. -/
def WitnessSound : Prop :=
  ∀ {n s : ℕ} {B : ℕ} {f : Fin s → Poly ℚ n} {h : Poly ℚ n}
    {v : Fin s → Poly ℚ n}, IsWitness B f h v → h ∈ Ideal.span (Set.range f)

/-- Run the existing bounded search on the nonzero generators. Its failure excludes
exactly the witnesses of the tested degree for the original query. -/
def BoundedSearchCorrect : Prop :=
  ∀ {n s : ℕ} {E : _root_.JointGeometry.EffectiveField ℚ}
    {order : _root_.JointGeometry.StorageOrder n} (B : ℕ)
    (f : Fin s → Input E order) (h : Input E order),
    let g := generators f
    let p := fun i => polynomial (f i)
    match solve B g h with
    | some x =>
        IsWitness B p (polynomial h) (restore (active f) (decode B g x)) ∧
          polynomial h ∈ Ideal.span (Set.range p)
    | none => ¬ ∃ v, IsWitness B p (polynomial h) v

/-- The query x has a witness at degree two and none at degree one. -/
def DegreeOneFailure : Prop :=
  let x : Poly ℚ 1 := X 0
  let f : Fin 2 → Poly ℚ 1 := ![x ^ 2, x ^ 2 - x]
  (∃ v, IsWitness 2 f x v) ∧ ¬ ∃ v, IsWitness 1 f x v

/-- For the unit query the sharp bound is complete under the source hypotheses. -/
def UnitCompleteness : Prop :=
  ∀ {k : Type*} [Field k] (_ : _root_.JointGeometry.EffectiveField k) {n s d : ℕ}
    (f : Fin s → Poly k n), 2 ≤ n → 3 ≤ d → (∀ i, (f i).totalDegree ≤ d) →
    ((1 : Poly k n) ∈ Ideal.span (Set.range f) ↔ ∃ v, IsWitness (d ^ n) f 1 v)

def RepresentationDegreeLowerBound : Prop :=
  Amplifier.FinalIdealDegreeLowerBound

def SparseDecisionHardness : Prop :=
  BinaryModel.ExpSpaceHard BinaryModel.idealMembershipLanguage

def DenseDecisionHardness : Prop :=
  BinaryModel.ExpSpaceHard (ReplacementReduction.denseLanguage 5)

end Specs.JointGeometry.UnboundedIdeal
