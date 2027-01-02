import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

noncomputable section
namespace IndexGeometry.AN10.Expectation.Spec
open IndexGeometry.AN10.Star.Spec
universe u v

/- The indicated subalgebra is supplied by its carrier S in the ambient
algebra. We compose the projection with inclusion, so range containment
and pointwise fixation express projection onto S. -/
def BimoduleProjectionType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  Set A → (A →ₗ[ℂ] A) → Prop
abbrev BimoduleProjection : BimoduleProjectionType.{u} :=
  fun A _ S E =>
    (∀ x, E x ∈ S) ∧ (∀ b ∈ S, E b = b) ∧
    ∀ b ∈ S, ∀ x : A, E (b * x) = b * E x ∧ E (x * b) = E x * b

def ConditionalExpectationType := BimoduleProjectionType.{u}
abbrev ConditionalExpectation : ConditionalExpectationType.{u} :=
  fun A _ S E =>
    BimoduleProjection A S E ∧
    (∀ x, Positive A x → Positive A (E x)) ∧
    ∀ x, ‖E x‖ ≤ ‖x‖

def FaithfulType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  (A →ₗ[ℂ] A) → Prop
abbrev Faithful : FaithfulType.{u} :=
  fun A _ E => ∀ x, Positive A x → E x = 0 → x = 0

def CompletelyPositiveType := ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (B : Type v) [NonUnitalCStarAlgebra B], (A →ₗ[ℂ] B) → Prop
abbrev CompletelyPositive : CompletelyPositiveType.{u,v} :=
  fun A _ B _ E =>
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    letI := CStarAlgebra.spectralOrder B
    letI := CStarAlgebra.spectralOrderedRing B
    ∀ (n : ℕ) (X : CStarMatrix (Fin n) (Fin n) A),
      Positive _ X → Positive _ (X.map E)

/-- Pull the concrete ultraweak topology back along the realization of M. -/
def ultraweakType := ∀ (M : Type u) [CStarAlgebra M]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  (M →⋆ₐ[ℂ] (H →L[ℂ] H)) → TopologicalSpace M
abbrev ultraweak : ultraweakType.{u,v} :=
  fun _ _ H _ _ _ ρ =>
    ⨅ (ξ : ℕ → H) (η : ℕ → H) (_ : Summable (fun j => ‖ξ j‖ ^ 2 + ‖η j‖ ^ 2)),
      TopologicalSpace.induced
        (fun x => ∑' j, inner ℂ (η j) (ρ x (ξ j))) inferInstance

/-- Theorem 9.7 uses the concrete inclusion ρ of M and a unital von Neumann
subalgebra N. State preservation is expressed using the given functional φ.
Complete positivity is a separate conclusion. -/
def StatePreservingExpectationType := ∀ (M : Type u) [CStarAlgebra M]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  (M →⋆ₐ[ℂ] (H →L[ℂ] H)) → StarSubalgebra ℂ M →
  (M → ℂ) → (M →ₗ[ℂ] M) → Prop
abbrev StatePreservingExpectation : StatePreservingExpectationType.{u,v} :=
  fun M _ H _ _ _ ρ N φ E =>
    Function.Injective ρ ∧ BimoduleProjection M (N : Set M) E ∧
    E 1 = 1 ∧ (∀ x, Positive M x → Positive M (E x)) ∧
    @Continuous M M (ultraweak M H ρ) (ultraweak M H ρ) E ∧
    ∀ x, φ (E x) = φ x

end IndexGeometry.AN10.Expectation.Spec
