import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DyadicAmplifiedTrace

namespace IndexGeometry.AN10.C06.Spec
open C05.Spec Star.Spec Projections.Spec TraceData.Spec DyadicAmplification Dyadic
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator
universe v

def amplified {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : StarSubalgebra ℂ (Operator H)) (t : R →L[ℂ] ℂ) : Prop :=
  ∃ (N : StarSubalgebra ℂ (Operator (Vectors H))) (T : Cone N → ℝ≥0∞),
    (∀ X, X ∈ N ↔ ∀ i j, entry X i j ∈ R) ∧
    isTypeIIInfFactor (Vectors H) N ∧
    (∀ x : Cone N, ∃ h : ∀ j, entry x.val.val j j ∈ R,
      T x = ∑' j, ENNReal.ofReal (t ⟨entry x.val.val j j, h j⟩).re) ∧
    IsTrace N T ∧ IsFaithful N T ∧ IsNormal.{0,v} N T ∧ IsSemifinite N T

def amplification : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (i : ∀ n, Mat n →⋆ₐ[ℂ] A)
    (τ : A →L[ℂ] ℂ), Completion A i τ →
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (π : A →⋆ₐ[ℂ] Operator H) (Ω : H)
    (R : StarSubalgebra ℂ (Operator H)) (t : R →L[ℂ] ℂ),
    DenseRange (fun a => π a Ω) ∧ ‖Ω‖ = 1 ∧ (∀ a, τ a = ⟪Ω, π a Ω⟫_ℂ) ∧
    (R : Set (Operator H)) = Set.centralizer (Set.centralizer (Set.range π)) ∧
    isTypeII₁Factor H R ∧ (∀ x : R, t x = ⟪Ω, x.val Ω⟫_ℂ) ∧ tracial t ∧
    amplified.{v} R t
end IndexGeometry.AN10.C06.Spec
