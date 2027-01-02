import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RegularPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MatrixNorm

noncomputable section
namespace IndexGeometry.AN10.RegularComparison.Spec
open MeasureTheory Covariance.Spec MatrixNorm.Spec Haar.Spec
open scoped InnerProductSpace ComplexConjugate
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (hμ : LeftHaar μ) (π : Star.Spec.Representation A H)
    (f : CompactlySupportedContinuousMap G A)

def Regular (T : Lp H 2 μ →L[ℂ] Lp H 2 μ) : Prop :=
  ∃ p : CovariantPair α (Lp H 2 μ),
    (∀ a ξ, ⇑(p.val.1 a ξ) =ᵐ[μ] fun s => π (α.val s⁻¹ a) (ξ s)) ∧
    (∀ t ξ, ⇑(p.val.2.val t ξ) =ᵐ[μ] fun s => ξ (t⁻¹ * s)) ∧
    ∀ ξ, T ξ = integrated μ hμ p f ξ

def Frame {n : ℕ} (h : Fin n → Cc G) : Prop :=
  ∃ g : Fin n → Lp ℂ 2 μ, Orthonormal ℂ g ∧ ∀ i, ⇑(g i) =ᵐ[μ] ⇑(h i)

def entries {n : ℕ} (h : Fin n → Cc G) : Mat n A :=
  CStarMatrix.ofMatrix (Matrix.of fun i j =>
    ∫ s, ∫ t, (conj (h i s) * h j (t⁻¹ * s)) • α.val s⁻¹ (f t) ∂μ ∂μ)

def Acts {n : ℕ} (X : Mat n A) (B : Power n H →L[ℂ] Power n H) : Prop :=
  ∀ x i, B x i = ∑ j, π (X i j) (x j)

def Comparison : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (hμ : LeftHaar μ) (π : Star.Spec.Representation A H)
    (hp : Star.Spec.Nondegenerate A H π) (f : CompactlySupportedContinuousMap G A),
    (∃ T, Regular α μ hμ π f T) ∧
    ∀ T, Regular α μ hμ π f T →
    (∀ (n : ℕ) (h : Fin n → Cc G), Frame μ h →
      ∃ J : Power n H →ₗᵢ[ℂ] Lp H 2 μ,
        (∀ x, ⇑(J x) =ᵐ[μ] fun s => ∑ i, h i s • x i) ∧
        Acts π (entries α μ f h)
          (J.toContinuousLinearMap.adjoint.comp (T.comp J.toContinuousLinearMap))) ∧
    IsLUB {r : ℝ | ∃ (n : ℕ) (h : Fin n → Cc G), Frame μ h ∧
      ∃ B, Acts π (entries α μ f h) B ∧ r = ‖B‖} ‖T‖ ∧
    ∀ {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (ρ : Star.Spec.Representation A K), Star.Spec.Nondegenerate A K ρ →
      Function.Injective ρ → ∀ S, Regular α μ hμ ρ f S → ‖T‖ ≤ ‖S‖

end IndexGeometry.AN10.RegularComparison.Spec
