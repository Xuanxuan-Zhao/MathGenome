import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Reduced
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Expectation

noncomputable section
namespace IndexGeometry.AN10.D02.Expectation.Spec
open MeasureTheory Covariance.Spec RegularComparison.Spec
open IndexGeometry.AN10.Expectation.Spec
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

/-- Use the dense twisted algebra and regular norm of the reduced completion. -/
def discrete : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [DiscreteTopology G] (α : System A G)
    (hμ : Haar.Spec.LeftHaar (Measure.count : Measure G))
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Star.Spec.Representation A H), Star.Spec.Nondegenerate A H π →
    Function.Injective π → ∀ {C : Type z} [NonUnitalCStarAlgebra C]
    (k : CompactlySupportedContinuousMap G A →ₗ[ℂ] C), DenseRange k →
    (∀ f g l : CompactlySupportedContinuousMap G A, ⇑l = Twist.Spec.convolution α Measure.count f g →
      k l = k f * k g) →
    (∀ f l : CompactlySupportedContinuousMap G A, ⇑l = Twist.Spec.involution α Measure.count f →
      k l = star (k f)) →
    (∀ f T, Regular α Measure.count hμ π f T → ‖k f‖ = ‖T‖) →
    ∃ (i : A →⋆ₙₐ[ℂ] C) (E : C →ₗ[ℂ] A) (P : C →ₗ[ℂ] C),
      Isometry i ∧ IsClosed (Set.range i) ∧
      (∀ a, ∃ f : CompactlySupportedContinuousMap G A,
        f 1 = a ∧ (∀ s, s ≠ 1 → f s = 0) ∧ i a = k f) ∧
      (∀ f, E (k f) = f 1) ∧ (∀ x, P x = i (E x)) ∧
      ConditionalExpectation C (Set.range i) P ∧ Faithful C P ∧
      CompletelyPositive C A E ∧ CompletelyPositive C C P ∧
      ∃ (R : Star.Spec.Representation C (Lp H 2 (Measure.count : Measure G)))
        (W : G → H →ₗᵢ[ℂ] Lp H 2 (Measure.count : Measure G)),
        Function.Injective R ∧ (∀ f, Regular α Measure.count hμ π f (R (k f))) ∧
        (∀ s x, W s x s = x ∧ ∀ t, t ≠ s → W s x t = 0) ∧
        ∀ s x y, (W s).toContinuousLinearMap.adjoint (R x (W s y)) =
          π (α.val s⁻¹ (E x)) y

end IndexGeometry.AN10.D02.Expectation.Spec
