import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.IdealProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Amenable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Quotient

noncomputable section
namespace IndexGeometry.AN10.D02.Exact.Spec
open MeasureTheory Covariance.Spec FullNorm.Spec ExpandedFA.CStar.Quotient
universe u v w z t y
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

def Completion {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)
    {B : Type z} [NonUnitalCStarAlgebra B]
    (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B) : Prop :=
  IsFull α μ hμ j ∨ (Amenability.Spec.Amenable G ∧
    Function.Injective j ∧ DenseRange j ∧
    (∀ f g k : CompactlySupportedContinuousMap G A, ⇑k = Twist.Spec.convolution α μ f g → j k = j f * j g) ∧
    (∀ f k : CompactlySupportedContinuousMap G A, ⇑k = Twist.Spec.involution α μ f → j k = star (j f)) ∧
    ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : Star.Spec.Representation A H),
      Star.Spec.Nondegenerate A H π ∧ Function.Injective π ∧
      ∀ f T, RegularComparison.Spec.Regular α μ hμ π f T → ‖j f‖ = ‖T‖)

def exactness : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (I : Star.Spec.ClosedTwoSidedIdeal A), (∀ s (a : A), a ∈ I → α.val s a ∈ I) →
    letI := quotientCStarAlgebra I
    let q := Quotient.Spec.projection A I
    ∃ (S : NonUnitalStarSubalgebra ℂ A) (_ : IsClosed (S : Set A))
      (β : System S G) (γ : System (A ⧸ I.toSubmodule) G),
      (S : Set A) = I ∧ (∀ s (i : S), (β.val s i : A) = α.val s i) ∧
      (∀ s a, γ.val s (q a) = q (α.val s a)) ∧
      ∀ (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)
        {C : Type t} [NonUnitalCStarAlgebra C] {B : Type z} [NonUnitalCStarAlgebra B]
        {D : Type y} [NonUnitalCStarAlgebra D]
        (k : CompactlySupportedContinuousMap G S →ₗ[ℂ] C)
        (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B)
        (l : CompactlySupportedContinuousMap G (A ⧸ I.toSubmodule) →ₗ[ℂ] D),
        Completion.{u,v,w,t} β μ hμ k → Completion.{u,v,w,z} α μ hμ j →
        Completion.{u,v,w,y} γ μ hμ l →
        ∃ (ι : C →⋆ₙₐ[ℂ] B) (p : B →⋆ₙₐ[ℂ] D),
          Isometry ι ∧ Function.Surjective p ∧ (∀ b, p b = 0 ↔ b ∈ Set.range ι) ∧
          (∀ (f : CompactlySupportedContinuousMap G S) (g : CompactlySupportedContinuousMap G A), (∀ s, g s = (f s : A)) → ι (k f) = j g) ∧
          (∀ (g : CompactlySupportedContinuousMap G A) (h : CompactlySupportedContinuousMap G (A ⧸ I.toSubmodule)), (∀ s, h s = q (g s)) → p (j g) = l h)
end IndexGeometry.AN10.D02.Exact.Spec
