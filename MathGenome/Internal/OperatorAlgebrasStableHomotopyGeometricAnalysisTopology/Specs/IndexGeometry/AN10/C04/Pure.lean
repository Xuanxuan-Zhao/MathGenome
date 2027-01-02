import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.PositiveDefinite
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Pure

namespace IndexGeometry.AN10.C04.Pure.Spec
open MeasureTheory Haar.Spec GroupCstar PositiveKernel.Spec C03.States.Spec
open scoped InnerProductSpace
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

def invariant : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U : Representation G H) (M : Submodule ℂ H), IsClosed (M : Set H) →
    ((∀ t x, x ∈ M → U.val t x ∈ M) ↔
      ∀ (f : ScalarLp μ 1) x, x ∈ M → (∫ t, f t • U.val t x ∂μ) ∈ M)

def criterion : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ m j, Laws μ m j → ∀ (B : Type v) [NonUnitalCStarAlgebra B]
      (i : Inclusion μ m j B), (∀ f, ‖i.emb f‖ = full μ f) →
    ∀ (b : G → ℂ), PositiveType b → b 1 = 1 →
    ∀ (ω : B →L[ℂ] ℂ), IsState B ω →
      (∀ f, ω (i.emb f) = ∫ s, f s * b s ∂μ) →
    ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U : Representation G H) (ξ : H), Cyclic U.val ξ →
      (∀ s, b s = ⟪ξ, U.val s ξ⟫_ℂ) →
    (IsPureState B ω ↔ ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
      (∀ t x, x ∈ M → U.val t x ∈ M) → M = ⊥ ∨ M = ⊤)

end IndexGeometry.AN10.C04.Pure.Spec
