import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Chart
import Mathlib.Geometry.Manifold.Riemannian.Basic

open scoped Manifold ContDiff ENNReal
open Manifold Bundle

namespace LocalUniformity.ChainMetricSpec

universe u v

noncomputable section

/-- The common chart budget, in real units. -/
def budget (d M C : ℕ) : ℝ := RationalOpsSpec.iteratedBudget d M C

/-- Uniform control of the endpoint of a chain, independent of its vertex count. -/
def endpointStatement : Prop :=
  ∀ s k : ℕ, ∃ p C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ (g : N.G) (vertices : List N.G) (r : ℝ), B.chainCost 1 vertices g ≤ r →
        ‖ChartSpec.logCoords B.basis g‖ ≤ budget d M C * r * (1 + r) ^ p

def singleStepStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ g : N.G, ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
        B.stepCost 1 g ≤ budget d M C * ‖ChartSpec.logCoords B.basis g‖

/-- The existing chain distance metrizes the given Lie-group topology. -/
def groupMetricStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k d : ℕ) (X : FilteredNilmanifold N k)
    (B : AdaptedIntegralBasis X d),
    (∀ x y a : N.G, B.chainDistance (x * a) (y * a) = B.chainDistance x y) ∧
    ∃ m : MetricSpace N.G, m.toUniformSpace.toTopologicalSpace = N.topology ∧
      ∀ x y, m.toDist.dist x y = B.chainDistance x y

/-- The quotient metric has the given quotient topology, and the projection
preserves the group distance between sufficiently nearby lifts. -/
def quotientMetricStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k d : ℕ) (X : FilteredNilmanifold N k)
    (B : AdaptedIntegralBasis X d),
    (∃ m : MetricSpace X.Quotient,
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.Quotient) ∧
      ∀ x y, m.toDist.dist x y = B.quotientDistance x y) ∧
    ∀ x : N.G, ∃ r : ℝ, 0 < r ∧
      ∀ y z : N.G, B.chainDistance x y < r → B.chainDistance x z < r →
        B.quotientDistance (QuotientGroup.mk y) (QuotientGroup.mk z) = B.chainDistance y z

/-- Smooth centered coordinates locally compare to the distance, with the same
comparison after restriction to a domain of the quotient projection. -/
def localComparisonStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k d : ℕ) (X : FilteredNilmanifold N k)
    (B : AdaptedIntegralBasis X d) (x : N.G),
    ∃ (U : Set N.G) (A : ℝ), IsOpen U ∧ x ∈ U ∧ 1 ≤ A ∧
      ContMDiffOn 𝓘(ℝ, N.Model) 𝓘(ℝ, Fin d → ℝ) ∞
        (fun y => B.orderedChart (y * x⁻¹)) U ∧
      ∀ y : N.G, y ∈ U →
        let n := ‖B.orderedChart (y * x⁻¹)‖
        n ≤ A * B.chainDistance x y ∧ B.chainDistance x y ≤ A * n ∧
        B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) = B.chainDistance x y

def riemannianComparisonStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k d : ℕ) (X : FilteredNilmanifold N k)
    (B : AdaptedIntegralBasis X d),
    ∃ c : ChartedSpace N.Model X.Quotient,
      letI := c
      ∃ _m : IsManifold 𝓘(ℝ, N.Model) ∞ X.Quotient,
        IsLocalDiffeomorph 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞
          (QuotientGroup.mk : N.G → X.Quotient) ∧
        ∃ h : ContMDiffRiemannianMetric 𝓘(ℝ, N.Model) ∞ N.Model
            (fun x : X.Quotient => TangentSpace 𝓘(ℝ, N.Model) x),
          letI : RiemannianBundle (fun x : X.Quotient => TangentSpace 𝓘(ℝ, N.Model) x) :=
            ⟨h.toRiemannianMetric⟩
          ∃ A : ℝ, 1 ≤ A ∧ ∀ x y : X.Quotient,
            let r := riemannianEDist 𝓘(ℝ, N.Model) x y
            r < ⊤ ∧ r.toReal ≤ A * B.quotientDistance x y ∧
              B.quotientDistance x y ≤ A * r.toReal

/-- Bound the map on the group and the map on right cosets induced by a Lie
map in logarithmic coordinates. The identity gives comparisons for changes
of basis by applying this estimate to each direction of the change. -/
def lieMapComparisonStatement : Prop :=
  ∀ s t k l : ℕ, ∃ C : ℕ,
    ∀ (N P : NilpotentLieGroup.{u,v}) (d e M : ℕ)
      (X : FilteredNilmanifold N k) (Y : FilteredNilmanifold P l)
      (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e),
      N.lowerCentral (s + 1) = ⊥ → P.lowerCentral (t + 1) = ⊥ → 1 ≤ M →
      ChartSpec.RationalBasis B.basis M → ChartSpec.RationalBasis E.basis M →
      ∀ (f : N.G →* P.G) (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)),
        ‖A‖ ≤ (M : ℝ) →
        (∀ g, ChartSpec.logCoords E.basis (f g) = A (ChartSpec.logCoords B.basis g)) →
        (X.lattice ≤ Y.lattice.comap f) →
        (∀ x y, E.chainDistance (f x) (f y) ≤ budget (d + e) M C * B.chainDistance x y) ∧
        ∀ x y : N.G, E.quotientDistance (QuotientGroup.mk (f x)) (QuotientGroup.mk (f y)) ≤
          budget (d + e) M C * B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)

/-- Left translation on the group and the quotient, with both Lipschitz
directions for translations by an element in a controlled log box. -/
def translationComparisonStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ a : N.G, ‖ChartSpec.logCoords B.basis a‖ ≤ (M : ℝ) →
      (∀ x y : N.G,
        B.chainDistance (a * x) (a * y) ≤ budget d M C * B.chainDistance x y ∧
        B.chainDistance x y ≤ budget d M C * B.chainDistance (a * x) (a * y)) ∧
      ∀ x y : X.Quotient,
        B.quotientDistance (a • x) (a • y) ≤ budget d M C * B.quotientDistance x y ∧
        B.quotientDistance x y ≤ budget d M C * B.quotientDistance (a • x) (a • y)

end

end LocalUniformity.ChainMetricSpec
