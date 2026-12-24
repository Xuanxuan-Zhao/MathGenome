import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.SphereArea

open Base WeakData
open _root_.D12Complex (sphereFinite sphereInfty infinityParametrization finiteCoordinate)

def sphericalArea_finite_null_type : Prop :=
  ∀ s : Set ℂ, sphericalArea (sphereFinite '' s) = 0 ↔ planeArea s = 0

def inversion_null_type : Prop :=
  ∀ s : Set ℂ, planeArea ((fun z : ℂ => z⁻¹) ⁻¹' s) = 0 ↔ planeArea s = 0

def sphericalArea_reciprocal_type : Prop :=
  ∀ s : Set ℂ, sphericalArea (infinityParametrization '' s) =
    ∫⁻ z in s, sphericalAreaDensity z ∂planeArea

def sphericalArea_reciprocal_null_type : Prop :=
  ∀ s : Set ℂ, sphericalArea (infinityParametrization '' s) = 0 ↔ planeArea s = 0

def sphericalArea_chart_points_type : Prop :=
  sphericalArea {sphereInfty} = 0 ∧ sphericalArea {sphereFinite 0} = 0

/-- Plane representatives determine the two chart classes. The overlap
condition leaves the value of the reciprocal coefficient at zero arbitrary. -/
def beltrami_chart_classes_type : Prop :=
  ∀ (β γ : ℂ → ℂ),
    (∀ᵐ u ∂planeArea, γ u =
      β u⁻¹ * (starRingEnd ℂ (reciprocalDerivative u) / reciprocalDerivative u)) ↔
    γ =ᵐ[planeArea] beltramiInChart .reciprocal β

def beltrami_chart_measurable_type : Prop :=
  ∀ (c : SphereChart) (β : SphereBeltramiCoefficient),
    AEMeasurable (beltramiInChart c β) planeArea ↔ IsMeasurableBeltrami β

def beltrami_chart_bound_type : Prop :=
  ∀ (c : SphereChart) (β : SphereBeltramiCoefficient) (k : ℝ),
    (∀ᵐ u ∂planeArea, ‖beltramiInChart c β u‖ ≤ k) ↔ BeltramiBound β k

def beltrami_chart_congr_type : Prop :=
  ∀ (c : SphereChart) (β γ : SphereBeltramiCoefficient),
    beltramiInChart c β =ᵐ[planeArea] beltramiInChart c γ ↔ β =ᵐ[planeArea] γ

def beltrami_chart_dist_type : Prop :=
  ∀ (β γ : SphereBeltramiCoefficient) (u : ℂ), u ≠ 0 →
    dist (beltramiInChart .reciprocal β u) (beltramiInChart .reciprocal γ u) =
      dist (β u⁻¹) (γ u⁻¹)

def beltrami_chart_locallyL2_type : Prop :=
  ∀ (c : SphereChart) (β : SphereBeltramiCoefficient) (k : ℝ),
    IsMeasurableBeltrami β → BeltramiBound β k →
    LocallyL2On Set.univ (beltramiInChart c β)

/-- Distances of two sphere coefficients are coordinate independent. The
finite representative is used to evaluate their distance away from infinity. -/
def beltrami_tendsto_localL2_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.IsCountablyGenerated]
    (β : ι → SphereBeltramiCoefficient) (γ : SphereBeltramiCoefficient) (k : ℝ),
    (∀ n, IsMeasurableBeltrami (β n)) → IsMeasurableBeltrami γ →
    (∀ n, BeltramiBound (β n) k) → BeltramiBound γ k →
    TendstoInMeasure sphericalArea (fun n p => β n (finiteCoordinate p)) l
      (fun p => γ (finiteCoordinate p)) →
    ∀ (c : SphereChart) (K : Set ℂ), IsCompact K →
      Tendsto (fun n => eLpNorm
        (fun u => beltramiInChart c (β n) u - beltramiInChart c γ u) 2
        (planeArea.restrict K)) l (𝓝 0)

/-- The phase for a composite of conformal coordinate maps is the product
of the phases for the two maps, with the outer phase evaluated at the image. -/
def beltrami_pullback_comp_type : Prop :=
  ∀ (f g β : ℂ → ℂ) (z a b : ℂ),
    HasDerivAt f a z → HasDerivAt g b (f z) → a ≠ 0 → b ≠ 0 →
    Field.pullback (g ∘ f) β z = Field.pullback f (Field.pullback g β) z

def conformal_pullback_null_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), _root_.D12Complex.HolomorphicOn U f →
    (∀ z ∈ U, deriv f z ≠ 0) →
    ∀ s : Set ℂ, planeArea s = 0 → planeArea (U ∩ f ⁻¹' s) = 0

end Specs.YeChenExp.SphereArea
