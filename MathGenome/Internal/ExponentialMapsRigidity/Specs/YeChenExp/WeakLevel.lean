import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Specs.YeChenExp.WeakLevel

/-- Coordinate line parametrized in the direction of increasing horizontal
or vertical coordinate, at the fixed transverse coordinate `s`. -/
def coordinateLine (vertical : Bool) (s t : ℝ) : ℂ :=
  if vertical then ⟨s, t⟩ else ⟨t, s⟩

abbrev coordinateLine_type := Bool → ℝ → ℝ → ℂ

/-- Every compact interval in almost every coordinate section has the
one-dimensional Sobolev representative with the specified derivative. -/
def coordinate_acl_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {f dx dy : ℂ → 𝕜},
    ContinuousOn f U → WeakData.HasWeakGradientOn U f dx dy →
    ∀ vertical : Bool, ∀ᵐ s : ℝ ∂volume,
      ∀ a b : ℝ, MapsTo (coordinateLine vertical s) (uIcc a b) U →
        let g := (if vertical then dy else dx) ∘ coordinateLine vertical s
        let F := f ∘ coordinateLine vertical s
        IntervalIntegrable g volume a b ∧
          F b - F a = (∫ t in a..b, g t) ∧
          AbsolutelyContinuousOnInterval F a b ∧
          ∀ᵐ t : ℝ ∂volume.restrict (uIoo a b), HasDerivAt F (g t) t

def weak_gradient_zero_on_level_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {f dx dy : ℂ → 𝕜},
    ContinuousOn f U → WeakData.HasWeakGradientOn U f dx dy → ∀ c : 𝕜,
      ∀ᵐ z ∂Base.planeArea.restrict (U ∩ f ⁻¹' {c}), dx z = 0 ∧ dy z = 0

def weak_gradient_indicator_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {f dx dy : ℂ → 𝕜},
    IsOpen U → Continuous f → EqOn f 0 (frontier U) →
    WeakData.HasWeakGradientOn univ f dx dy →
    Continuous (U.indicator f) ∧
      WeakData.HasWeakGradientOn univ (U.indicator f) (U.indicator dx) (U.indicator dy)

end Specs.YeChenExp.WeakLevel
