import Mathlib.Analysis.Complex.Basic

namespace Specs.FourVolumes.AN01

def real_punctured_limit_iff_small_oscillation : Prop :=
  ∀ {X : Type*} [MetricSpace X] (E : Set X) (a : X) (f : E → ℝ),
    ∀ (_ha : ∀ r : ℝ, 0 < r → ∃ x : E, 0 < dist (x : X) a ∧ dist (x : X) a < r),
    (∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : E, 0 < dist (x : X) a → dist (x : X) a < δ → ‖f x - L‖ < ε) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : E, 0 < dist (x : X) a → dist (x : X) a < δ →
        0 < dist (y : X) a → dist (y : X) a < δ → ‖f x - f y‖ < ε

def complex_punctured_limit_iff_small_oscillation : Prop :=
  ∀ {X : Type*} [MetricSpace X] (E : Set X) (a : X) (f : E → ℂ),
    ∀ (_ha : ∀ r : ℝ, 0 < r → ∃ x : E, 0 < dist (x : X) a ∧ dist (x : X) a < r),
    (∃ L : ℂ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : E, 0 < dist (x : X) a → dist (x : X) a < δ → ‖f x - L‖ < ε) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : E, 0 < dist (x : X) a → dist (x : X) a < δ →
        0 < dist (y : X) a → dist (y : X) a < δ → ‖f x - f y‖ < ε

end Specs.FourVolumes.AN01
