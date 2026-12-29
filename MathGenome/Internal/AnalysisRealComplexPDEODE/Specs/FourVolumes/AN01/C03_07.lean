import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open scoped NNReal

namespace Specs.FourVolumes.AN01

def modulusExtensionToClosure : Prop :=
  ∀ {X K : Type*} [MetricSpace X] [RCLike K] (E : Set X) (f : E → K) (ω : ℝ≥0 → ℝ≥0),
    Continuous ω → ω 0 = 0 →
    (∀ x y : E, ‖f x - f y‖ ≤ (ω (nndist x y) : ℝ)) →
    UniformContinuous f ∧
    ∃ F : closure E → K, UniformContinuous F ∧
      (∀ y : E, F (Set.inclusion subset_closure y) = f y) ∧
      (∀ x y : closure E, ‖F x - F y‖ ≤ (ω (nndist x y) : ℝ)) ∧
      ∀ G : closure E → K, Continuous G →
        (∀ y : E, G (Set.inclusion subset_closure y) = f y) → G = F

def holderExtensionToClosure : Prop :=
  ∀ {X K : Type*} [MetricSpace X] [RCLike K] (E : Set X) (f : E → K) (C α : ℝ),
    0 ≤ C → 0 < α → α ≤ 1 →
    (∀ x y : E, ‖f x - f y‖ ≤ C * dist x y ^ α) →
    UniformContinuous f ∧
    ∃ F : closure E → K, UniformContinuous F ∧
      (∀ y : E, F (Set.inclusion subset_closure y) = f y) ∧
      (∀ x y : closure E, ‖F x - F y‖ ≤ C * dist x y ^ α) ∧
      ∀ G : closure E → K, Continuous G →
        (∀ y : E, G (Set.inclusion subset_closure y) = f y) → G = F

def lipschitzExtensionToClosure : Prop :=
  ∀ {X K : Type*} [MetricSpace X] [RCLike K] (E : Set X) (f : E → K) (C : ℝ),
    0 ≤ C →
    (∀ x y : E, ‖f x - f y‖ ≤ C * dist x y) →
    UniformContinuous f ∧
    ∃ F : closure E → K, UniformContinuous F ∧
      (∀ y : E, F (Set.inclusion subset_closure y) = f y) ∧
      (∀ x y : closure E, ‖F x - F y‖ ≤ C * dist x y) ∧
      ∀ G : closure E → K, Continuous G →
        (∀ y : E, G (Set.inclusion subset_closure y) = f y) → G = F

end Specs.FourVolumes.AN01
