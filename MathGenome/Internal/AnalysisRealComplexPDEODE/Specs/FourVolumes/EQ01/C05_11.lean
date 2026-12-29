import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic

namespace Specs.FourVolumes.EQ01

universe u

/-- EQ01-C05-11. The common bound is required only for interior parameters. -/
def schaefer : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : X → X), Continuous T →
    (∀ B : Set X, Bornology.IsBounded B → IsCompact (closure (T '' B))) →
    Bornology.IsBounded {x : X | ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ x = t • T x} →
    ∃ x : X, T x = x

end Specs.FourVolumes.EQ01
