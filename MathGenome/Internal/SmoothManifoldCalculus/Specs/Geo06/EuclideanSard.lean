import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped ContDiff

namespace Geo06.EuclideanSardSpecs

/-- The Euclidean part of C06.06. The critical image has zero ambient
Lebesgue outer measure for a smooth map on any open Euclidean domain. -/
def smoothSard : Prop :=
  ∀ (m n : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin n → ℝ)),
    IsOpen U → ContDiffOn ℝ ∞ f U →
      MeasureTheory.volume (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}) = 0

end Geo06.EuclideanSardSpecs
