import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPaths

/-! Realization of a finite uniform mesh by a constant-speed geodesic. -/

open unitInterval

namespace Geo05.Specs.MMeshPaths

universe u

def meshTimeType := ∀ {n : ℕ}, 0 < n → Fin (n + 1) → I

/-- The parameter of a vertex of a uniform mesh with (n) intervals. -/
noncomputable def meshTimeValue {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) : I :=
  ⟨(i.val : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))⟩

/-- A tuple with the geodesic mesh distances is interpolated at all mesh times. -/
def exists_geodesicPath_interpolating : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
    ∀ {n : ℕ} (hn : 0 < n) (x : Fin (n + 1) → X),
      (∀ i j, dist (x i) (x j) =
        |(i.val : ℝ) - (j.val : ℝ)| * dist (x 0) (x (Fin.last n)) / n) →
      ∃ γ : MPaths.geodesicPathValue X, ∀ i, MPaths.evalValue (meshTimeValue hn i) γ = x i

end Geo05.Specs.MMeshPaths
