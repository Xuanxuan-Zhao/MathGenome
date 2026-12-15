import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlimFunction

/-! Perimeter bounds for the two slimness suprema in D02.04. -/

open Set unitInterval

namespace Geo05

universe u

noncomputable section

variable {X : Type u} [MetricSpace X]

abbrev triangleSlimness (T : GeodesicTriangle X) : ℝ :=
  HSlimFunctionSpec.triangleSlimness T

abbrev slimnessFunction (X : Type u) [MetricSpace X] (t : ℝ) : ℝ :=
  HSlimFunctionSpec.slimnessFunction X t

theorem perimeter_mem_upperBounds_triangleSlimness (T : GeodesicTriangle X) :
    T.perimeter ∈ upperBounds {r : ℝ | ∃ (i : Fin 3) (p : X), p ∈ triangleSide T i ∧
      r = Metric.infDist p (otherTriangleSides T i)} := by
  rintro _ ⟨i, _, ⟨s, rfl⟩, rfl⟩
  have hnext : i + 1 ≠ i := by fin_cases i <;> decide
  have hvertex : T.v (i + 1) ∈ otherTriangleSides T i :=
    mem_iUnion.mpr ⟨⟨i + 1, hnext⟩, ⟨0, (T.side (i + 1)).val.source⟩⟩
  have hparameter : dist s (1 : I) ≤ 1 := by
    change |(s : ℝ) - 1| ≤ 1
    rw [abs_of_nonpos (sub_nonpos.mpr s.property.2), neg_sub]
    exact sub_le_self _ s.property.1
  calc
    Metric.infDist ((T.side i).val s) (otherTriangleSides T i)
      ≤ dist ((T.side i).val s) (T.v (i + 1)) := Metric.infDist_le_dist_of_mem hvertex
    _ = dist s (1 : I) * dist (T.v i) (T.v (i + 1)) := by
      simpa only [Path.target] using (T.side i).property s 1
    _ ≤ dist (T.v i) (T.v (i + 1)) := mul_le_of_le_one_left dist_nonneg hparameter
    _ ≤ T.perimeter :=
      Finset.single_le_sum (f := fun j => dist (T.v j) (T.v (j + 1)))
        (fun _ _ => dist_nonneg) (Finset.mem_univ i)

theorem mem_upperBounds_slimnessFunction (X : Type u) [MetricSpace X] (t : ℝ) :
    t ∈ upperBounds {r : ℝ | ∃ T : GeodesicTriangle X,
      T.perimeter ≤ t ∧ r = triangleSlimness T} := by
  rintro _ ⟨T, hT, rfl⟩
  refine le_trans (b := T.perimeter) (csSup_le ?_ (perimeter_mem_upperBounds_triangleSlimness T)) hT
  exact ⟨_, 0, (T.side 0).val 0, ⟨0, rfl⟩, rfl⟩

end

end Geo05
