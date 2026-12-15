import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim

/-! Slim triangles, hyperbolicity, and the two metric inequalities of D01.01. -/

open Set

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

abbrev triangleSide (T : GeodesicTriangle X) (i : Fin 3) : Set X :=
  HSlimSpec.triangleSide T i

abbrev otherTriangleSides (T : GeodesicTriangle X) (i : Fin 3) : Set X :=
  HSlimSpec.otherTriangleSides T i

abbrev SlimTriangle (T : GeodesicTriangle X) (δ : ℝ) : Prop :=
  HSlimSpec.SlimTriangle T δ

abbrev UniformlySlim (X : Type u) [MetricSpace X] (δ : ℝ) : Prop :=
  HSlimSpec.UniformlySlim X δ

abbrev Hyperbolic (X : Type u) [MetricSpace X] : Prop :=
  HSlimSpec.Hyperbolic X

abbrev ProductInequality (o : X) (κ : ℝ) : Prop :=
  HSlimSpec.ProductInequality o κ

abbrev FourPoint (X : Type u) [MetricSpace X] (C : ℝ) : Prop :=
  HSlimSpec.FourPoint X C

theorem isCompact_triangleSide (T : GeodesicTriangle X) (i : Fin 3) :
    IsCompact (triangleSide T i) :=
  isCompact_range (T.side i).val.continuous

theorem isCompact_otherTriangleSides (T : GeodesicTriangle X) (i : Fin 3) :
    IsCompact (otherTriangleSides T i) :=
  isCompact_iUnion (fun j : {j : Fin 3 // j ≠ i} => isCompact_triangleSide T j.val)

theorem otherTriangleSides_nonempty (T : GeodesicTriangle X) (i : Fin 3) :
    (otherTriangleSides T i).Nonempty := by
  have h : i + 1 ≠ i := by fin_cases i <;> decide
  exact ⟨(T.side (i + 1)).val 0, mem_iUnion.mpr ⟨⟨i + 1, h⟩, ⟨0, rfl⟩⟩⟩

theorem slimTriangle_iff_infDist (T : GeodesicTriangle X) (δ : ℝ) :
    SlimTriangle T δ ↔
      0 ≤ δ ∧ ∀ i, ∀ p ∈ triangleSide T i, Metric.infDist p (otherTriangleSides T i) ≤ δ := by
  constructor
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun i p hp => ?_⟩
    obtain ⟨q, hq, hpq⟩ := h i p hp
    exact (Metric.infDist_le_dist_of_mem hq).trans hpq
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun i p hp => ?_⟩
    obtain ⟨q, hq, hpq⟩ := (isCompact_otherTriangleSides T i).exists_infDist_eq_dist
      (otherTriangleSides_nonempty T i) p
    exact ⟨q, hq, hpq ▸ h i p hp⟩

end Geo05
