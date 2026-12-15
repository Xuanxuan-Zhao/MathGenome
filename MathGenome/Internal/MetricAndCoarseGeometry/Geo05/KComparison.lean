import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KModels
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

/-! Numerical upper and lower curvature comparisons for metric spaces. -/

set_option autoImplicit false

open scoped ENNReal
open unitInterval

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

@[inherit_doc ComparisonSpec.modelSideDistance]
noncomputable abbrev modelSideDistance (k : ℝ) (v : Fin 3 → X) (i j : Fin 3)
    (s t : I) : ℝ :=
  ComparisonSpec.modelSideDistance k v i j s t

@[inherit_doc ComparisonSpec.upperComparison]
abbrev UpperComparison (k : ℝ) (T : GeodesicTriangle X) : Prop :=
  ComparisonSpec.upperComparison k T

@[inherit_doc ComparisonSpec.cat]
abbrev CAT (k : ℝ) (X : Type u) [MetricSpace X] : Prop :=
  ComparisonSpec.cat k X

@[inherit_doc ComparisonSpec.cbbOn]
abbrev CBBOn (k : ℝ) (U : Set X) : Prop :=
  ComparisonSpec.cbbOn k U

@[inherit_doc ComparisonSpec.cbb]
abbrev CBB (k : ℝ) (X : Type u) [MetricSpace X] : Prop :=
  ComparisonSpec.cbb k X

@[inherit_doc ComparisonSpec.locallyCBB]
abbrev LocallyCBB (k : ℝ) (X : Type u) [MetricSpace X] : Prop :=
  ComparisonSpec.locallyCBB k X

private theorem next_ne (i : Fin 3) : i + 1 ≠ i :=
  (by decide : ∀ r : Fin 3, r + 1 ≠ r) i

private theorem next_next_ne (i : Fin 3) : i + 1 + 1 ≠ i :=
  (by decide : ∀ r : Fin 3, r + 1 + 1 ≠ r) i

private theorem cyclic_pairs (i j : Fin 3) : i = j ∨ i + 1 = j ∨ j + 1 = i :=
  (by decide : ∀ r q : Fin 3, r = q ∨ r + 1 = q ∨ q + 1 = r) i j

/-- On consecutive sides the first fraction is reversed to measure both fractions
from the shared vertex. -/
theorem modelSideDistance_next (k : ℝ) (v : Fin 3 → X) (i : Fin 3) (s t : I) :
    modelSideDistance k v i (i + 1) s t =
      KModels.sidePointDistance k (dist (v (i + 1)) (v i))
        (dist (v (i + 1)) (v (i + 1 + 1))) (dist (v i) (v (i + 1 + 1)))
        (1 - (s : ℝ)) (t : ℝ) := by
  simp only [modelSideDistance, ComparisonSpec.modelSideDistance, ite_eq_right (next_ne i).symm,
    ite_true]

/-- Swapping the two labelled side points preserves their model distance. -/
theorem modelSideDistance_comm (k : ℝ) (v : Fin 3 → X) (i j : Fin 3) (s t : I) :
    modelSideDistance k v i j s t = modelSideDistance k v j i t s := by
  rcases cyclic_pairs i j with h | h | h
  · subst j
    simp only [modelSideDistance, ComparisonSpec.modelSideDistance, ite_true,
      Specs.Geo05.KModels.sameSideDistanceValue, abs_sub_comm (s : ℝ) (t : ℝ)]
  · subst j
    rw [modelSideDistance_next]
    simp only [modelSideDistance, ComparisonSpec.modelSideDistance, ite_eq_right (next_ne i),
      ite_eq_right (next_next_ne i)]
  · subst i
    rw [modelSideDistance_next]
    simp only [modelSideDistance, ComparisonSpec.modelSideDistance, ite_eq_right (next_ne j),
      ite_eq_right (next_next_ne j)]

/-- Distances along a single side agree with the model for every curvature. -/
theorem dist_sameSide (k : ℝ) (T : GeodesicTriangle X) (i : Fin 3) (s t : I) :
    dist ((T.side i).val s) ((T.side i).val t) = modelSideDistance k T.v i i s t := by
  rw [(T.side i).property s t]
  simp only [modelSideDistance, ComparisonSpec.modelSideDistance, ite_true]
  rfl

/-- It suffices to check comparison on consecutive sides in cyclic order. -/
theorem upperComparison_iff_cyclic (k : ℝ) (T : GeodesicTriangle X) :
    UpperComparison k T ↔ ∀ (i : Fin 3) (s t : I),
      dist ((T.side i).val s) ((T.side (i + 1)).val t) ≤
        modelSideDistance k T.v i (i + 1) s t := by
  constructor
  · intro h i s t
    exact h i (i + 1) s t
  · intro h i j s t
    rcases cyclic_pairs i j with hij | hij | hij
    · subst j
      exact (dist_sameSide k T i s t).le
    · subst j
      exact h i s t
    · subst i
      change dist ((T.side (j + 1)).val s) ((T.side j).val t) ≤
        modelSideDistance k T.v (j + 1) j s t
      rw [dist_comm, modelSideDistance_comm k T.v (j + 1) j s t]
      exact h j t s

/-- The CAT segment-existence clause can equally be stated using unit-speed segments. -/
theorem cat_iff_unitSegment (k : ℝ) :
    CAT k X ↔ (∀ x y : X, ENNReal.ofReal (dist x y) < KModels.D k →
        Nonempty (UnitSegment x y)) ∧
      ∀ T : GeodesicTriangle X,
        ENNReal.ofReal T.perimeter < 2 * KModels.D k → UpperComparison k T := by
  constructor
  · rintro ⟨hexists, hcomparison⟩
    exact ⟨fun x y hxy => (hexists x y hxy).map (UnitSegment.equivGeodesicSegment x y).symm,
      hcomparison⟩
  · rintro ⟨hexists, hcomparison⟩
    exact ⟨fun x y hxy => (hexists x y hxy).map (UnitSegment.equivGeodesicSegment x y),
      hcomparison⟩

end Geo05
