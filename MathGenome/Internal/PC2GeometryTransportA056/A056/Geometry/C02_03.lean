import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C02_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyGenerators
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRecession
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_05

open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry

theorem minkowskiWeylCone : C02_03Spec.minkowskiWeylCone.{u} :=
  @polyhedralCone_iff

theorem minkowskiWeyl : C02_03Spec.minkowskiWeyl.{u} := by
  intro E _ _ _ P
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨V, W, hv, hw, he, eq⟩ := polyhedron_generators hp
    exact ⟨V, W, hv, Set.nonempty_iff_ne_empty.mpr (mt he.mp hn.ne_empty), hw, eq⟩
  · rintro ⟨V, W, hv, ⟨x, hx⟩, hw, rfl⟩
    exact ⟨isPolyhedron_convexHull_add_conicHull hv hw,
      x, x, subset_convexHull ℝ V hx, 0, (PointedCone.hull ℝ W).zero_mem, add_zero x⟩

theorem emptyGenerators : C02_03Spec.emptyGenerators.{u} := by
  intro E _ _ _ W
  constructor
  · simpa using isPolyhedron_convexHull_add_conicHull
      (Set.finite_empty (α := E)) Set.finite_empty
  · simp

theorem recessionGenerators : C02_03Spec.recessionGenerators.{u} :=
  @recessionCone_convexHull_add_conicHull

theorem recessionAndLinealityRows : C02_03Spec.recessionAndLinealityRows.{u} := by
  intro E _ _ ι _ a b h
  exact ⟨recessionCone_rowPolyhedron a b h, lineality_rowPolyhedron a b h⟩

theorem homogeneousPolars : C02_03Spec.homogeneousPolars.{u} := by
  intro E _ _ _ ι _ a
  have h : rowPolyhedron a 0 = polarCone (Set.range a) := by
    ext x
    simp only [rowPolyhedron, polarCone, Set.mem_setOf_eq, Pi.zero_apply, Set.forall_mem_range]
    exact forall_congr' fun i => by rw [real_inner_comm]
  rw [h, polarCone_polarCone, (isClosed_conicHull _ (Set.finite_range a)).closure_eq]
  refine ⟨rfl, ?_⟩
  have hd : polarCone (Set.range a) = dualCone (-(Set.range a)) := by
    rw [← polarCone_neg, neg_neg]
  rw [hd, dualCone_dualCone, (isClosed_conicHull _ (Set.finite_range a).neg).closure_eq]

theorem dualCone_conicHull : C02_03Spec.dualCone_conicHull.{u} := by
  intro E _ _ W
  ext u
  constructor
  · intro h w hw
    exact h w (Submodule.subset_span hw)
  · intro h x hx
    obtain ⟨t, w, ht, hw, rfl⟩ := (conicHull_description W x).mp hx
    rw [inner_sum]
    exact Finset.sum_nonneg fun y hy => by
      rw [real_inner_smul_right]
      exact mul_nonneg (hw y hy) (h y (ht hy))

end A056.Geometry
