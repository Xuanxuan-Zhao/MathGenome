import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolytopeHull
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_02
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.Group.Pointwise.Set.Finite

open scoped Pointwise
universe u v
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem simplex_polyhedron (ι : Type u) [Fintype ι] :
    VariationalNotes.ConvexGeometry.IsPolyhedron (stdSimplex ℝ ι) := by
  classical
  let coord : ι → (ι → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    -(LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  let total : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ i, w i
      map_add' := by simp [Finset.sum_add_distrib]
      map_smul' := by simp [Finset.mul_sum] }
  let a := total.toAffineMap - AffineMap.const ℝ (ι → ℝ) 1
  refine ⟨Finset.univ.image coord ∪ {a, -a}, ?_⟩
  ext w
  simp only [stdSimplex, Set.mem_ofPred_eq, Finset.forall_mem_union,
    Finset.forall_mem_image, Finset.mem_univ, forall_true_left,
    Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  change _ ↔ (∀ i, -w i ≤ 0) ∧ (∑ i, w i) - 1 ≤ 0 ∧ -((∑ i, w i) - 1) ≤ 0
  simp only [neg_nonpos, sub_nonpos, sub_nonneg, le_antisymm_iff]

theorem isPolytope_convexHull {S : Set V} (hs : S.Finite) :
    IsPolytope (convexHull ℝ S) := by
  classical
  let _ := hs.fintype
  let f : (S → ℝ) →ₗ[ℝ] V :=
    { toFun := fun w => ∑ i : S, w i • (i : V)
      map_add' := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [mul_smul, Finset.smul_sum] }
  have he : f '' stdSimplex ℝ S = convexHull ℝ S := by
    rw [← convexHull_basis_eq_stdSimplex, f.image_convexHull, ← Set.range_comp]
    have h : (f ∘ fun i j : S => if i = j then (1 : ℝ) else 0) =
        fun i : S => (i : V) := by
      funext i
      change (∑ j : S, (if i = j then (1 : ℝ) else 0) • (j : V)) = _
      simp [ite_smul]
    rw [h]
    simp
  refine ⟨(isPolyhedron_iff_affine _).mpr ?_, (hs.isCompact_convexHull ℝ).isBounded⟩
  rw [← he]
  exact VariationalNotes.ConvexGeometry.polyhedron_affine_image f.toAffineMap _
    (simplex_polyhedron S)

theorem nonempty_isPolytope_iff {P : Set V} :
    P.Nonempty ∧ IsPolytope P ↔ ∃ S : Set V, S.Finite ∧ S.Nonempty ∧ P = convexHull ℝ S := by
  constructor
  · rintro ⟨hn, hp⟩
    have h := polytope_eq_convexHull_vertices hp hn
    exact ⟨_, finite_vertices hp.1, convexHull_nonempty_iff.mp (h ▸ hn), h⟩
  · rintro ⟨S, hs, hn, rfl⟩
    exact ⟨convexHull_nonempty_iff.mpr hn, isPolytope_convexHull hs⟩

theorem IsPolytope.affineImage {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (f : V →ᵃ[ℝ] W) {P : Set V} (hp : IsPolytope P) : IsPolytope (f '' P) := by
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed, hp.2⟩
  exact ⟨hp.1.affineImage f, (hc.image f.continuous_of_finiteDimensional).isBounded⟩

private theorem generators {P : Set V} (hp : IsPolytope P) :
    ∃ S : Set V, S.Finite ∧ P = convexHull ℝ S := by
  rcases P.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, Set.finite_empty, convexHull_empty.symm⟩
  exact ⟨_, finite_vertices hp.1, polytope_eq_convexHull_vertices hp hn⟩

theorem IsPolytope.add {P Q : Set V} (hp : IsPolytope P) (hq : IsPolytope Q) :
    IsPolytope (P + Q) := by
  obtain ⟨S, hs, rfl⟩ := generators hp
  obtain ⟨T, ht, rfl⟩ := generators hq
  rw [← convexHull_add]
  exact isPolytope_convexHull (hs.add ht)

theorem IsPolytope.sum {ι : Type v} (s : Finset ι) (P : ι → Set V)
    (hp : ∀ i ∈ s, IsPolytope (P i)) : IsPolytope (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← Set.singleton_zero]
    simpa only [convexHull_singleton] using isPolytope_convexHull (Set.finite_singleton (0 : V))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hp i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

end A056.Geometry
