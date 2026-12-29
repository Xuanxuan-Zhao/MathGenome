import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyCone
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_02

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Truncation by a box keeps a neighborhood of zero relative to the cone. -/
private theorem truncate_polyhedron {K : Set V} (h : IsPolyhedron K) :
    ∃ P : Set V, IsPolytope P ∧ P ⊆ K ∧ ∀ x ∈ K, ‖x‖ ≤ 1 → x ∈ P := by
  obtain ⟨ι, hi, a, b, rfl⟩ := h
  let n := Module.finrank ℝ V
  let e := stdOrthonormalBasis ℝ V
  let B : Set V := {x | ∀ i, |⟪e i, x⟫| ≤ 1}
  refine ⟨rowPolyhedron a b ∩ B, ⟨?_, ?_⟩, Set.inter_subset_left, ?_⟩
  · refine ⟨ι ⊕ (Fin n ⊕ Fin n), inferInstance,
      Sum.elim a (Sum.elim e (fun i => -e i)), Sum.elim b (fun _ => 1), ?_⟩
    ext x
    simp only [Set.mem_inter_iff, rowPolyhedron, B, Set.mem_setOf_eq, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, inner_neg_left, abs_le, forall_and,
      neg_le, and_comm, n]
  · apply (show Bornology.IsBounded (Metric.closedBall (0 : V) (∑ _i : Fin n, (1 : ℝ))) from Metric.isBounded_closedBall).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖∑ i, ⟪e i, x⟫ • e i‖ := by rw [e.sum_repr']
      _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, e.norm_eq_one, mul_one]
        exact hx.2 i)
  · intro x hx hnorm
    refine ⟨hx, fun i => (abs_real_inner_le_norm _ _).trans ?_⟩
    rwa [e.norm_eq_one, one_mul]

theorem isPolyhedron_conicHull {S : Set V} (hs : S.Finite) :
    IsPolyhedron (PointedCone.hull ℝ S : Set V) := by
  classical
  let := hs.fintype
  let n := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let v : Fin n → V := fun i => (e i).val
  have hv : Set.range v = S := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (e i).property,
      fun hx => ⟨e.symm ⟨x, hx⟩, by simp [v]⟩⟩
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V :=
    { toFun := fun c => ∑ i, c i • v i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  let Q : Set (EuclideanSpace ℝ (Fin n)) := {c | ∀ i, 0 ≤ c i}
  have hQ : IsPolyhedron Q := by
    refine ⟨Fin n, inferInstance, fun i => -EuclideanSpace.single i 1, fun _ => 0, ?_⟩
    ext c
    simp [Q, rowPolyhedron, inner_neg_left, EuclideanSpace.inner_single_left]
  have heq : (PointedCone.hull ℝ S : Set V) = L.toAffineMap '' Q := by
    ext x
    rw [← hv]
    change x ∈ Submodule.span {r : ℝ // 0 ≤ r} (Set.range v) ↔ _
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨WithLp.toLp 2 (fun i => (c i).val), fun i => (c i).property, hc⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨fun i => ⟨c i, hc i⟩, rfl⟩
  rw [heq]
  exact hQ.affineImage _

theorem polyhedralCone_iff {K : Set V} (hz : 0 ∈ K)
    (hs : ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ K, t • x ∈ K) :
    IsPolyhedron K ↔ ∃ S : Set V, S.Finite ∧ K = (PointedCone.hull ℝ S : Set V) := by
  constructor
  · intro h
    obtain ⟨P, hp, hsub, hball⟩ := truncate_polyhedron h
    have hne : P.Nonempty := ⟨0, hball 0 hz (by simp)⟩
    let S := P.extremePoints ℝ
    refine ⟨S, finite_vertices hp.1, Set.Subset.antisymm ?_ ?_⟩
    · have hinc : P ⊆ (PointedCone.hull ℝ S : Set V) :=
        (polytope_eq_convexHull_vertices hp hne).le.trans
          (convexHull_min PointedCone.subset_hull (PointedCone.convex _))
      intro x hx
      have ht : 0 < ‖x‖ + 1 := by positivity
      apply (PointedCone.smul_mem_iff _ (inv_pos.mpr ht)).mp
      apply hinc
      apply hball _ (hs _ (inv_pos.mpr ht).le x hx)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
      simp
    · have hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
        intro x hx y hy
        have hm := h.convex hx hy (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹)
          (by norm_num) (by norm_num) (by norm_num)
        simpa [← smul_add, smul_inv_smul₀] using hs 2 (by norm_num) _ hm
      let C : PointedCone ℝ V :=
        { carrier := K
          zero_mem' := hz
          add_mem' := fun hx hy => hadd _ hx _ hy
          smul_mem' := fun t x hx => hs t.val t.property x hx }
      change PointedCone.hull ℝ S ≤ C
      exact Submodule.span_le.mpr fun _ hx => hsub hx.1
  · rintro ⟨S, hS, rfl⟩
    exact isPolyhedron_conicHull hS

end A056.Geometry
