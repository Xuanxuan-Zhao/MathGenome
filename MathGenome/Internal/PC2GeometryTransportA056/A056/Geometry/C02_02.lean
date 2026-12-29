import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C02_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyRows
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.ExtremeRepresentation
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.Foundations

open Filter Topology
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x y : V}

private theorem eq_of_active_subset
    (hx : x ∈ rowPolyhedron a b) (hy : y ∈ rowPolyhedron a b)
    (hk : {v ∈ affineDirection (rowPolyhedron a b) |
        ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ = 0} = ({0} : Set V))
    (hs : activeIndices a b x ⊆ activeIndices a b y) : y = x := by
  apply sub_eq_zero.mp
  change y - x ∈ ({0} : Set V)
  rw [← hk]
  refine ⟨AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ hy) (subset_affineSpan ℝ _ hx), ?_⟩
  intro i hi
  rw [inner_sub_right]
  exact sub_eq_zero.mpr ((show ⟪a i, y⟫ = b i from hs hi).trans
    (show ⟪a i, x⟫ = b i from hi).symm)

private theorem eventually_feasible_line (hx : x ∈ rowPolyhedron a b)
    {v : V} (hv : ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ rowPolyhedron a b := by
  have h : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  filter_upwards [h.eventually (eventually_strict_inactive hx)] with t ht
  intro i
  by_cases hi : i ∈ activeIndices a b x
  · rw [inner_add_right, real_inner_smul_right, hv i hi, mul_zero, add_zero]
    exact hx i
  · exact (ht i hi).le

theorem polytope_eq_convexHull_vertices [FiniteDimensional ℝ V] {P : Set V}
    (hp : IsPolytope P) (hne : P.Nonempty) :
    P = convexHull ℝ (P.extremePoints ℝ) :=
  VariationalNotes.ConvexGeometry.extremePoint_representation P hne
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed, hp.2⟩) hp.1.convex

theorem vertex_iff_active_kernel (hx : x ∈ rowPolyhedron a b) :
    x ∈ (rowPolyhedron a b).extremePoints ℝ ↔
      {v ∈ affineDirection (rowPolyhedron a b) |
        ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ = 0} = ({0} : Set V) := by
  constructor
  · intro he
    have hf : IsFace (rowPolyhedron a b) {x} :=
      (VariationalNotes.ConvexGeometry.extremePoint_iff_singleton_face _ _).mp he
    apply Set.Subset.antisymm
    · rintro v ⟨_, hv⟩
      have hp := eventually_feasible_line hx hv
      have hn := eventually_feasible_line hx (v := -v) (by
        intro i hi
        rw [inner_neg_right, hv i hi, neg_zero])
      obtain ⟨t, ht, hy, hz⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
        self_mem_nhdsWithin).and ((hp.and hn).filter_mono nhdsWithin_le_nhds)).exists
      have hs : x ∈ openSegment ℝ (x + t • v) (x + t • -v) := by
        refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [← smul_add, smul_neg, add_add_add_comm, add_neg_cancel, add_zero,
          ← two_smul ℝ x, smul_smul]
        norm_num
      have heq : x + t • v = x := hf.2.2 hy hz (Set.mem_singleton x) hs
      exact (smul_eq_zero.mp (add_left_cancel (heq.trans (add_zero x).symm))).resolve_left ht.ne'
    · exact Set.singleton_subset_iff.mpr ⟨Submodule.zero_mem _, fun i _ => inner_zero_right _⟩
  · intro hk
    refine ⟨hx, ?_⟩
    rintro y hy z hz ⟨s, t, hs, ht, hst, heq⟩
    apply eq_of_active_subset hx hy hk
    intro i hi
    change ⟪a i, y⟫ = b i
    change ⟪a i, x⟫ = b i at hi
    rw [← heq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hi
    apply (hy i).eq_of_not_lt
    intro hlt
    have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hs)
      (mul_le_mul_of_nonneg_left (hz i) ht.le)
    rw [hi, ← add_mul, hst, one_mul] at h
    exact lt_irrefl _ h

theorem finite_vertices {P : Set V} (hp : IsPolyhedron P) : (P.extremePoints ℝ).Finite := by
  classical
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  apply Set.Finite.of_injOn (f := activeIndices a b) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) _ Set.finite_univ
  intro x hx y hy hxy
  exact (eq_of_active_subset hx.1 hy.1 ((vertex_iff_active_kernel hx.1).mp hx) hxy.subset).symm

end A056.Geometry
