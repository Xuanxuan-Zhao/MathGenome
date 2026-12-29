import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarRows
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_02
import Mathlib.Analysis.Convex.Topology
import Batteries.Tactic.OpenPrivate

open Metric
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
open private radial_point from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodyPolar

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem diamondPolar_convexHull (S : Set V) :
    diamondPolar (convexHull ℝ S) = {y | ∀ v ∈ S, ⟪y, v⟫ ≤ 1} := by
  refine Set.Subset.antisymm (diamondPolar_antitone (subset_convexHull ℝ S)) ?_
  intro y hy x hx
  have h : S ⊆ diamondPolar {y} := by
    intro v hv w hw
    obtain rfl : w = y := hw
    rw [real_inner_comm]
    exact hy v hv
  rw [real_inner_comm]
  exact convexHull_min h (convex_diamondPolar _) hx y rfl

variable {ι : Type} [Finite ι]

theorem normalize_rows (a : ι → V) (b : ι → ℝ)
    (h : (0 : V) ∈ interior (rowPolyhedron a b)) :
    (∀ i, a i ≠ 0 → 0 < b i) ∧
    rowPolyhedron a b = rowPolyhedron
      (fun i : {i // a i ≠ 0} => (b i.val)⁻¹ • a i.val) (fun _ => 1) := by
  obtain ⟨r, hr, hi⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have pos (i : ι) (hne : a i ≠ 0) : 0 < b i := by
    have hn := norm_pos_iff.mpr hne
    obtain ⟨x, hx, he⟩ := radial_point hr hn
    exact (mul_pos hn hr).trans_le (he.ge.trans (hi hx i))
  refine ⟨pos, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx i
    rw [real_inner_smul_left, inv_mul_le_one₀ (pos i i.property)]
    exact hx i
  · intro x hx i
    by_cases hne : a i = 0
    · simpa [hne] using interior_subset h i
    have hi' := hx ⟨i, hne⟩
    rw [real_inner_smul_left, inv_mul_le_one₀ (pos i hne)] at hi'
    exact hi'

variable [FiniteDimensional ℝ V]

theorem IsPolytope_diamondPolar {P : Set V} (hp : IsPolytope P)
    (h0 : (0 : V) ∈ interior P) : IsPolytope (diamondPolar P) := by
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed, hp.2⟩
  refine ⟨?_, (diamondPolar_body hc hp.1.convex h0).2.2.2.1.isBounded⟩
  let := (finite_vertices hp.1).fintype
  let e := Fintype.equivFin (P.extremePoints ℝ)
  refine ⟨_, inferInstanceAs (Finite (Fin (Fintype.card (P.extremePoints ℝ)))),
    fun i => (e.symm i).val, fun _ => 1, ?_⟩
  conv_lhs => rw [polytope_eq_convexHull_vertices hp ⟨0, interior_subset h0⟩, diamondPolar_convexHull]
  ext y
  constructor
  · intro hy i
    rw [real_inner_comm]
    exact hy _ (e.symm i).property
  · intro hy v hv
    rw [real_inner_comm]
    simpa using hy (e ⟨v, hv⟩)

theorem diamondPolar_rows [Nontrivial V] {J : Type} [Finite J] (a : J → V)
    (hb : Bornology.IsBounded (rowPolyhedron a (fun _ => 1))) :
    (0 : V) ∈ interior (convexHull ℝ (Set.range a)) ∧
    diamondPolar (rowPolyhedron a (fun _ => 1)) = convexHull ℝ (Set.range a) := by
  obtain ⟨R, hR, ho⟩ := hb.subset_closedBall_lt 0 0
  have pos (u : V) (hu : u ≠ 0) : ∃ i, 0 < ⟪u, a i⟫ := by
    by_contra! h
    have hn := norm_pos_iff.mpr hu
    have ht := div_pos (show 0 < R + 1 by positivity) hn
    have hx : ((R + 1) / ‖u‖) • u ∈ rowPolyhedron a (fun _ => 1) := by
      intro i
      rw [real_inner_smul_right, real_inner_comm]
      exact (mul_nonpos_of_nonneg_of_nonpos ht.le (h i)).trans zero_le_one
    have := ho hx
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      div_mul_cancel₀ _ hn.ne'] at this
    exact (lt_add_one R).not_ge this
  have ha (i : J) := subset_convexHull ℝ (Set.range a) (Set.mem_range_self i)
  have he : diamondPolar (rowPolyhedron a (fun _ => 1)) = convexHull ℝ (Set.range a) := by
    refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_diamondPolar _))
    · intro z hz
      by_contra h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      obtain ⟨i, _⟩ := pos v hv
      obtain ⟨p, ⟨hp, hm⟩, _⟩ := existsUnique_nearest ⟨a i, ha i⟩
        ((Set.finite_range a).isClosed_convexHull ℝ) (convex_convexHull ℝ _) z
      obtain ⟨hg, gap, hsq⟩ := nearest_gap (convex_convexHull ℝ _) h hp hm
      rw [hg.csSup_eq] at gap
      obtain ⟨j, hj⟩ := pos (z - p) (sub_ne_zero.mpr (fun e => h (e.symm ▸ hp)))
      have hs : 0 < ⟪z - p, p⟫ := hj.trans_le (hg.2 ⟨_, ha j, rfl⟩)
      have hx : ⟪z - p, p⟫⁻¹ • (z - p) ∈ rowPolyhedron a (fun _ => 1) := by
        intro k
        rw [real_inner_comm, real_inner_smul_left, inv_mul_le_one₀ hs]
        exact hg.2 ⟨_, ha k, rfl⟩
      have bad := hz _ hx
      rw [real_inner_comm, real_inner_smul_left, inv_mul_le_one₀ hs] at bad
      exact (sub_pos.mp (gap.symm ▸ hsq : 0 < ⟪z - p, z⟫ - ⟪z - p, p⟫)).not_ge bad
    · rintro _ ⟨i, rfl⟩ x hx
      exact hx i
  refine ⟨?_, he⟩
  rw [← he, mem_interior_iff_mem_nhds]
  refine nhds_basis_closedBall.mem_iff.mpr ⟨R⁻¹, inv_pos.mpr hR, ?_⟩
  intro y hy x hx
  have h := ho hx
  rw [mem_closedBall, dist_zero_right] at hy h
  exact (real_inner_le_norm y x).trans ((mul_le_mul hy h (norm_nonneg _) (inv_pos.mpr hR).le).trans
    (inv_mul_cancel₀ hR.ne').le)

end A056.Geometry
