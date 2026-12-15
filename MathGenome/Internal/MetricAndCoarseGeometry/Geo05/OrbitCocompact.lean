import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Actions
import Mathlib.Topology.Algebra.ConstMulAction

open Set
open scoped NNReal

namespace Geo05

universe u v

section

variable (G : Type u) {X : Type v} [Group G] [MetricSpace X] [MulAction G X]

private theorem orbitNet_iff_dist (o : X) (R : ℝ≥0) :
    IsOrbitNet G o R ↔ ∀ x : X, ∃ g : G, dist x (g • o) ≤ (R : ℝ) := by
  change (MulAction.orbit G o ⊆ Set.univ ∧
    ∀ x ∈ (Set.univ : Set X), ∃ y ∈ MulAction.orbit G o, edist x y ≤ (R : ENNReal)) ↔ _
  simp only [subset_univ, true_and, mem_univ, true_implies, edist_le_coe, dist_le_coe,
    MulAction.mem_orbit_iff]
  constructor
  · intro h x
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := h x
    exact ⟨g, hg⟩
  · intro h x
    obtain ⟨g, hg⟩ := h x
    exact ⟨g • o, ⟨g, rfl⟩, hg⟩

private theorem isCocompactAction_of_compact_translates
    (h : LinearAlgebraicGroups.Geometry.IsCocompactAction G X) :
    IsCocompactAction G X := by
  obtain ⟨K, hK, hcover⟩ := h
  let q : X → Quotient (MulAction.orbitRel G X) :=
    Quotient.mk (MulAction.orbitRel G X)
  have hsurj : q '' K = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    intro z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    obtain ⟨g, k, hk, hg⟩ := hcover x
    refine ⟨k, hk, (Quotient.sound ?_).symm⟩
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, hg⟩)
  exact ⟨hsurj ▸ hK.image continuous_quotient_mk'⟩

variable [ProperSpace X] [IsIsometricSMul G X]

private theorem compact_translates_of_orbitNet {o : X} {R : ℝ≥0}
    (h : IsOrbitNet G o R) : LinearAlgebraicGroups.Geometry.IsCocompactAction G X := by
  refine ⟨Metric.closedBall o R, isCompact_closedBall _ _, ?_⟩
  intro x
  obtain ⟨g, hg⟩ := (orbitNet_iff_dist G o R).mp h x
  refine ⟨g, g⁻¹ • x, Metric.mem_closedBall.mpr ?_, smul_inv_smul g x⟩
  rw [← dist_smul g (g⁻¹ • x) o, smul_inv_smul]
  exact hg

end

/-- Cocompactness is equivalent to the existence of a finite-radius net orbit
at the given basepoint. -/
theorem isCocompactAction_iff_exists_orbitNet (G : Type u) {X : Type v}
    [Group G] [MetricSpace X] [ProperSpace X] [MulAction G X] [IsIsometricSMul G X]
    (o : X) :
    IsCocompactAction G X ↔ ∃ R : ℝ≥0, IsOrbitNet G o R := by
  constructor
  · intro h
    let : CompactSpace (Quotient (MulAction.orbitRel G X)) := h
    let q : X → Quotient (MulAction.orbitRel G X) :=
      Quotient.mk (MulAction.orbitRel G X)
    let U (n : ℕ) := q '' Metric.ball o (n : ℝ)
    have hOpen (n : ℕ) : IsOpen (U n) := isOpenMap_quotient_mk'_mul _ Metric.isOpen_ball
    have hCover : (Set.univ : Set (Quotient (MulAction.orbitRel G X))) ⊆ ⋃ n, U n := by
      intro z _
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x o)
      exact mem_iUnion.mpr ⟨n, x, Metric.mem_ball.mpr hn, rfl⟩
    have hMono : Monotone U := fun _ _ hnm =>
      Set.image_mono (Metric.ball_subset_ball (Nat.cast_le.mpr hnm))
    obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U hOpen hCover hMono.directed_le
    refine ⟨(n : ℝ≥0), (orbitNet_iff_dist G o _).mpr ?_⟩
    intro x
    obtain ⟨k, hk, hq⟩ := hn (Set.mem_univ (q x))
    have hxk : MulAction.orbitRel G X x k := Quotient.exact hq.symm
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxk)
    refine ⟨g, ?_⟩
    rw [← hg, dist_smul]
    exact (Metric.mem_ball.mp hk).le
  · rintro ⟨R, hR⟩
    exact isCocompactAction_of_compact_translates G (compact_translates_of_orbitNet G hR)

/-- Compactness of the orbit quotient agrees with the compact-translate formulation. -/
theorem isCocompactAction_iff_compact_translates (G : Type u) (X : Type v)
    [Group G] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X]
    [IsIsometricSMul G X] :
    IsCocompactAction G X ↔ LinearAlgebraicGroups.Geometry.IsCocompactAction G X := by
  refine ⟨?_, isCocompactAction_of_compact_translates G⟩
  intro h
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨R, hR⟩ := (isCocompactAction_iff_exists_orbitNet G o).mp h
  exact compact_translates_of_orbitNet G hR

end Geo05
