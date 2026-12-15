import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedPairs
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ProperGluing
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.PointedRealization

open Filter Metric Set
open scoped Topology

namespace Geo05

universe u v

private def uliftIsometryEquiv (A : Type u) [MetricSpace A] : A ≃ᵢ ULift.{v} A :=
  ⟨Equiv.ulift.symm, isometry_iff_dist_eq.mpr fun _ _ => rfl⟩

private theorem properSpace_ulift (A : Type u) [MetricSpace A] [ProperSpace A] :
    ProperSpace (ULift.{v} A) := by
  let e := uliftIsometryEquiv.{u, v} A
  refine ⟨fun c r => ?_⟩
  rw [← e.apply_symm_apply c, ← e.image_closedBall]
  exact (isCompact_closedBall (e.symm c) r).image e.isometry.continuous

/-- Pointed approximation convergence of proper spaces has a common proper
realization with uniform convergence of distances to the opposite images. -/
theorem exists_pointed_proper_realization :
    Specs.Geo05.exists_pointed_proper_realization.{u, v} := by
  intro X Y mX mY properX properY o p h
  obtain ⟨Z, mZ, f, g, hf, hg, hbase, hnear⟩ := exists_pointed_pair_realizations o p h
  let : ∀ i, MetricSpace (Z i) := mZ
  -- The pairwise spaces and the two lifted domains share one universe.
  let : ∀ i : ℕ, ProperSpace (ULift.{v} (X i)) := fun i => properSpace_ulift (X i)
  let : ProperSpace (ULift.{u} Y) := properSpace_ulift Y
  let Xlift (i : ℕ) := uliftIsometryEquiv.{u, v} (X i)
  let Ylift := uliftIsometryEquiv.{v, u} Y
  let f' (i : ℕ) := f i ∘ (Xlift i).symm
  let g' (i : ℕ) := g i ∘ Ylift.symm
  have hf' (i : ℕ) : Isometry (f' i) := (hf i).comp (Xlift i).symm.isometry
  have hg' (i : ℕ) : Isometry (g' i) := (hg i).comp Ylift.symm.isometry
  have hnear' (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop,
        (∀ x ∈ closedBall (Xlift i (o i)) R,
          ∃ y, dist (f' i x) (g' i y) < ε) ∧
        (∀ y ∈ closedBall (Ylift p) R,
          ∃ x, dist (g' i y) (f' i x) < ε) := by
    filter_upwards [hnear R hR ε hε] with i hi
    constructor
    · intro x hx
      obtain ⟨y, hy⟩ := hi.1 ((Xlift i).symm x) hx
      exact ⟨Ylift y, hy⟩
    · intro y hy
      obtain ⟨x, hx⟩ := hi.2 (Ylift.symm y) hy
      exact ⟨Xlift i x, hx⟩
  obtain ⟨W, mW, properW, G, F, hG, hF, hdist⟩ :=
    properGluing (Ylift p) (fun i => Xlift i (o i)) g' f' hg' hf' hbase hnear'
  let := mW
  refine ⟨W, mW, properW, fun i => F i ∘ Xlift i, G ∘ Ylift,
    fun i => (hF i).comp (Xlift i).isometry, hG.comp Ylift.isometry, ?_, ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Function.comp_apply, hdist]
    exact hbase
  · intro R hR ε hε
    filter_upwards [hnear R hR ε hε] with i hi
    constructor
    · intro x hx
      obtain ⟨y, hy⟩ := hi.1 x hx
      exact (infDist_le_dist_of_mem (mem_range_self y)).trans_lt
        ((hdist i (Xlift i x) (Ylift y)).trans_lt hy)
    · intro y hy
      obtain ⟨x, hx⟩ := hi.2 y hy
      refine (infDist_le_dist_of_mem (mem_range_self x)).trans_lt ?_
      change dist (G (Ylift y)) (F i (Xlift i x)) < ε
      rw [dist_comm, hdist, dist_comm]
      exact hx

end Geo05
