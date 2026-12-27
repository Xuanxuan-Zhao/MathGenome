import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.CauchyStage
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrictSystem
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

open ExpandedFA.P1 Topology Filter Set
open scoped ComplexOrder Pointwise

namespace JointAnalysis.AN07.CauchyStage

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  {F : ℕ → Type*} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
  [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
  (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E]

/-- A disk that pulls back to a neighborhood on each step is a neighborhood. -/
theorem nhds_of_step_preimages (h : IsStrictSystem j) {V : Set E}
    (hc : AbsConvex 𝕜 V) (hv : ∀ n, j n ⁻¹' V ∈ 𝓝 0) : V ∈ 𝓝 (0 : E) := by
  let := Module.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  have ha : Absorbent ℝ V := by
    apply absorbent_iff_eventually_nhdsNE_zero.mpr
    intro x
    obtain ⟨n, y, rfl⟩ := h.1.cover x
    have := (h.1.lcs n).1.2
    have : ContinuousSMul ℝ (F n) := IsScalarTower.continuousSMul 𝕜
    filter_upwards [(absorbent_nhds_zero (𝕜 := ℝ) (hv n)).eventually_nhdsNE_zero y]
      with c hc'
    rw [← (j n).map_smul_of_tower]
    exact hc'
  let p := gaugeSeminorm hc.1 (hc.2.lift ℝ) ha
  have hp : ∀ n, Continuous (p.comp (j n)) := by
    intro n
    have := (h.1.lcs n).1.1
    have := (h.1.lcs n).1.2
    apply Seminorm.continuous (r := 2)
    refine mem_of_superset (hv n) fun y hy => (Seminorm.mem_ball_zero _).mpr ?_
    exact lt_of_le_of_lt (gauge_le_one_of_mem (show j n y ∈ V from hy)) one_lt_two
  have hp' : Continuous p := h.2.continuous_seminorm ⟨p, hp⟩
  have h0 : p 0 < 1 := by rw [map_zero]; exact zero_lt_one
  exact mem_of_superset (hp'.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0))
    (setOfPred_gauge_lt_one_subset_self (hc.2.lift ℝ) ha.zero_mem ha)

/-- On step m the constraints indexed by n ≥ m are automatic. -/
theorem stage_intersection (h : IsStrictSystem j) (U : ℕ → Set E)
    (hu : ∀ n, U n ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 (U n)) :
    (⋂ n, (LinearMap.range (j n) : Set E) + U n) ∈ 𝓝 (0 : E) := by
  apply nhds_of_step_preimages j h
  · apply AbsConvex.iInter
    intro n
    have hb : Balanced 𝕜 (LinearMap.range (j n) : Set E) :=
      balanced_iff_smul_mem.mpr fun c _ _ hx => (LinearMap.range (j n)).smul_mem c hx
    exact ⟨hb.add (hu n).2.1, (LinearMap.range (j n)).convex.add (hu n).2.2⟩
  intro m
  have := (h.1.lcs m).1.1
  have := h.2.isTopologicalAddGroup
  have hj : Continuous (j m) :=
    (h.2.continuous_iff_continuous_comp (j m)).mpr fun p => p.property m
  have hf : (⋂ n ∈ Finset.range m, U n) ∈ 𝓝 (0 : E) :=
    (biInter_finset_mem _).mpr fun n _ => (hu n).1
  rw [← map_zero (j m)] at hf
  refine mem_of_superset (hj.continuousAt.preimage_mem_nhds hf) fun y hy =>
    mem_iInter.mpr fun n => ?_
  rcases lt_or_ge n m with hn | hn
  · exact ⟨0, (LinearMap.range (j n)).zero_mem, j m y,
      mem_iInter₂.mp hy n (Finset.mem_range.mpr hn), zero_add _⟩
  · exact ⟨j m y, StrictSystem.increasing j h.1 hn (LinearMap.mem_range_self _ y),
      0, mem_of_mem_nhds (hu n).1, add_zero _⟩

theorem meetsStage : CauchyStageSpec.MeetsStage := by
  intro 𝕜 _ E _ _ F _ _ _ _ _ j t h ι _ _ _ x hx
  let := Module.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  have := h.2.continuousSMul
  have : LocallyConvexSpace 𝕜 E := by
    apply (locallyConvexSpace_iff_exists_convex_subset 𝕜 E).mpr
    intro z U hU
    obtain ⟨s, hs, hc, hsub⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ E).mp h.2.toLocallyConvexSpace z U hU
    exact ⟨s, hs, convex_of_nonneg_surjective_algebraMap 𝕜
      (fun _ => RCLike.nonneg_iff_exists_ofReal.mp) hc, hsub⟩
  by_contra! bad
  choose W hw a avoid using bad
  choose U hu sub using fun n => (nhds_hasBasis_absConvex 𝕜 E).mem_iff.mp (hw n)
  obtain ⟨i, hi⟩ := hx _ (stage_intersection j h U hu)
  obtain ⟨n, y, hy⟩ := h.1.cover (x i)
  obtain ⟨b, hbi, hba⟩ := exists_ge_ge i (a n)
  obtain ⟨z, ⟨w, hwz⟩, u, hU, he⟩ := mem_iInter.mp (hi i le_rfl b hbi) n
  apply avoid n b hba (y - w)
  rw [map_sub, hy, hwz, sub_right_comm, ← he, add_sub_cancel_left]
  exact sub n hU

end JointAnalysis.AN07.CauchyStage
