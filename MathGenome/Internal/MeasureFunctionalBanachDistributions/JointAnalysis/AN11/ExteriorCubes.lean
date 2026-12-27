import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ExteriorCubes
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyWhitney

open Set TopologicalSpace ExpandedFA.Distributions ExpandedFA.PartIV.HardyWhitney
open scoped ContDiff
namespace JointAnalysis.AN11

theorem exteriorGeometry {d : ℕ} (U : Opens (Domain d))
    (hne : (U : Set (Domain d))ᶜ.Nonempty) :
    CubeGeometry U (maximalCubes U) := by
  let S := maximalCubes (U : Set (Domain d))
  have hb : DistanceBounds U S := maximalCubes_distance _
  have hd := maximalCubes_disjoint hne
  refine ⟨maximalCubes_cover U.isOpen hne, hd, fun Q =>
    ⟨Q.val.isCompact_dilate _, maximalCubes_inside Q.property⟩,
    locallyFinite_stars U S hne hb hd, ?_, ?_, hb⟩
  · intro x
    obtain ⟨hf, hn⟩ := point_multiplicity_bound hne hb hd x
    exact subtype_counting_bound S (fun Q => x ∈ Q.star) _ hf hn
  · intro Q R h
    exact ⟨nested_side_le (Subset.refl _) hne hb hb R.property Q.property h,
      nested_side_le (Subset.refl _) hne hb hb Q.property R.property
        (by rwa [inter_comm])⟩

set_option maxHeartbeats 600000 in
theorem exteriorCubes : exteriorCubesType := by
  intro n
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm
  let B := max 1 ‖E.toContinuousLinearMap‖
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨A, hA, hder⟩ := normalizedCutoff_derivative_bounds (n+1)
  refine ⟨B * 22, A, by positivity, hA, ?_⟩
  intro a ha
  let t : Domain (n+1) → ℝ := fun x => x (Fin.last n)
  let g : Domain (n+1) → ℝ := fun x => a (fun i => x i.castSucc)
  have ht : Continuous t := continuous_apply _
  have hg : Continuous g := ha.comp (continuous_pi fun i => continuous_apply i.castSucc)
  let U : Opens (Domain (n+1)) := ⟨{x | t x < g x}, isOpen_lt ht hg⟩
  let G := {x | t x = g x}
  have hsub : G ⊆ (U : Set (Domain (n+1)))ᶜ := fun _ h hlt => (ne_of_lt hlt) h
  have hne : (U : Set (Domain (n+1)))ᶜ.Nonempty := by
    apply Nonempty.mono hsub
    refine ⟨Fin.snoc (α := fun _ : Fin (n+1) => ℝ) (0 : Domain n) (a 0), ?_⟩
    simp only [G, mem_ofPred_eq, t, g, Fin.snoc_last, Fin.snoc_castSucc]
  let S := maximalCubes (U : Set (Domain (n+1)))
  have hgeom : CubeGeometry U S := exteriorGeometry U hne
  have hb : DistanceBounds U S := maximalCubes_distance _
  refine ⟨U, S, normalizedCutoff S, rfl, hgeom, ?_, ?_, ?_,
    normalizedCutoff_sum hgeom, hder U S hgeom⟩
  · intro Q
    obtain ⟨hf, hn⟩ := nested_meeting_bound (Subset.refl _) hne hb hb hgeom.2.1 Q.property
    exact subtype_counting_bound S (fun R => (Q.val.star ∩ R.star).Nonempty) _ hf hn
  · intro Q x hx
    have hxU : x ∈ (U : Set (Domain (n+1))) := (hgeom.2.2.1 Q).2 hx
    obtain ⟨y, hy, he⟩ := exists_mem_frontier_infDist_compl_eq_dist hxU
      (nonempty_compl.mp hne)
    have hyG : y ∈ G := frontier_lt_subset_eq ht hg hy
    have hyE : E y ∈ E '' G := mem_image_of_mem E hyG
    obtain ⟨hl, hu⟩ := hb Q.val Q.property x hx
    change 9 * Q.val.side ≤ Metric.infDist (E x) (E '' G) ∧
      Metric.infDist (E x) (E '' G) ≤ B * 22 * Q.val.side
    constructor
    · apply (Metric.le_infDist ⟨_, hyE⟩).mpr
      rintro _ ⟨z, hz, rfl⟩
      refine hl.trans ((Metric.infDist_le_dist_of_mem (hsub hz)).trans ?_)
      have hdist :=
        (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin (n+1) => ℝ)).dist_le_mul (E x) (E z)
      rw [NNReal.coe_one, one_mul] at hdist
      change dist (E.symm (E x)) (E.symm (E z)) ≤ _ at hdist
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hdist
    · rw [he] at hu
      rw [mul_assoc]
      exact (Metric.infDist_le_dist_of_mem hyE).trans
        ((E.toContinuousLinearMap.dist_le_opNorm x y).trans
          (mul_le_mul (le_max_right _ _) hu dist_nonneg hB.le))
  · intro Q
    exact ⟨normalizedCutoff_contDiff hgeom (cutoffSum_contDiffAt hgeom) Q,
      normalizedCutoff_tsupport S Q, normalizedCutoff_nonneg S Q⟩

end JointAnalysis.AN11
