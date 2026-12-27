import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakToStrong
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestCompactness
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C05_02
import MathGenome.Internal.FourierSobolev.P102.U4.LocalOrder

open TopologicalSpace Topology Filter P102.U4 ExpandedFA.P1

namespace JointAnalysis.AN07.WeakToStrong

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {K : Compacts (Space d)}

/-- Uniform boundedness supplies a common zero neighborhood. A single
derivative order controls the finitely many seminorms defining a smaller one. -/
private theorem commonBall (w : ℕ → FixedSupport d 𝕜 K →L[𝕜] 𝕜)
    (hw : ∀ f, Tendsto (fun j => w j f) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ m δ, 0 < δ ∧ ∀ j f, coordinateSupSeminorm 𝕜 K m f < δ → ‖w j f‖ < ε := by
  obtain ⟨hF, hT, hp⟩ := TestStages.stages d 𝕜 K
  let _ := hp.continuousSMul
  obtain ⟨U, hU, hmap⟩ := C05_02.fSpaceOrbits 𝕜 _ 𝕜 ℕ hF.1 w
    (fun f => BoundedSets.convergent_sequence_bounded 𝕜 𝕜 _ 0 (hw f))
    _ (Metric.ball_mem_nhds 0 hε)
  obtain ⟨⟨s, δ⟩, hδ, hs⟩ := hp.hasBasis_zero_ball.mem_iff.mp hU
  have hle : s.sup (coordinateSupSeminorm 𝕜 K) ≤ coordinateSupSeminorm 𝕜 K (s.sup id) :=
    Finset.sup_le fun _ hi => coordinateSupSeminorm_monotone 𝕜 K (Finset.le_sup (f := id) hi)
  refine ⟨s.sup id, δ, hδ, fun j f hf => ?_⟩
  have hfU : f ∈ U := hs ((s.sup (coordinateSupSeminorm 𝕜 K)).mem_ball_zero.mpr
    (lt_of_le_of_lt (hle f) hf))
  simpa only [Metric.mem_ball, dist_zero_right] using hmap j ⟨f, hfU, rfl⟩

private theorem uniformOnStage (w : ℕ → FixedSupport d 𝕜 K →L[𝕜] 𝕜)
    (hw : ∀ f, Tendsto (fun j => w j f) atTop (𝓝 0))
    (S : Set (FixedSupport d 𝕜 K)) (hS : Bounded S) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ f ∈ S, ‖w j f‖ < ε := by
  obtain ⟨m, δ, hδ, hball⟩ := commonBall w hw _ (half_pos hε)
  obtain ⟨T, hT, _, hnet⟩ := TestCompactness.finiteNet d 𝕜 K S hS m δ hδ
  have centers : ∀ᶠ j in atTop, ∀ g ∈ T, ‖w j g‖ < ε / 2 := by
    apply (eventually_all_finite hT).mpr
    intro g _
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (hw g) _ (half_pos hε))
  filter_upwards [centers] with j hj f hf
  obtain ⟨g, hg, hfg⟩ := hnet f hf
  calc
    ‖w j f‖ = ‖w j (f - g) + w j g‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hball j _ hfg) (hj g hg)
    _ = ε := add_halves ε

theorem uniformOnBounded : WeakToStrongSpec.UniformOnBounded := by
  intro d 𝕜 _ Ω u v hu A hA
  obtain ⟨K, hK, S, rfl, hS⟩ := (D02_07.boundedCriterion d 𝕜 Ω A).mp hA
  obtain ⟨_, hT, hp⟩ := TestStages.stages d 𝕜 K
  let _ := hp.continuousSMul
  have hb : Bounded S := (BoundedSets.bounded_iff_isVonNBounded 𝕜 S).mpr
    (hp.isVonNBounded_iff_seminorm_bddAbove.mpr hS)
  let w := fun j => (u j - v).comp (stageInclusion 𝕜 hK)
  have hw : ∀ f, Tendsto (fun j => w j f) atTop (𝓝 0) := by
    intro f
    simpa only [w, ContinuousLinearMap.comp_apply, sub_apply, sub_self] using
      (hu (stageInclusion 𝕜 hK f)).sub
      (tendsto_const_nhds (x := v (stageInclusion 𝕜 hK f)))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [uniformOnStage w hw S hb ε hε] with j hj
  rintro _ ⟨f, hf, rfl⟩
  rw [dist_comm, dist_eq_norm]
  exact hj f hf

end JointAnalysis.AN07.WeakToStrong
