import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.LocalKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Periodize
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.CutoffLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestOrder

noncomputable section
open TopologicalSpace P102.U4 ExpandedFA.PartIV.Periodic
namespace JointAnalysis.AN07
open CutoffLiftSpec
variable {d : ℕ}

private lemma enclosingBox {s : Set (Space d)} (hs : IsCompact s) :
    ∃ Q : PeriodBox d, s ⊆ Q.region := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn
    (coordinates d).continuous.continuousOn
  let R := |C| + 1
  have hp : 0 < R := by unfold R; positivity
  refine ⟨⟨fun _ => -R, fun _ => R + R, fun _ => add_pos hp hp⟩, ?_⟩
  intro x hx i
  have hi : |x i| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (coordinates d x) i).trans (hC x hx)
  have h : |x i| < R := lt_of_le_of_lt (hi.trans (le_abs_self C)) (lt_add_one _)
  change -R < x i ∧ x i < -R + (R + R)
  rw [neg_add_cancel_left]
  exact abs_lt.mp h

private lemma extend_apply {W U : Opens (Space d)} (i : W ≤ U) (f : TestSpace ℂ W) (x : Space d) :
    zeroExtension ℂ i f x = f x := by
  simp [zeroExtension, P102.U4.zeroExtension, TestFunction.monoCLM_apply, i]

private lemma localLift {W U : Opens (Space d)} (hw : W ≤ U)
    (hc : IsCompact (closure (W : Set (Space d)))) (hu : closure (W : Set (Space d)) ⊆ U)
    (P : ∀ Q : PeriodBox d, TestSpace ℂ Q.region →ₗ[ℂ] Smooth ℂ d)
    (hp : ∀ (Q : PeriodBox d) (f : TestSpace ℂ Q.region) (x : Space d), x ∈ Q.region → lift (P Q f) (Q.unitCoord x) = f x) :
    ∃ (Q : PeriodBox d) (i : W ≤ Q.region) (L : Smooth ℂ d →L[ℂ] TestSpace ℂ U),
      ∀ f : TestSpace ℂ W, L (P Q (zeroExtension ℂ i f)) = zeroExtension ℂ hw f := by
  obtain ⟨ρ, _, O, ho, _, he⟩ := cutoff d U ⟨closure (W : Set (Space d)), hc⟩ hu
  let χ : TestSpace ℂ U := TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] ℂ) ρ
  have hχ : ∀ x ∈ W, χ x = 1 := by
    intro x hx
    change (ρ x : ℂ) = 1
    rw [he x (ho (subset_closure hx))]
    simp
  obtain ⟨Q, hQ⟩ := enclosingBox χ.hasCompactSupport
  have i : W ≤ Q.region := fun x hx => hQ (subset_tsupport χ (show χ x ≠ 0 by rw [hχ x hx]; simp))
  obtain ⟨A, ha, _⟩ := cutoffLift
  let o := (coordinates d).symm Q.base
  let l := (coordinates d).symm Q.side
  refine ⟨Q, i, (stageInclusion ℂ (K := supportCompact χ) χ.tsupport_subset).comp
    (A o l χ), ?_⟩
  intro f
  ext x
  rw [extend_apply hw]
  change A o l χ (P Q (zeroExtension ℂ i f)) x = f x
  rw [ha]
  by_cases hx : x ∈ Q.region
  · rw [show rescale o l x = Q.unitCoord x from rfl, hp _ _ x hx]
    rw [extend_apply i]
    by_cases hwx : x ∈ W
    · rw [hχ x hwx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (f := f) (fun h => hwx (f.tsupport_subset h)), mul_zero]
  · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hQ h))
    rw [hz, zero_mul]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (i (f.tsupport_subset h)))).symm

private lemma pullContinuous (Q : PeriodBox d) (P : TestSpace ℂ Q.region →ₗ[ℂ] Smooth ℂ d)
    (hb : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (K : Compacts (Space d)) (h : (K : Set (Space d)) ⊆ Q.region) (f : FixedSupport d ℂ K),
      smoothPartialSeminorm ℂ d m (P (stageInclusion ℂ h f)) ≤
        C * coordinateSupSeminorm ℂ K m f)
    (T : TorusDistribution ℂ d) :
    Continuous (T.toLinearMap.comp P) := by
  apply (JointAnalysis.AN07.localOrder d ℂ Q.region _).mpr
  intro K hK
  obtain ⟨D, m, ht⟩ := distribution_finite_order T
  obtain ⟨C, hc, h⟩ := hb m
  refine ⟨m, D * C, mul_nonneg D.coe_nonneg hc.le, fun f => ?_⟩
  rw [mul_assoc]
  exact (ht (P (stageInclusion ℂ hK f))).trans
    (mul_le_mul_of_nonneg_left (h K hK f) D.coe_nonneg)

theorem localKernel : Expected.LocalKernel := by
  intro a b ha hb U V B h₁ h₂ W Z hw hz cw uw cz uz
  obtain ⟨P, hp, bound, prod⟩ := PeriodBox.periodization
  obtain ⟨Q, i, L, hl⟩ := localLift hw cw uw (fun Q => P Q) (hp a)
  obtain ⟨R, j, M, hm⟩ := localLift hz cz uz (fun R => P R) (hp b)
  let F := B.compl₁₂ L.toLinearMap M.toLinearMap
  obtain ⟨fa, ma, wa⟩ := D04_04.smoothTopology a
  obtain ⟨fb, mb, wb⟩ := D04_04.smoothTopology b
  have joint := (D04_06.separateContinuity fa fb wa wb ma mb F
    (fun g => (h₁ (M g)).comp L.continuous)
    (fun f => (h₂ (L f)).comp M.continuous)).2
  obtain ⟨T, ht⟩ := (D04_05.schwartzKernel a b ha hb F).1.mp joint
  obtain ⟨eq, tensor⟩ := prod a b Q R
  have inc : productOpen W Z ≤ (Q.prod R).region := by
    rw [eq]
    exact fun _ hx => ⟨i hx.1, j hx.2⟩
  let S : DistributionSpace ℂ (Q.prod R).region :=
    ⟨T.toLinearMap.comp (P (Q.prod R)), pullContinuous _ _ (bound _ _) T⟩
  refine ⟨S.comp (zeroExtension ℂ inc), ?_⟩
  intro f g h he
  change _ = T (P (Q.prod R) (zeroExtension ℂ inc h))
  rw [tensor (zeroExtension ℂ i f) (zeroExtension ℂ j g) (zeroExtension ℂ inc h) (by intro x; simp only [extend_apply, he])]
  refine Eq.trans ?_ (ht _ _)
  change _ = B (L (P Q (zeroExtension ℂ i f))) (M (P R (zeroExtension ℂ j g)))
  rw [hl, hm]

end JointAnalysis.AN07
