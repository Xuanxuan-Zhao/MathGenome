import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.MollifierTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.LocalLpSmoothing
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestOrder
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionMollification

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory ExpandedFA.P1
open scoped Topology ContDiff ENNReal
namespace JointAnalysis.AN11
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ} {U : Opens (Space d)}

private lemma commute (u : DistributionSpace ℂ U)
    (r : TestSpace ℂ (⊤ : Opens (Space d))) (x : Space d)
    (hx : x ∈ convolutionDomain U r) (α : MultiIndex d) :
    multiPartial (localConvolution u r) α x =
      localConvolution (distributionPartial α u) r x := by
  have hx' := localConvolution_derivativeDomain d ℂ U α r hx
  have eq : testPartialWord U (α.sort (· ≤ ·)) (convolutionTest r x hx) =
      ((-1 : ℂ) ^ α.card) • convolutionTest (kernelPartial α r) x hx' := by
    ext y
    rw [testPartialWord_coe]
    change partialWord (fun z => r (x - z)) _ y =
      (-1 : ℂ) ^ α.card * kernelPartial α r (x - y)
    rw [partialWord_const_sub r.contDiff, (localConvolution_kernelDerivative d ℂ α r).1,
      Multiset.length_sort]
    rfl
  rw [localConvolution_derivative d ℂ U α u r x hx,
    localConvolution_pairing d ℂ U u _ x hx',
    localConvolution_pairing d ℂ U _ r x hx]
  simp only [distributionPartial, smul_apply, ContinuousLinearMap.comp_apply,
    eq, map_smul, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]

private lemma inside {K : Set (Space d)} (hc : IsCompact K) (hk : K ⊆ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ innerDomain U ε := by
  obtain ⟨a, ha, hs⟩ := hc.exists_cthickening_subset_open U.isOpen hk
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with ε he
  intro x hx y hy
  exact hs (Metric.mem_cthickening_of_dist_le y x a K hx
    ((Metric.mem_closedBall.mp hy).trans (le_of_lt he)))

private lemma admissible {r : TestSpace ℂ (⊤ : Opens (Space d))}
    (hs : tsupport r ⊆ Metric.closedBall 0 1) {ε : ℝ} (he : 0 < ε) :
    innerDomain U ε ⊆ convolutionDomain U (Mollification.scaledKernel r ε) := by
  intro x hx z hz
  rw [Mollification.scalingSupport d ℂ r ε he] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  apply hx
  have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hs hw
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, sub_sub_cancel, norm_smul,
    Real.norm_eq_abs, abs_of_pos he]
  exact mul_le_of_le_one_right he.le hw'

set_option maxHeartbeats 800000 in
private lemma uniformPairing (u : DistributionSpace ℂ U)
    (r : TestSpace ℂ (⊤ : Opens (Space d)))
    (hs : tsupport r ⊆ Metric.closedBall 0 1) (hi : (∫ x, r x) = 1)
    (B : Set (TestSpace ℂ U)) (hb : Bounded B) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ φ ∈ B, tsupport φ ⊆ innerDomain U ε ∧
      Integrable (fun x => localConvolution u (Mollification.scaledKernel r ε) x * φ x) ∧
      ‖(∫ x, localConvolution u (Mollification.scaledKernel r ε) x * φ x) - u φ‖ < η := by
  obtain ⟨K, hk, S, rfl, hb'⟩ := (AN07.D02_07.boundedCriterion d ℂ U B).mp hb
  obtain ⟨a, ha, hl⟩ := K.isCompact.exists_cthickening_subset_open U.isOpen hk
  let L : Compacts (Space d) := ⟨Metric.cthickening a (K : Set (Space d)), K.isCompact.cthickening⟩
  have hkl : (K : Set (Space d)) ⊆ interior (L : Set (Space d)) :=
    (Metric.self_subset_thickening ha _).trans (Metric.thickening_subset_interior_cthickening _ _)
  obtain ⟨m, C, hc, hu⟩ := (AN07.localOrder d ℂ U u.toLinearMap).mp u.continuous L hl
  obtain ⟨M, hM⟩ := hb' (m+1)
  let I := ∫ z, ‖z‖ * ‖r z‖
  have hI : 0 ≤ I := integral_nonneg fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ht : Tendsto (fun ε : ℝ => C * (Real.sqrt d * ε * M * I)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul (Real.sqrt d)
        |>.mul_const M |>.mul_const I).const_mul C)
  filter_upwards [self_mem_nhdsWithin, inside K.isCompact hk,
    reflectedEstimate d ℂ r r.contDiff hs hi K L hkl, ht.eventually (gt_mem_nhds hη)]
    with ε (he : 0 < ε) hK heq hsmall
  rintro _ ⟨φ, hφ, rfl⟩
  have hsφ : tsupport (stageInclusion ℂ hk φ) ⊆ innerDomain U ε := by
    apply Set.Subset.trans _ hK
    apply closure_minimal _ K.isCompact.isClosed
    exact fun x hx => by_contra fun hn => hx (φ.zero_on_compl hn)
  obtain ⟨ψ, hψ, hint, hpair⟩ := Mollification.integralPairing d ℂ U u
    (Mollification.scaledKernel r ε) _ (hsφ.trans (admissible hs he))
  obtain ⟨g, δ, hg, hδ, hbδ⟩ := heq φ
  have hdiff : ψ - stageInclusion ℂ hk φ = stageInclusion ℂ (K := L) hl δ := by
    ext y
    change ψ y - φ y = δ y
    rw [hδ, hg, hψ, Mollification.reflectedSmoothing,
      ← integral_add_left_eq_self (fun x => Mollification.scaledKernel r ε (x - y) *
        stageInclusion ℂ hk φ x) y]
    simp only [add_sub_cancel_left, Mollification.scalingFormula d ℂ r ε he]
    rfl
  refine ⟨hsφ, hint, ?_⟩
  rw [hpair, ← map_sub, hdiff]
  refine lt_of_le_of_lt ((hu δ).trans (mul_le_mul_of_nonneg_left ((hbδ m).trans ?_) hc)) hsmall
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hM (Set.mem_image_of_mem _ hφ)) (mul_nonneg (Real.sqrt_nonneg _) he.le)) hI

theorem regularization : Expected.regularization := by
  intro d U u ρ hn hi hs
  let r := complexKernel ρ
  have hr : tsupport r ⊆ Metric.closedBall 0 1 := by
    apply Set.Subset.trans _ hs
    apply closure_mono
    intro x hx h
    exact hx (show Complex.ofReal (ρ x) = 0 by rw [h, Complex.ofReal_zero])
  have hm : (∫ x, r x) = 1 := by
    change (∫ x, Complex.ofReal (ρ x)) = 1
    rw [integral_complex_ofReal, hi, Complex.ofReal_one]
  have hval (ε : ℝ) (he : 0 < ε) (z : Space d) :
      Mollification.scaledKernel r ε z = (↑((ε ^ d)⁻¹ * ρ (ε⁻¹ • z)) : ℂ) := by
    rw [Mollification.scalingFormula d ℂ r ε he, Complex.ofReal_mul, Complex.real_smul]
    rfl
  refine ⟨?_, Mollification.distributionLimit d ℂ U u r hm, uniformPairing u r hr hm, ?_⟩
  · intro ε he
    let k := Mollification.scaledKernel r ε
    refine ⟨(localConvolution_smooth d ℂ U u k).mono (admissible hr he), ?_⟩
    intro x hx
    have hx' := admissible hr he hx
    exact ⟨⟨convolutionTest k x hx', fun y => hval ε he (x - y),
      localConvolution_pairing d ℂ U u k x hx'⟩, commute u k x hx'⟩
  · intro p hp hpt f hf hu K hc hk
    apply (localLpSmoothing U.isOpen hp hpt f hf ρ ρ.contDiff hn hi hs K hc hk).congr'
    filter_upwards [self_mem_nhdsWithin, inside hc hk] with ε (he : 0 < ε) hsub
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    have hx' := admissible hr he (hsub hx)
    rw [Pi.sub_apply, regularize, localConvolution_pairing d ℂ U u _ x hx', hu]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (f y * ·) (hval ε he (x - y)).symm)

theorem mem_innerDomain_iff {ε : ℝ} (he : 0 ≤ ε) (x : Space d) :
    x ∈ innerDomain U ε ↔ ENNReal.ofReal ε < Metric.infEDist x (U : Set (Space d))ᶜ := by
  rw [← not_le, ← Metric.mem_cthickening_iff,
    Metric.cthickening_eq_biUnion_closedBall _ he, U.isOpen.isClosed_compl.closure_eq]
  constructor
  · intro hx h
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp h
    exact hy (hx (Metric.mem_closedBall'.mp hxy))
  · intro hx y hy
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨y, hn, Metric.mem_closedBall'.mp hy⟩)

end JointAnalysis.AN11
