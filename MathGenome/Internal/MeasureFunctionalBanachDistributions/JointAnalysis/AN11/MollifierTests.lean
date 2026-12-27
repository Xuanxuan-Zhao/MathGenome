import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.MollifierTests
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionConvolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory Set
open scoped Topology ContDiff
namespace JointAnalysis.AN11
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

private theorem scaledSupport {ρ : Space d → 𝕜}
    (hs : tsupport ρ ⊆ Metric.closedBall 0 1) {ε : ℝ} (he : 0 < ε) :
    tsupport (scaledKernel ρ ε) ⊆ Metric.closedBall 0 ε := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  have h : ε⁻¹ • z ∈ Function.support ρ := by
    intro h0
    exact hz (by simp [scaledKernel, h0])
  have := hs (subset_closure h)
  simpa [Metric.mem_closedBall, norm_smul, Real.norm_eq_abs, abs_of_pos he,
    inv_mul_le_iff₀ he] using this

private def scaledTest (ρ : Space d → 𝕜) (hr : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ ⊆ Metric.closedBall 0 1) (ε : ℝ) (he : 0 < ε) :
    WholeTests d 𝕜 :=
  ⟨scaledKernel ρ ε, by unfold scaledKernel; fun_prop,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (scaledSupport hs he), subset_univ _⟩

open FiniteJets in
private theorem ofJets {K : Compacts (Space d)} {α : Type} {p : Filter α}
    {f : α → FixedSupport d 𝕜 K} {g : FixedSupport d 𝕜 K}
    (h : ∀ m, Tendsto (fun a => jet 𝕜 K m (f a)) p (𝓝 (jet 𝕜 K m g))) :
    Tendsto f p (𝓝 g) := by
  rw [(coordinateStageTopology d 𝕜 K).tendsto_nhds]
  intro m ε hε
  filter_upwards [Metric.tendsto_nhds.mp (h m) ε hε] with a ha
  apply (coordinateSupSeminorm_le_jet_norm 𝕜 K m _).trans_lt
  rwa [map_sub, ← dist_eq_norm]

theorem smoothTranslates : Expected.smoothTranslates := by
  intro d 𝕜 _ U ρ hr hs _ ε he x hx
  let r := scaledTest ρ hr hs ε he
  have hd : x ∈ convolutionDomain U r := by
    intro z hz
    apply hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using scaledSupport hs he hz
  obtain ⟨V, hxV, _, K, hK, hV⟩ := localConvolution_commonSupport U r x hd
  classical
  let R := fun l => testPartialWord ⊤ l r
  let F : List (Fin d) → Space d → FixedSupport d 𝕜 K :=
    fun l y => if hy : y ∈ V then
      ⟨translatedKernel (R l) y, (translatedKernel (R l) y).contDiff, by
        intro z hz
        exact image_eq_zero_of_notMem_tsupport fun h =>
          hz (hV y hy (translatedKernel_tsupport_mono
            (testPartialWord_tsupport_subset ⊤ l r) y h))⟩ else 0
  have hF (l) (y) (hy : y ∈ V) : ⇑(F l y) = fun z => R l (y - z) := by
    simp only [F, dite_eq_left hy]
    rfl
  have hJ (m l y) (hy : y ∈ V) :=
    (translationJet_eq_jet K m (R l) y (F l y) (hF l y hy)).symm
  refine ⟨V, K, hxV, hK, F, ?_⟩
  intro l y hy
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rw [hF l y hy]
    simp only [R, testPartialWord_coe]
    rfl
  · apply ofJets
    intro m
    rw [hJ m l y hy]
    apply (contDiff_translationJet K m (R l)).continuous.continuousAt.tendsto.congr'
    filter_upwards [V.isOpen.mem_nhds hy] with w hw using (hJ m l w hw).symm
  · intro i
    apply ofJets
    intro m
    have h := ((((contDiff_translationJet K m (R l)).differentiable (by simp)) y).hasFDerivAt.hasLineDerivAt (coordinateVector d i)).tendsto_slope_zero
    rw [translationJet_coordinate_derivative] at h
    rw [hJ m _ y hy]
    have hi : R (i :: l) = testPartialWord ⊤ [i] (R l) := by simp [R, testPartialWord]
    rw [hi]
    apply h.congr'
    have ht : Tendsto (fun t : ℝ => y + t • coordinateVector d i) (𝓝[≠] 0) (𝓝 y) := by
      have hc : Continuous (fun t : ℝ => y + t • coordinateVector d i) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [ht (V.isOpen.mem_nhds hy)] with t ht'
    rw [LinearMap.map_smul_of_tower, map_sub, hJ m l y hy, hJ m l _ ht']

private theorem coordBound (A : Space d →L[ℝ] 𝕜) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, ‖A (coordinateVector d i)‖ ≤ C) : ‖A‖ ≤ Real.sqrt d * C := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  have hv : ∑ i, v i • coordinateVector d i = v :=
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have hsum : ∑ i, ‖v i‖ ≤ Real.sqrt d * ‖v‖ := by
    rw [EuclideanSpace.norm_eq]
    simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin d => 1)
      (fun i => ‖v i‖)
  calc
    ‖A v‖ = ‖∑ i, v i • A (coordinateVector d i)‖ := by
      conv => lhs; rw [← hv, map_sum]
      simp only [map_smul]
    _ ≤ ∑ i, ‖v i • A (coordinateVector d i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖v i‖ * C := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
    _ = (∑ i, ‖v i‖) * C := (Finset.sum_mul ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsum hc).trans_eq (by ring)

private theorem wordShift {K : Compacts (Space d)} (φ : FixedSupport d 𝕜 K)
    (l : List (Fin d)) {m : ℕ} (hl : l.length ≤ m) (y v : Space d) :
    ‖partialWord φ l (y + v) - partialWord φ l y‖ ≤
      Real.sqrt d * coordinateSupSeminorm 𝕜 K (m+1) φ * ‖v‖ := by
  have hd := (partialWord_contDiff φ.contDiff l).differentiable (by simp)
  have hb (x : Space d) (_ : x ∈ univ) :
      ‖fderiv ℝ (partialWord φ l) x‖ ≤ Real.sqrt d * coordinateSupSeminorm 𝕜 K (m+1) φ := by
    apply coordBound _ (apply_nonneg _ _)
    intro i
    exact partialWord_stage_bound K φ (m+1) (i :: l) (by simpa using hl) x
  simpa using (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) hb (mem_univ y) (mem_univ (y+v))

private theorem scaledIntegral (ρ f : Space d → 𝕜) {ε : ℝ} (he : 0 < ε) (y : Space d) :
    (∫ z, scaledKernel ρ ε z * f (y + z)) = ∫ z, ρ z * f (y + ε • z) := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun z => ρ z * f (y + ε • z)) ε⁻¹ (hR := inv_nonneg.mpr he.le)
  simp only [smul_inv_smul₀ he.ne', inv_pow, inv_inv, Space, finrank_euclideanSpace,
    Fintype.card_fin] at h
  simp only [scaledKernel, smul_mul_assoc, integral_smul]
  rw [h, inv_smul_smul₀ (pow_ne_zero d he.ne')]

set_option maxHeartbeats 650000 in
private theorem integralBound {ρ : Space d → 𝕜} (hr : Continuous ρ)
    (hs : HasCompactSupport ρ) (hi : (∫ z, ρ z) = 1)
    {ε : ℝ} (he : 0 < ε) {K : Compacts (Space d)} (φ : FixedSupport d 𝕜 K)
    (l : List (Fin d)) {m : ℕ} (hl : l.length ≤ m) (y : Space d) :
    ‖(∫ z, scaledKernel ρ ε z * partialWord φ l (y + z)) - partialWord φ l y‖ ≤
      Real.sqrt d * ε * coordinateSupSeminorm 𝕜 K (m+1) φ * ∫ z, ‖z‖ * ‖ρ z‖ := by
  rw [scaledIntegral ρ _ he]
  let f := partialWord φ l
  let C := Real.sqrt d * ε * coordinateSupSeminorm 𝕜 K (m+1) φ
  have hf : Continuous f := (partialWord_contDiff φ.contDiff l).continuous
  have h1 : Integrable (fun z => ρ z * f (y + ε • z)) :=
    (show Continuous (fun z => ρ z * f (y + ε • z)) by fun_prop).integrable_of_hasCompactSupport
      (hs.mul_right (f' := fun z => f (y + ε • z)))
  have h2 : Integrable (fun z => ρ z * f y) :=
    (hr.integrable_of_hasCompactSupport hs).mul_const _
  have h3 : Integrable (fun z => ‖z‖ * ‖ρ z‖) :=
    (continuous_norm.mul hr.norm).integrable_of_hasCompactSupport
      (hs.norm.mul_left (f := fun z => ‖z‖))
  have h4 : (∫ z, ρ z * f y) = f y := by rw [integral_mul_const, hi, one_mul]
  change ‖(∫ z, ρ z * f (y + ε • z)) - f y‖ ≤ C * _
  rw [← h4, ← integral_sub h1 h2, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (h3.const_mul C)
  apply Eventually.of_forall
  intro z
  rw [← mul_sub, norm_mul]
  apply (mul_le_mul_of_nonneg_left (wordShift φ l hl y (ε • z)) (norm_nonneg (ρ z))).trans_eq
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
  unfold C
  ring

private def whole {K : Compacts (Space d)} (φ : FixedSupport d 𝕜 K) : WholeTests d 𝕜 :=
  TestFunction.ofSupportedIn (Ω := ⊤) (subset_univ _) φ

private theorem wordSub {K K' : Compacts (Space d)} (φ : FixedSupport d 𝕜 K)
    (ψ δ : FixedSupport d 𝕜 K') (hδ : ∀ y, δ y = ψ y - φ y) (l : List (Fin d)) :
    partialWord δ l = partialWord ψ l - partialWord φ l := by
  have h : whole δ = whole ψ - whole φ := by ext y; exact hδ y
  have hh := congrArg (testPartialWord ⊤ l) h
  rw [map_sub] at hh
  have h' := congrArg (fun t : WholeTests d 𝕜 => ⇑t) hh
  simp only [FunLike.coe_sub, testPartialWord_coe] at h'
  exact h'

set_option maxHeartbeats 600000 in
theorem reflectedEstimate : Expected.reflectedEstimate := by
  intro d 𝕜 _ ρ hr hs hi K K' hK
  obtain ⟨a, ha, hsub⟩ := K.isCompact.exists_cthickening_subset_open isOpen_interior hK
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)]
    with ε (he : 0 < ε) (hea : ε < a)
  intro φ
  let r := scaledTest ρ hr hs ε he
  let S := regularDistribution ⊤ r
  let g := convolutionInner S (whole φ)
  have hg : ContDiff ℝ ∞ g := convolutionInner_smooth S (whole φ)
  have hform (y) : g y = ∫ z, scaledKernel ρ ε z * φ (y + z) :=
    distributionConvolution_regularInner d 𝕜 r r.continuous.locallyIntegrable (whole φ) y
  have hz : EqOn g 0 (K' : Set (Space d))ᶜ := by
    intro y hy
    rw [hform]
    change _ = (0 : 𝕜)
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro z
    by_cases h : scaledKernel ρ ε z = 0
    · exact mul_eq_zero_of_left h _
    have hn : ‖z‖ ≤ ε := by
      simpa [Metric.mem_closedBall] using scaledSupport hs he
        (subset_closure (show z ∈ Function.support (scaledKernel ρ ε) from h))
    apply mul_eq_zero_of_right
    apply φ.zero_on_compl
    intro hm
    apply hy
    apply interior_subset
    apply hsub
    apply Metric.mem_cthickening_of_dist_le y (y + z) a _ hm
    simpa [dist_eq_norm] using hn.trans hea.le
  let ψ : FixedSupport d 𝕜 K' := ⟨g, hg, hz⟩
  let δ : FixedSupport d 𝕜 K' := ⟨g - φ, hg.sub φ.contDiff, by
    intro y hy
    have hy' : y ∉ K := fun h => hy (interior_subset (hK h))
    rw [Pi.sub_apply, hz hy, φ.zero_on_compl hy', Pi.zero_apply, sub_zero]⟩
  have hd : ∀ y, δ y = ψ y - φ y := fun _ => rfl
  refine ⟨ψ, δ, hform, hd, ?_⟩
  intro m
  have hp := apply_nonneg (coordinateSupSeminorm 𝕜 K (m+1)) φ
  have hmom : 0 ≤ ∫ z, ‖z‖ * ‖ρ z‖ :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply (coordinateSeminormFormula d 𝕜 K' m δ _ (by positivity)).mpr
  intro k hk b y _
  rw [← partialWord_ofFn δ.contDiff, wordSub φ ψ δ hd, Pi.sub_apply]
  let l := List.ofFn b
  change ‖partialWord (convolutionInner S (whole φ)) l y - partialWord φ l y‖ ≤ _
  rw [convolutionInner_partialWord]
  have heq : convolutionInner S (testPartialWord ⊤ l (whole φ)) y =
      ∫ z, scaledKernel ρ ε z * partialWord φ l (y + z) := by
    unfold S
    rw [distributionConvolution_regularInner d 𝕜 r r.continuous.locallyIntegrable]
    simp only [testPartialWord_coe]
    rfl
  rw [heq]
  exact integralBound hr.continuous
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs)
    hi he φ l (by simpa [l] using hk) y

end JointAnalysis.AN11
