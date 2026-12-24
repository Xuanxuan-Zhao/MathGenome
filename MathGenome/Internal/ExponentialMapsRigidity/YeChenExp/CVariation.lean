import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CVariation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInterpolate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDriving
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMarkedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal Interval

namespace YeChenExp

open Specs.YeChenExp.CVariation (ChainVariationEndpoints)
open private mem_disk disk_open chain_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz

private def elementaryField (ξ : T) (z : ℂ) : ℂ :=
  z * ((ξ.val + z) / (ξ.val - z))

private def markedRate (v : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (v z - v w) / (z - w) + (star (v z) * w + star z * v w) / (1 - star z * w)

private theorem circle_norm (ξ : T) : ‖ξ.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ξ.property

local instance : CompactSpace T :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)

private theorem circle_sub_ne_zero (ξ : T) {z : ℂ} (hz : z ∈ unitDisk) :
    ξ.val - z ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  exact (mem_disk.mp hz).ne (he ▸ circle_norm ξ)

private theorem continuous_elementaryField {z : ℂ} (hz : z ∈ unitDisk) :
    Continuous (fun ξ : T => elementaryField ξ z) := by
  unfold elementaryField
  exact continuous_const.mul ((continuous_subtype_val.add continuous_const).div
    (continuous_subtype_val.sub continuous_const) (fun ξ => circle_sub_ne_zero ξ hz))

private theorem markedRate_elementary {z w : ℂ} (hz : z ∈ unitDisk) (hw : w ∈ unitDisk)
    (hzw : z ≠ w) (ξ : T) :
    (markedRate (elementaryField ξ) z w).re = chainPoissonKernel z ξ.val * chainPoissonKernel w ξ.val := by
  let c : ℂ := ξ.val
  let a : ℂ := z / c
  let b : ℂ := w / c
  have hc : ‖c‖ = 1 := circle_norm ξ
  have hc₀ : c ≠ 0 := by
    intro h
    simp [h] at hc
  have hcstar : star c * c = 1 := by
    simpa [mul_comm, Complex.normSq_eq_norm_sq, hc] using Complex.mul_conj c
  have hza : c * a = z := mul_div_cancel₀ z hc₀
  have hwb : c * b = w := mul_div_cancel₀ w hc₀
  have ha : a ∈ unitDisk := mem_disk.mpr (by simpa [a, norm_div, hc] using mem_disk.mp hz)
  have hb : b ∈ unitDisk := mem_disk.mpr (by simpa [b, norm_div, hc] using mem_disk.mp hw)
  have hab : a ≠ b := fun he => hzw (hza ▸ hwb ▸ congrArg (c * ·) he)
  let v : ℂ → ℂ := fun q => q * ((1 + q) / (1 - q))
  have hfield (q : ℂ) : elementaryField ξ (c * q) = c * v q := by
    change c * q * ((c + c * q) / (c - c * q)) = c * (q * ((1 + q) / (1 - q)))
    rw [show c + c * q = c * (1 + q) by ring, show c - c * q = c * (1 - q) by ring,
      mul_div_mul_left _ _ hc₀, mul_assoc]
  have hpoisson (q : ℂ) : chainPoissonKernel (c * q) ξ.val = chainPoissonKernel q 1 := by
    change (1 - ‖c * q‖ ^ 2) / ‖c - c * q‖ ^ 2 = (1 - ‖q‖ ^ 2) / ‖1 - q‖ ^ 2
    rw [show c - c * q = c * (1 - q) by ring]
    simp only [norm_mul, hc, one_mul]
  rw [← hza, ← hwb, hpoisson, hpoisson]
  have hstar (u t : ℂ) : star (c * u) * (c * t) = star u * t := by
    rw [star_mul, show star u * star c * (c * t) = (star c * c) * (star u * t) by ring,
      hcstar, one_mul]
  unfold markedRate
  rw [hfield, hfield, hstar, hstar, hstar,
    ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hc₀]
  exact chainMarkedRate_direction_one ha hb hab

private theorem markedRate_integral {μ : Measure T} [IsFiniteMeasure μ]
    {p : ℂ → ℂ} {z w : ℂ} (hz : z ∈ unitDisk) (hw : w ∈ unitDisk) (hzw : z ≠ w)
    (hp : ∀ a ∈ unitDisk, p a = ∫ ξ : T, (ξ.val + a) / (ξ.val - a) ∂μ) :
    (markedRate (fun a => a * p a) z w).re =
      ∫ ξ : T, chainPoissonKernel z ξ.val * chainPoissonKernel w ξ.val ∂μ := by
  let F : T → ℂ := fun ξ => elementaryField ξ z
  let G : T → ℂ := fun ξ => elementaryField ξ w
  have hF : Continuous F := continuous_elementaryField hz
  have hG : Continuous G := continuous_elementaryField hw
  have hZ : z * p z = ∫ ξ, F ξ ∂μ := by
    rw [hp z hz, ← integral_const_mul]
    rfl
  have hW : w * p w = ∫ ξ, G ξ ∂μ := by
    rw [hp w hw, ← integral_const_mul]
    rfl
  have hI : Continuous (fun ξ : T => markedRate (elementaryField ξ) z w) := by
    unfold markedRate
    change Continuous (fun ξ => (F ξ - G ξ) / (z - w) +
      (star (F ξ) * w + star z * G ξ) / (1 - star z * w))
    exact ((hF.sub hG).div_const _).add
      (((hF.star.mul continuous_const).add (continuous_const.mul hG)).div_const _)
  calc
    _ = (∫ ξ : T, markedRate (elementaryField ξ) z w ∂μ).re := by
      unfold markedRate
      simp only [hZ, hW]
      change _ = (∫ ξ : T, (F ξ - G ξ) / (z - w) +
        (star (F ξ) * w + star z * G ξ) / (1 - star z * w) ∂μ).re
      have integrable {f : T → ℂ} (hf : Continuous f) : Integrable f μ :=
        hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hL : Integrable (fun ξ => (F ξ - G ξ) / (z - w)) μ :=
        integrable ((hF.sub hG).div_const _)
      have hS : Integrable (fun ξ => star (F ξ) * w) μ :=
        integrable (hF.star.mul continuous_const)
      have hT : Integrable (fun ξ => star z * G ξ) μ :=
        integrable (continuous_const.mul hG)
      have hR : Integrable (fun ξ => (star (F ξ) * w + star z * G ξ) / (1 - star z * w)) μ :=
        integrable (((hF.star.mul continuous_const).add
          (continuous_const.mul hG)).div_const _)
      rw [integral_add hL hR, integral_div, integral_div, integral_sub (integrable hF) (integrable hG),
        integral_add hS hT, integral_mul_const, integral_const_mul]
      have hc : (∫ ξ, star (F ξ) ∂μ) = star (∫ ξ, F ξ ∂μ) := integral_conj
      rw [hc]
    _ = _ := by
      change RCLike.re (K := ℂ) (∫ ξ : T, markedRate (elementaryField ξ) z w ∂μ) = _
      rw [← integral_re (hI.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      exact integral_congr_ae (Eventually.of_forall (markedRate_elementary hz hw hzw))

private theorem poisson_integral_continuousOn {μ : Measure T} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ unitDisk) :
    ContinuousOn (fun w => ∫ ξ : T, chainPoissonKernel z ξ.val *
      chainPoissonKernel w ξ.val ∂μ) unitDisk := by
  let : LocallyCompactSpace unitDisk := disk_open.locallyCompactSpace
  let f : unitDisk → T → ℝ := fun w ξ =>
    chainPoissonKernel z ξ.val * chainPoissonKernel w.val ξ.val
  have h : Continuous f.uncurry := by
    have hξ : Continuous (fun q : unitDisk × T => q.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hw : Continuous (fun q : unitDisk × T => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    change Continuous (fun q : unitDisk × T =>
      ((1 - ‖z‖ ^ 2) / ‖q.2.val - z‖ ^ 2) *
        ((1 - ‖q.1.val‖ ^ 2) / ‖q.2.val - q.1.val‖ ^ 2))
    apply Continuous.mul
    · exact continuous_const.div ((hξ.sub continuous_const).norm.pow 2)
        (fun q => pow_ne_zero _ (norm_ne_zero_iff.mpr (circle_sub_ne_zero q.2 hz)))
    · exact (continuous_const.sub (hw.norm.pow 2)).div ((hξ.sub hw).norm.pow 2)
        (fun q => pow_ne_zero _ (norm_ne_zero_iff.mpr (circle_sub_ne_zero q.2 q.1.property)))
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun w : unitDisk => ∫ ξ : T, f w ξ ∂μ)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ)

private theorem markedRate_integral_diagonal {μ : Measure T} [IsFiniteMeasure μ]
    {p : ℂ → ℂ} {z : ℂ} (hz : z ∈ unitDisk)
    (hhol : D12Complex.HolomorphicOn unitDisk p)
    (hp : ∀ a ∈ unitDisk, p a = ∫ ξ : T, (ξ.val + a) / (ξ.val - a) ∂μ) :
    let v := fun a => a * p a
    (deriv v z + (star (v z) * z + star z * v z) / (1 - star z * z)).re =
      ∫ ξ : T, (chainPoissonKernel z ξ.val) ^ 2 ∂μ := by
  let v := fun a => a * p a
  have hdiff : DifferentiableAt ℂ v z := differentiableAt_id.mul (hhol.2 z hz)
  have hlimit := chainMarkedRate_diagonal hz hdiff
  have hlim₂ := (poisson_integral_continuousOn (μ := μ) hz z hz).tendsto
  rw [nhdsWithin_eq_nhds.mpr (disk_open.mem_nhds hz)] at hlim₂
  apply tendsto_nhds_unique hlimit
  rw [show (∫ ξ : T, (chainPoissonKernel z ξ.val) ^ 2 ∂μ) =
      (∫ ξ : T, chainPoissonKernel z ξ.val * chainPoissonKernel z ξ.val ∂μ) by simp [pow_two] ]
  refine (hlim₂.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (t := {z}ᶜ) (disk_open.mem_nhds hz),
    (self_mem_nhdsWithin : {z}ᶜ ∈ 𝓝[≠] z)] with w hw hne
  exact (markedRate_integral hz hw (Ne.symm hne) hp).symm

private theorem chain_variation_of_driving {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U) :
    ∃ ν : ChainDrivingKernel,
      IsChainDrivingProbability ν ∧ ChainVariationFormulas U (chainEndTime Ω) ν := by
  obtain ⟨E, p, ν, _, _, hEae, hprob, hV, hp, _⟩ := chainDriving hΩ hU
  let : IsMarkovKernel ν := hprob
  refine ⟨ν, hprob, ?_⟩
  filter_upwards [hEae] with K hK
  intro A B hA hAB hB hKi x hx
  obtain ⟨V, _, hrel, hlim, _⟩ := hV K hK
  obtain ⟨hh, _, hrep⟩ := hp K
  have hrep' (z : ℂ) (hz : z ∈ unitDisk) := (hrep z hz).2
  have hAK : 0 ≤ K := hA.trans hKi.1.le
  have hKB : K ≤ B := hKi.2.le
  have hKt : K ∈ Icc 0 (chainEndTime Ω) := ⟨hAK, hKB.trans hB⟩
  have hBt : B ∈ Icc 0 (chainEndTime Ω) := ⟨hAK.trans hKB, hB⟩
  have hsub : U B ⊆ U K := hU.1 hKt hBt hKB
  have hpair := chain_pair (hU.2.1 K hKt).1
  have hmap := hpair.2.2.2.1
  have hinj : InjOn (chainChart U K) (U K) := hpair.2.2.2.2.2.injOn
  have hzx := hmap (hsub hx)
  obtain ⟨hr, hg⟩ := chainMarkedPotential_velocity hΩ hU hA hAB hB hKi hh hrel hlim x hx
  refine ⟨?_, ?_⟩
  · dsimp only at hr
    rw [markedRate_integral_diagonal hzx hh hrep'] at hr
    exact hr
  · intro y hy hxy
    have hzy := hmap (hsub hy)
    have hne : chainChart U K x ≠ chainChart U K y :=
      fun he => hxy (hinj (hsub hx) (hsub hy) he)
    have hd := hg y hy hxy
    change HasDerivAt _ (-(markedRate (fun a => a * p K a) (chainChart U K x)
      (chainChart U K y)).re) K at hd
    rw [markedRate_integral hzx hzy hne hrep'] at hd
    exact hd

private theorem integrate_negative_derivative {A B J : ℝ} {f r : ℝ → ℝ} {C : ℝ≥0}
    (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ J) (hlip : LipschitzOnWith C f (Icc A B))
    (hd : ∀ᵐ K ∂chainTimeMeasure J, K ∈ Ioo A B → HasDerivAt f (-r K) K) :
    IntervalIntegrable r volume A B ∧ f A - f B = ∫ K in A..B, r K := by
  have hac : AbsolutelyContinuousOnInterval f A B :=
    (uIcc_of_le hAB.le ▸ hlip).absolutelyContinuousOnInterval
  have hae : (fun K => -deriv f K) =ᵐ[volume.restrict (Ioo A B)] r := by
    have hsub : Ioo A B ⊆ Icc 0 J := fun _ h => ⟨hA.trans h.1.le, h.2.le.trans hB⟩
    have hd' : ∀ᵐ K ∂volume.restrict (Ioo A B), K ∈ Ioo A B → HasDerivAt f (-r K) K :=
      hd.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [hd', ae_restrict_mem measurableSet_Ioo] with K hder hK
    rw [(hder hK).deriv, neg_neg]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hAB.le] at ⊢
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hAB.le).mp
      hac.intervalIntegrable_deriv).neg.congr hae
  · have hae' : (fun K => -deriv f K) =ᵐ[volume.restrict (Ι A B)] r := by
      rwa [uIoc_of_le hAB.le, ← restrict_Ioo_eq_restrict_Ioc]
    rw [← intervalIntegral.integral_congr_ae_restrict hae', intervalIntegral.integral_neg,
      hac.integral_deriv_eq_sub, neg_sub]

private theorem chain_variation_endpoints {U : ℝ → Set ℂ} {J : ℝ} {ν : ChainDrivingKernel}
    (hlip : ChainMarkedLipschitz U J) (hd : ChainVariationFormulas U J ν) :
    ChainVariationEndpoints U J ν := by
  intro A B hA hAB hB x hx
  rcases hAB.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨⟨C, hC⟩, hG⟩ := hlip A B hA hlt hB x hx
    obtain ⟨hi, he⟩ := integrate_negative_derivative hA hlt hB hC
      (hd.mono fun K hK hKi => (hK A B hA hlt hB hKi x hx).1)
    refine ⟨hi, he, ?_⟩
    intro y hy hxy
    obtain ⟨D, hD⟩ := hG y hy hxy
    exact integrate_negative_derivative hA hlt hB hD
      (hd.mono fun K hK hKi => (hK A B hA hlt hB hKi x hx).2 y hy hxy)

theorem exists_chainVariation : Specs.YeChenExp.CVariation.exists_chainVariation_type := by
  intro n Ω hΩ
  obtain ⟨U, hU⟩ := exists_chainInterpolation Ω hΩ
  obtain ⟨ν, hp, hd⟩ := chain_variation_of_driving hΩ hU
  have hlip := chainMarkedPotential_lipschitz hΩ hU
  refine ⟨U, ν, hU, ⟨hp, chainInverseChart_lipschitz hΩ hU, hlip, hd⟩,
    chainDrivingKernel_weaklyMeasurable ν, chain_variation_endpoints hlip hd, ?_⟩
  filter_upwards [hd] with K hK
  intro A B hA hAB hB hKi y hy hne
  have hzero : 0 ∈ U B := (hU.2.1 B ⟨hA.trans hAB.le, hB⟩).1.2.2.2
  have hP (ξ : T) : Specs.YeChenExp.CChainDef.chainPoissonKernel 0 ξ.val = 1 :=
    chainPoissonKernel_zero ξ
  simpa only [chainChart_zero, hP, one_mul] using
    (hK A B hA hAB hB hKi 0 hzero).2 y hy hne.symm

end YeChenExp
