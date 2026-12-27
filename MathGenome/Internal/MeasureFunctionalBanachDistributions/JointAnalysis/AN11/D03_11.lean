import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SmoothIntegerProduct
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SmoothIntegerComposition
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeakDerivativeLimit
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory P102.U4 TopologicalSpace Filter
open scoped ENNReal NNReal Topology ContDiff
namespace JointAnalysis.AN11
open private mollifyBound derivativeBound smoothAt from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_10
namespace Approx
variable {d m k l : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "Ω" => (⊤ : Opens (Space d))

local notation "W" => Sobolev 𝕜 Ω m p

lemma scalar (u : W) (ε : ℝ) :
    ∃ v : W, (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume] smoothAt u ε ∧
      ‖v‖ₑ ≤ ‖u‖ₑ := by
  have hf : ContDiff ℝ ∞ (smoothAt u ε) := localConvolution_contDiff _ _
  obtain ⟨v,hv⟩ := SmoothProduct.build (m := m) (p := p) hf
    fun i => (derivativeBound u ε i).1
  refine ⟨v,hv,?_⟩
  rw [SmoothProduct.normEq v hf hv, ← ofReal_norm, P102.U4.sobolev_norm,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine Finset.sum_le_sum fun i _ => (derivativeBound u ε i).2.trans ?_
  rw [ofReal_norm, Lp.enorm_def]
  simp

lemma conv (u : W) (hp : p ≠ ⊤) :
    Tendsto (fun ε => eLpNorm (smoothAt u ε - ⇑(sobolevUnderlying u)) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  localConvolution_lp_tendsto hp _ (sobolevMollifierKernel_conditions d 𝕜) (sobolevUnderlying u)

lemma prodConv (u v : W) (hp : p ≠ ⊤)
    (hu : MemLp (sobolevUnderlying u : Space d → 𝕜) ⊤ volume)
    (hv : MemLp (sobolevUnderlying v : Space d → 𝕜) ⊤ volume) :
    Tendsto (fun ε => eLpNorm (smoothAt u ε * smoothAt v ε -
      ⇑(sobolevUnderlying u) * ⇑(sobolevUnderlying v)) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (ENNReal.Tendsto.const_mul (conv v hp) (.inr hu.ne)).add
    (ENNReal.Tendsto.const_mul (conv u hp) (.inr hv.ne))
  simp only [mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun ε => ?_
  let a : Space d → 𝕜 := sobolevUnderlying u
  let b : Space d → 𝕜 := sobolevUnderlying v
  have eq : smoothAt u ε * smoothAt v ε - a*b =
      smoothAt u ε * (smoothAt v ε - b) + b * (smoothAt u ε - a) := by ring
  rw [eq]
  refine (eLpNorm_add_le Fact.out).trans (add_le_add ?_ ?_)
  · have hf := mollifyBound le_top (sobolevUnderlying u) hu ε
    exact (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hf.1.aestronglyMeasurable
      (f := smoothAt v ε - b)).trans (mul_le_mul_left hf.2 _)
  · exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hv.aestronglyMeasurable
      (f := smoothAt u ε - a)

lemma lower {a : ℕ → ℝ} {B : ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, a n ≤ B) :
    liminf a atTop ≤ B :=
  liminf_le_of_frequently_le (Eventually.of_forall hb).frequently
    ⟨0, eventually_map.mpr (Eventually.of_forall ha)⟩

lemma closedScalar (hp : 1 < p) (hfin : p ≠ ⊤)
    {f : Space d → 𝕜} (hf : MemLp f p volume) {g : ℝ → Space d → 𝕜}
    (ht : Tendsto (fun ε => eLpNorm (g ε - f) p volume) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∀ ε, ∃ v : W, (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume] g ε ∧ ‖v‖ₑ ≤ B) :
    ∃ v : W, (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume] f ∧ ‖v‖ₑ ≤ B := by
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  choose v hv hb using fun n => h (s n)
  have hf' : MemLp f p (volume.restrict (Ω : Set (Space d))) := by simpa
  let w : DomainLp 𝕜 Ω p := hf'.toLp f
  have hw : (w : Space d → 𝕜) =ᵐ[volume] f := by simpa [w] using hf'.coeFn_toLp
  have ht' : Tendsto (fun n => sobolevUnderlying (v n)) atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht'' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.comp hs)
    rw [ENNReal.toReal_zero] at ht''
    apply ht''.congr'
    exact Eventually.of_forall fun n => by
      dsimp only [Function.comp_apply]
      rw [wholeLp_norm_sub]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((hv n).sub hw).symm)
  have hb' (n) : ‖v n‖ ≤ B.toReal := by simpa using ENNReal.toReal_mono hB (hb n)
  obtain ⟨z,hz,hle⟩ := scalarDerivativeLimit hp hfin v w ht' ⟨_,hb'⟩
  refine ⟨z,by rw [hz]; exact hw,?_⟩
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (hle.trans (lower (fun _ => norm_nonneg _) hb'))).trans
    ENNReal.ofReal_toReal_le

end Approx
open Approx

theorem integerProduct : Expected.integerProduct := by
  intro d m hm P hP
  obtain ⟨C,hC,h⟩ := smoothIntegerProduct d m hm P hP
  refine ⟨C,hC,?_⟩
  intro 𝕜 _ _ u v hu hv
  have hvp : MemLp (sobolevUnderlying v : Space d → 𝕜) (ENNReal.ofReal P) volume := by
    simpa using Lp.memLp (sobolevUnderlying v)
  refine closedScalar (ENNReal.one_lt_ofReal.mpr hP) ENNReal.ofReal_ne_top (hu.mul hvp)
    (prodConv u v ENNReal.ofReal_ne_top hu hv) ?_ ?_
  · have := hu.ne
    have := hv.ne
    finiteness
  intro ε
  obtain ⟨a,ha,ha'⟩ := scalar u ε
  obtain ⟨b,hb,hb'⟩ := scalar v ε
  have hu' := mollifyBound le_top (sobolevUnderlying u) hu ε
  have hv' := mollifyBound le_top (sobolevUnderlying v) hv ε
  obtain ⟨w,hw,hw'⟩ := h a b _ _ (localConvolution_contDiff _ _) (localConvolution_contDiff _ _)
    ha hb hu'.1 hv'.1
  refine ⟨w,hw,hw'.trans ?_⟩
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' hu'.2 hb') (mul_le_mul' hv'.2 ha'))

namespace Approx
open JointAnalysis.AN11.Composition
variable {d m k l : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "Ω" => (⊤ : Opens (Space d))

def regD (u : VS d k m p) (α : SobolevIndex d m) (ε : ℝ) (x : Space d) : Space k :=
  WithLp.toLp 2 fun i =>
    localConvolution (regularDistribution ⊤ (sobolevDerivative (u i) α))
      (sobolevMollifierKernel d ℝ ε) x

lemma smoothD (u : VS d k m p) (α : SobolevIndex d m) (ε : ℝ) :
    ContDiff ℝ ∞ (regD u α ε) :=
  (contDiff_piLp 2).mpr fun _ => localConvolution_contDiff _ _

lemma memD (u : VS d k m p) (α : SobolevIndex d m) :
    MemLp (vectorDerivative u α) p volume := by simpa using vectorDerivative_memLp u α

lemma boundD (u : VS d k m p) (α : SobolevIndex d m) (ε : ℝ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hu : MemLp (vectorDerivative u α) q volume) :
    eLpNorm (regD u α ε) q volume ≤ eLpNorm (vectorDerivative u α) q volume := by
  let K := sobolevMollifierKernel d ℝ ε
  let f := vectorDerivative u α
  have hn : MemLp (fun x => ‖f x‖) p (volume.restrict (Ω : Set (Space d))) :=
    (vectorDerivative_memLp u α).norm
  let a : DomainLp ℝ Ω p := hn.toLp _
  have ha : (a : Space d → ℝ) =ᵐ[volume] fun x => ‖f x‖ := by
    simpa [a] using hn.coeFn_toLp
  have hq' : MemLp (a : Space d → ℝ) q volume := hu.norm.ae_eq ha.symm
  have h := (mollifyBound hq a hq' ε).2
  rw [localConvolution_regular_whole (hq'.locallyIntegrable hq),
    P102.U2.Young.integralConvolution_congr volume EventuallyEq.rfl ha,
    eLpNorm_congr_ae ha, eLpNorm_norm f hu.aestronglyMeasurable] at h
  refine le_trans (eLpNorm_mono (smoothD u α ε).continuous.aestronglyMeasurable ?_) h
  intro x
  have hi : Integrable (fun y => K (x-y) • f y) volume :=
    (hu.locallyIntegrable hq).integrable_smul_left_of_hasCompactSupport
      (K.continuous.comp (Homeomorph.subLeft x).continuous)
      (K.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x))
  have he : regD u α ε x = ∫ y, K (x-y) • f y := by
    ext i
    change localConvolution (regularDistribution ⊤ (sobolevDerivative (u i) α)) K x =
      (PiLp.proj 2 (fun _ : Fin k => ℝ) i : Space k →L[ℝ] ℝ) _
    have ht : MemLp (sobolevDerivative (u i) α : Space d → ℝ) p volume := by
      simpa using Lp.memLp (sobolevDerivative (u i) α)
    rw [localConvolution_regular_whole (ht.locallyIntegrable Fact.out),
      ← ContinuousLinearMap.integral_comp_comm _ hi]
    rfl
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  change _ ≤ ‖∫ y, K (x-y) * ‖f y‖‖
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
    (le_abs_self _)
  have hk : 0 ≤ K (x-y) := (sobolevMollifierBump d ε).nonneg_normed _
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]

abbrev regV (u : VS d k m p) := regD u (zeroSobolevIndex d m)

lemma graphV (u : VS d k m p) (ε : ℝ) :
    ∃ v : VS d k m p, regV u ε =ᵐ[volume] vectorUnderlying v ∧
      vectorSobolevNorm v ≤ vectorSobolevNorm u := by
  choose v hv _ using fun i => scalar (u i) ε
  have he (α : SobolevIndex d m) : vectorDerivative v α =ᵐ[volume] regD u α ε := by
    have hi (i : Fin k) : (sobolevDerivative (v i) α : Space d → ℝ) =ᵐ[volume]
        localConvolution (regularDistribution ⊤ (sobolevDerivative (u i) α))
          (sobolevMollifierKernel d ℝ ε) := by
      have h := SmoothProduct.deriv (v i) (localConvolution_contDiff _ _) (hv i) α
      rwa [wholeSpace_weakMollification m p (u i) _ α] at h
    filter_upwards [ae_all_iff.mpr hi] with x hx
    ext i
    exact hx i
  refine ⟨v,(he _).symm,?_⟩
  simp only [vectorSobolevNorm, Expected.vectorSobolevNormValue, Opens.coe_top,
    Measure.restrict_univ]
  refine Finset.sum_le_sum fun α _ => ENNReal.toReal_mono (memD u α).ne ?_
  exact (eLpNorm_congr_ae (he α)).le.trans (boundD u α ε Fact.out (memD u α))

lemma tendV (u : VS d k m p) (hp : p ≠ ⊤) :
    Tendsto (fun ε => eLpNorm (regV u ε - vectorUnderlying u) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => conv (u i) hp)
  simp only [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun ε => ?_
  let g := fun i => smoothAt (u i) ε - ⇑(sobolevUnderlying (u i))
  have hm : AEStronglyMeasurable (regV u ε - vectorUnderlying u) volume :=
    (smoothD u _ ε).continuous.aestronglyMeasurable.sub (memD u _).aestronglyMeasurable
  refine (eLpNorm_mono_real (g := ∑ i, fun x => ‖g i x‖) hm (fun x => ?_)).trans
    ((eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun i _ => ?_))
  · rw [Finset.sum_apply]
    exact vnorm ((regV u ε - vectorUnderlying u) x)
  · have hi : MemLp (sobolevUnderlying (u i) : Space d → ℝ) p volume := by
      simpa using Lp.memLp (sobolevUnderlying (u i))
    exact (eLpNorm_norm (g i) (((show ContDiff ℝ ∞ (smoothAt (u i) ε) from localConvolution_contDiff _ _).continuous.aestronglyMeasurable).sub
      hi.aestronglyMeasurable)).le

lemma rangeV (u : VS d k m p) {R : ℝ}
    (hb : vectorEssSup ⊤ (vectorUnderlying u) ≤ ENNReal.ofReal R) (ε : ℝ) :
    vectorEssSup ⊤ (regV u ε) ≤ ENNReal.ofReal R := by
  have hm := (memD u (zeroSobolevIndex d m)).aestronglyMeasurable
  have hu : eLpNorm (vectorUnderlying u) ⊤ volume ≤ ENNReal.ofReal R := by
    rw [eLpNorm_exponent_top hm]
    simpa [vectorEssSup, Expected.vectorEssSupValue] using hb
  have h := (boundD u (zeroSobolevIndex d m) ε le_top
    (hu.trans_lt ENNReal.ofReal_lt_top)).trans hu
  rw [eLpNorm_exponent_top (smoothD u _ ε).continuous.aestronglyMeasurable] at h
  simpa [vectorEssSup, Expected.vectorEssSupValue, regV] using h

lemma closedVector (hp : 1 < p) (hfin : p ≠ ⊤)
    {f : Space d → Space l} (hf : MemLp f p volume) {g : ℝ → Space d → Space l}
    (ht : Tendsto (fun ε => eLpNorm (g ε - f) p volume) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {B : ℝ}
    (h : ∀ ε, ∃ v : VS d l m p, g ε =ᵐ[volume] vectorUnderlying v ∧ vectorSobolevNorm v ≤ B) :
    ∃ v : VS d l m p, f =ᵐ[volume] vectorUnderlying v ∧ vectorSobolevNorm v ≤ B := by
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  choose v hv hb using fun n => h (s n)
  have hf' : MemLp f p (volume.restrict (Ω : Set (Space d))) := by simpa
  let w := hf'.toLp f
  have hw : (w : Space d → Space l) =ᵐ[volume] f := by simpa [w] using hf'.coeFn_toLp
  have ht' : Tendsto (fun n => eLpNorm (vectorUnderlying (v n) - ⇑w) p
      (volume.restrict (Ω : Set (Space d)))) atTop (𝓝 0) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    apply (ht.comp hs).congr'
    exact Eventually.of_forall fun n => eLpNorm_congr_ae ((hv n).sub hw.symm)
  obtain ⟨z,hz,hle⟩ := vectorDerivativeLimit hp hfin v w ht' ⟨_,hb⟩
  simp only [Opens.coe_top, Measure.restrict_univ] at hz
  exact ⟨z,(hz.trans hw).symm,hle.trans
    (lower (fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hb)⟩

lemma aeRange (u : VS d k m p) {R : ℝ} (hR : 0 ≤ R)
    (hb : vectorEssSup ⊤ (vectorUnderlying u) ≤ ENNReal.ofReal R) :
    ∀ᵐ x ∂volume, ‖vectorUnderlying u x‖ ≤ R := by
  have he : eLpNormEssSup (vectorUnderlying u) volume ≤ ENNReal.ofReal R := by
    simpa [vectorEssSup, Expected.vectorEssSupValue] using hb
  filter_upwards [ae_le_eLpNormEssSup (f := vectorUnderlying u) (μ := volume)] with x hx
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [ofReal_norm]
  exact hx.trans he

lemma compConv (hm : 1 ≤ m) (hp : p ≠ ⊤) {R : ℝ} (hR : 0 < R)
    {F : Space k → Space l} (hF : ContDiff ℝ m F)
    (u : VS d k m p) (hb : vectorEssSup ⊤ (vectorUnderlying u) ≤ ENNReal.ofReal R) :
    Tendsto (fun ε => eLpNorm (F ∘ regV u ε - F ∘ vectorUnderlying u) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (tendV u hp)
    (Or.inr (ENNReal.ofReal_ne_top (r := M F R 1)))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) fun ε => ?_
  have hs := (smoothD u (zeroSobolevIndex d m) ε).continuous
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hF.continuous.comp hs).aestronglyMeasurable.sub
      (hF.continuous.comp_aestronglyMeasurable (memD u _).aestronglyMeasurable)) ?_ p
  filter_upwards [aeRange u hR.le hb] with x hx
  have h1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast hm)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (C := M F R 1) (fun y _ => h1.differentiable one_ne_zero y)
    (fun y hy => by
      rw [← norm_iteratedFDeriv_one]
      exact M_le hF hm (R := R) (by simpa using hy))
    (convex_closedBall (0 : Space k) R)
    (show vectorUnderlying u x ∈ Metric.closedBall 0 R by simpa using hx)
    (show regV u ε x ∈ Metric.closedBall 0 R by simpa using range_bound hs hR (rangeV u hb ε) x)

lemma zeroD (α : SobolevIndex d m) :
    vectorDerivative (0 : VS d l m p) α =ᵐ[volume] 0 := by
  have hi (i : Fin l) : (sobolevDerivative ((0 : VS d l m p) i) α : Space d → ℝ)
      =ᵐ[volume] 0 := by
    have h := Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (Space d)))
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    exact h
  filter_upwards [ae_all_iff.mpr hi] with x hx
  ext i
  exact hx i

lemma normZero : vectorSobolevNorm (0 : VS d l m p) = 0 := by
  simp only [vectorSobolevNorm, Expected.vectorSobolevNormValue, Opens.coe_top,
    Measure.restrict_univ]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [eLpNorm_congr_ae (zeroD α)]
  simp

end Approx
open JointAnalysis.AN11.Composition

theorem integerComposition : Expected.integerComposition := by
  intro d k l m hm P hp
  obtain ⟨C,hC,h⟩ := smoothIntegerComposition d k l m hm P hp
  refine ⟨C,hC,?_⟩
  intro _ R hR F hF h0 u hb
  change ∃ v : VS d l m (ENNReal.ofReal P), F ∘ vectorUnderlying u =ᵐ[volume]
    vectorUnderlying v ∧ vectorSobolevNorm v ≤ C * cost m F R * vectorSobolevNorm u
  rcases hR.eq_or_lt with rfl | hR
  · refine ⟨0,?_,?_⟩
    · refine EventuallyEq.trans ?_ (zeroD (zeroSobolevIndex d m)).symm
      filter_upwards [aeRange u le_rfl hb] with x hx
      change F (vectorUnderlying u x) = 0
      rw [norm_le_zero_iff.mp hx,h0]
    · rw [normZero]
      exact mul_nonneg (mul_nonneg hC.le
        (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg))
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hu : MemLp (vectorUnderlying u) (ENNReal.ofReal P) volume := memD u _
  have hf : MemLp (F ∘ vectorUnderlying u) (ENNReal.ofReal P) volume :=
    hu.of_le_mul (hF.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      ((aeRange u hR.le hb).mono fun _ hx => zero_bound hm hF h0 hR hx)
  refine closedVector (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top hf
    (compConv hm ENNReal.ofReal_ne_top hR hF u hb) ?_
  intro ε
  obtain ⟨a,ha,ha'⟩ := graphV u ε
  obtain ⟨v,hv,hv'⟩ := h R hR F hF h0 a (regV u ε) (smoothD u _ ε) ha (rangeV u hb ε)
  exact ⟨v,hv,hv'.trans (mul_le_mul_of_nonneg_left ha' (mul_nonneg hC.le (cost_nonneg m F hR)))⟩

end JointAnalysis.AN11
