import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PearsonTail
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_01
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.Semigroups.Stone MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace Real
namespace FourVolumeAnalysis.AN09
open WaveSpec SymmetricSpec FourVolumeAnalysis.AN09.Specs PearsonSpec
universe u v
variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem waveStoneGroup (A : Operator ℂ H H) (h : selfAdjoint A) :
    ∃ U : UnitaryGroup H, StoneSpec.formula A U ∧
      ∀ (t : ℝ) (x : H), U.operators t x = waveEvolutionValue A h t x := by
  obtain ⟨⟨B⟩, hb⟩ := realizationLaws (realResolutionValue A h)
  have he (t : ℝ) : ((spectralGroup B).operators t).toLinearIsometry.toContinuousLinearMap =
      waveEvolutionValue A h t := (hb B).2.1 _ (bounded_exponentialSymbol t)
  exact ⟨spectralGroup B, ⟨_, realResolution_integral A h, he⟩,
    fun t x => DFunLike.congr_fun (he t) x⟩

private theorem traceSum {C : H₀ →L[ℂ] H} (hc : MemSchattenValue 1 C) :
    HasSum (fun j : Index C => singularSeqValue C j) (schattenNormValue 1 C) := by
  have hs : Summable (singularSeqValue C) := by simpa using hc.2.2
  have hp : Function.support (singularSeqValue C) ⊆ {n | 0 < singularSeqValue C n} :=
    fun n hn => lt_of_le_of_ne ((singularSeq_properties C hc.2.1).1 n) (Ne.symm hn)
  apply (hasSum_subtype_iff_of_support_subset hp).mpr
  simpa [schattenNormValue] using hs.hasSum

private theorem sumIntegrable {ι : Type} [Countable ι] {f : ι → ℝ → ℝ}
    (hi : ∀ j, Integrable (f j)) (hp : ∀ j t, 0 ≤ f j t)
    (hs : ∀ t, Summable fun j => f j t)
    (ht : Summable fun j => ∫ t, f j t) :
    Integrable (fun t => ∑' j, f j t) := by
  refine ⟨(AEMeasurable.tsum (fun j => (hi j).aemeasurable)).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (fun t => tsum_nonneg fun j => hp j t))).mpr
  simp_rw [fun t => ENNReal.ofReal_tsum_of_nonneg (fun j => hp j t) (hs t)]
  rw [lintegral_tsum (fun j => (hi j).aemeasurable.ennreal_ofReal)]
  simp_rw [← fun j => ofReal_integral_eq_lintegral_ofReal (hi j)
    (Eventually.of_forall (hp j))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (hp j)) ht]
  exact ENNReal.ofReal_lt_top

private theorem energyBound {C : H₀ →L[ℂ] H} (hc : IsCompactOperator C)
    {a : Index C → H₀} {b : Index C → H} (hb : Orthonormal ℂ b) (z : H₀)
    (he : HasSum (fun j : Index C => ((singularSeqValue C j : ℂ) * ⟪a j, z⟫_ℂ) • b j) (C z))
    (hs : Summable fun j : Index C => singularSeqValue C j * ‖⟪a j, z⟫_ℂ‖ ^ 2) :
    ‖C z‖ ^ 2 ≤ ‖C‖ * ∑' j : Index C, singularSeqValue C j * ‖⟪a j, z⟫_ℂ‖ ^ 2 := by
  let l := fun j : Index C => (singularSeqValue C j : ℂ) * ⟪a j, z⟫_ℂ
  apply le_of_tendsto_of_tendsto (he.norm.pow 2) (hs.hasSum.const_mul ‖C‖)
  filter_upwards [] with s
  change ‖∑ j ∈ s, l j • b j‖ ^ 2 ≤ ‖C‖ * ∑ j ∈ s, _
  rw [@norm_sq_eq_re_inner ℂ, hb.inner_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hl : singularSeqValue C j ≤ ‖C‖ :=
    ((singularSeq_properties C hc).2.1 (Nat.zero_le j.val)).trans_eq (singularSeq_zero C hc)
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, show l j = (singularSeqValue C j : ℂ) * ⟪a j, z⟫_ℂ from rfl, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg j.property.le, mul_pow, sq (singularSeqValue C j),
    ← mul_assoc ‖C‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl j.property.le) (sq_nonneg _)

private theorem integralSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : Continuous f) (a b : ℝ) :
    ‖∫ t in a..b, f t‖ ^ 2 ≤ |b-a| * ∫ t in uIoc a b, ‖f t‖ ^ 2 := by
  rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  let μ : Measure ℝ := volume.restrict (uIoc a b)
  let d := |b-a|
  let I := ∫ t, ‖f t‖ ∂μ
  have hi : Integrable (fun t => ‖f t‖) μ := (hf.norm.intervalIntegrable a b).def'
  have hj : Integrable (fun t => ‖f t‖ ^ 2) μ := ((hf.norm.pow 2).intervalIntegrable a b).def'
  have hm : μ.real univ = d := by
    simp [μ, Measure.real, Real.volume_uIoc, d]
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_uIoc]⟩
  have h := integral_mono (hi.const_mul (2 * I * d))
    ((hj.const_mul (d^2)).add (integrable_const (I^2))) (fun t => by
      dsimp
      nlinarith [sq_nonneg (d * ‖f t‖ - I)])
  simp only [Pi.add_apply] at h
  rw [integral_add (hj.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, hm, smul_eq_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm (μ := μ) f) 2).trans ?_
  by_cases hd : d = 0
  · have he : b = a := sub_eq_zero.mp (abs_eq_zero.mp hd)
    subst b
    simp [μ]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (abs_nonneg (b-a)) (Ne.symm hd))
  change d * I ^ 2 ≤ d * (d * ∫ t, ‖f t‖ ^ 2 ∂μ)
  unfold I at *
  nlinarith

private theorem weightedIntegrals {ι : Type} [Countable ι] {σ : ι → ℝ} {N K : ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hn : HasSum σ N) {f : ι → ℝ → ℝ}
    (hi : ∀ j, Integrable (f j)) (hp : ∀ j t, 0 ≤ f j t)
    (hb : ∀ j, (∫ t, f j t) ≤ K) (s : Set ℝ) :
    HasSum (fun j => σ j * ∫ t in s, f j t)
      (∫ t in s, ∑' j, σ j * f j t) ∧
    (∫ t in s, ∑' j, σ j * f j t) ≤ K * N := by
  have hl (j : ι) : σ j * (∫ t in s, f j t) ≤ K * σ j := by
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral (hi j)
      (Eventually.of_forall (hp j))).trans (hb j)) (hσ j)
  have hs := Summable.of_nonneg_of_le (fun j => mul_nonneg (hσ j)
    (integral_nonneg (μ := volume.restrict s) (hp j))) hl (hn.mul_left K).summable
  have he : HasSum (fun j => σ j * ∫ t in s, f j t) (∫ t in s, ∑' j, σ j * f j t) := by
    simp_rw [← integral_const_mul]
    apply hasSum_integral_of_summable_integral_norm
      (fun j => ((hi j).integrableOn (s := s)).const_mul (σ j))
    simp_rw [fun j t => Real.norm_of_nonneg (mul_nonneg (hσ j) (hp j t)), integral_const_mul]
    exact hs
  exact ⟨he, hasSum_le hl he (hn.mul_left K)⟩

theorem pearsonTail : PearsonSpec.statement.{u,v} := by
  intro H₀ _ _ _ H _ _ _ A₀ A h₀ h J C hd hc
  obtain ⟨a,b,ha,hb,_,_,he⟩ := singularPairs C hc.2.1
  have hn := traceSum hc
  refine ⟨a,b,ha,hb,he,hn,?_⟩
  intro x w hw hp hm hwx
  let y := fun t : ℝ => waveEvolutionValue A₀ h₀ (-t) x
  let σ := fun j : Index C => singularSeqValue C j
  let f := fun (j : Index C) (t : ℝ) => ‖⟪a j, y t⟫_ℂ‖ ^ 2
  let G := fun t : ℝ => ∑' j, σ j * f j t
  have hf (j : Index C) : Integrable (f j) ∧
      (∫ t, f j t) ≤ 2 * π * lpNorm w ∞ volume := by
    simpa only [ha.1 j, one_pow, mul_one] using
      spectralPairing_bound A₀ h₀ x (a j) w hw hp hm hwx
  have hσ (j : Index C) : 0 ≤ σ j := j.property.le
  have hfp (j : Index C) (t : ℝ) : 0 ≤ f j t := sq_nonneg _
  have ht := weightedIntegrals hσ hn (fun j => (hf j).1) hfp (fun j => (hf j).2)
  have ht' (r : ℝ) : tail C a y r = ∫ t in Ioi r, G t := (ht (Ioi r)).1.tsum_eq
  refine ⟨fun r => (ht (Ioi r)).1.summable,
    fun r => (ht' r).trans_le (ht (Ioi r)).2, ?_, ?_⟩
  · change Tendsto (tail C a y) atTop (𝓝 0)
    rw [funext ht']
    exact tendsto_integral_Ioi_zero tendsto_id
  have hs (t : ℝ) : Summable fun j => σ j * f j t := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hσ j) (hfp j t)) ?_
      (hn.mul_right (‖y t‖ ^ 2)).summable
    intro j
    apply mul_le_mul_of_nonneg_left _ (hσ j)
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [ha.1 j, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (a j) (y t)) 2
  have hi : Integrable G := by
    apply sumIntegrable (fun j => (hf j).1.const_mul (σ j))
      (fun j t => mul_nonneg (hσ j) (hfp j t)) hs
    simpa only [Measure.restrict_univ, integral_const_mul] using (ht univ).1.summable
  obtain ⟨V,hV,eV⟩ := waveStoneGroup A₀ h₀
  obtain ⟨U,hU,eU⟩ := waveStoneGroup A h
  obtain ⟨formula,_,cont,_⟩ := (duhamelForIdentification A₀ A h₀ h J C).2 hd V U hV hU x
  let D := DuhamelSpec.orbit V U C x
  have hD : Continuous D := by
    have h' := (continuous_const (y := Complex.I⁻¹)).smul cont
    change Continuous (fun t => Complex.I⁻¹ • Complex.I • D t) at h'
    simpa only [inv_smul_smul₀ Complex.I_ne_zero] using h'
  have bound (t : ℝ) : ‖D t‖ ^ 2 ≤ ‖C‖ * G t := by
    unfold D DuhamelSpec.orbit
    rw [LinearIsometryEquiv.norm_map, eV]
    exact energyBound hc.2.1 hb (y t) (he _) (hs t)
  intro q r u
  have eq := formula (r+u) (q+u)
  change DuhamelSpec.orbit V U J x _ - DuhamelSpec.orbit V U J x _ =
    Complex.I • ∫ t in r+u..q+u, D t at eq
  simp only [DuhamelSpec.orbit, eU, eV] at eq
  dsimp only
  rw [eq, norm_smul, Complex.norm_I, one_mul, mul_assoc, ht']
  have hsq := integralSquare D hD (r+u) (q+u)
  rw [add_sub_add_right_eq_sub] at hsq
  refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  rw [← integral_const_mul]
  refine (integral_mono ((hD.norm.pow 2).intervalIntegrable _ _).def'
    (hi.const_mul ‖C‖).integrableOn bound).trans ?_
  apply setIntegral_mono_set (hi.const_mul ‖C‖).integrableOn
    (Eventually.of_forall fun t => mul_nonneg (norm_nonneg _)
      (tsum_nonneg fun j => mul_nonneg (hσ j) (hfp j t)))
  apply Eventually.of_forall
  intro t ht
  change u + min q r < t
  rw [add_min, add_comm u q, add_comm u r, min_comm]
  exact ht.1

end FourVolumeAnalysis.AN09
