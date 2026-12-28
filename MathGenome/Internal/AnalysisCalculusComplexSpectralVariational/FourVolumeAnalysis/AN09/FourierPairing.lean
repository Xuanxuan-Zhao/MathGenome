import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.FourierPairing
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WaveDefs
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CyclicPvm
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace FourVolumeAnalysis.AN09
open BorelNormSpectrum
open private simpleEmbedding simpleDense from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CyclicPvm
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem densityApproximation : FourierSpec.densityApproximation.{u} := by
  intro H _ _ _ A ha x hx E
  let μ := E.diagonalMeasure x
  have hac : μ ≪ volume := ((acSpace_characterization A ha).2 x).mp hx
  let w := fun r => (μ.rnDeriv volume r).toReal
  have hw : Measurable w := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hp (r) : 0 ≤ w r := ENNReal.toReal_nonneg
  have he : μ = volume.withDensity (fun r => ENNReal.ofReal (w r)) := by
    refine (Measure.withDensity_rnDeriv_eq μ volume hac).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top μ volume] with r hr
    exact (ENNReal.ofReal_toReal hr.ne).symm
  refine ⟨w, hw, hp, he, Measure.integrable_toReal_rnDeriv, ?_, ?_⟩
  · have hh := integral_toReal_rnDeriv_mul hac (f := fun _ => 1)
    simpa [w, μ, Measure.real, ENNReal.toReal_ofReal (sq_nonneg _)] using hh
  intro B
  have hB (n) : MeasurableSet (B n) := measurableSet_le hw measurable_const
  constructor
  · let f := fun n => (B n).indicator (fun _ => (1 : ℂ))
    have ht := boundedStrong E f (fun n => measurable_const.indicator (hB n))
      ⟨1, fun n r => by by_cases h : r ∈ B n <;> simp [f, h]⟩
      (Set.univ.indicator (fun _ => (1 : ℂ)))
      (bounded_indicator _ MeasurableSet.univ (bounded_const 1))
      ⟨∅, MeasurableSet.empty, E.map_empty, fun r _ => by
        obtain ⟨N,hN⟩ := exists_nat_ge (w r)
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        have hr : r ∈ B n := hN.trans (Nat.cast_le.mpr hn)
        simp [f, hr]⟩ x
    simp only [f, integral_indicator_one E _ (hB _), integral_indicator_one E _ MeasurableSet.univ,
      E.univ, one_apply_eq_self] at ht
    exact ht
  intro n
  have hr : E.diagonalMeasure (E (B n) x) = μ.restrict (B n) := by
    ext1 s hs
    rw [Measure.restrict_apply hs, E.diagonalMeasure_apply _ _ hs,
      show μ = E.diagonalMeasure x from rfl, E.diagonalMeasure_apply _ _ (hs.inter (hB n)),
      ← E.inter s _ hs (hB n)]
    rfl
  refine ⟨((acSpace_characterization A ha).2 _).mpr ?_, ?_, ?_⟩
  · rw [hr]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hac
  · apply memLp_top_of_bound (hw.indicator (hB n)).aestronglyMeasurable (n : ℝ)
    filter_upwards with r
    by_cases h : r ∈ B n
    · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (hp r)]
      exact h
    · simp [h]
  · rw [hr, he, restrict_withDensity (hB n), ← withDensity_indicator (hB n)]
    congr 1
    funext r
    by_cases h : r ∈ B n <;> simp [h]

private lemma sqNorm {μ : Measure ℝ} (g : Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ s, ‖g s‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  simp only [inner_self_eq_norm_sq]

private lemma cyclicBounded (E : ProjectionValuedMeasure ℝ H) (x : H) :
    ∃ U : Lp ℂ 2 (E.diagonalMeasure x) →ₗᵢ[ℂ] H,
      ∀ f : ℝ → ℂ, Spec.IsBoundedMeasurable f →
      ∀ hf : MemLp f 2 (E.diagonalMeasure x), U (hf.toLp f) = E.spectralIntegral f x := by
  let μ := E.diagonalMeasure x
  obtain ⟨V,hV,_⟩ := cyclicPvm E x
  let U := (Submodule.subtypeₗᵢ _).comp V.toLinearIsometry
  refine ⟨U, ?_⟩
  intro f hf hm
  let g := hm.toLp f
  let y := E.spectralIntegral f x
  suffices ∀ z : Lp ℂ 2 μ, ‖U z - y‖ ^ 2 = ‖z - g‖ ^ 2 by
    have h := this g
    simpa [sub_eq_zero] using h
  intro z
  refine (simpleDense μ).induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  have ha : U (simpleEmbedding μ a) = E.spectralIntegral a x := hV a
  rw [ha, show y = E.spectralIntegral f x from rfl, ← sub_apply,
    ← integral_sub E (Spec.IsBoundedMeasurable.simple a) hf,
    E.spectralIntegral_norm_sq_integral _ (bounded_sub (Spec.IsBoundedMeasurable.simple a) hf),
    sqNorm]
  apply integral_congr_ae
  have he : simpleEmbedding μ a =ᵐ[μ] a := (a.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (simpleEmbedding μ a) g, he, hm.coeFn_toLp] with r hr hs ht
  simp only [hr, Pi.sub_apply, hs, g, ht]

private lemma normIntegral (E : ProjectionValuedMeasure ℝ H) (x : H)
    (h : Lp ℂ 2 (E.diagonalMeasure x)) :
    (∫ r, ‖h r‖ ∂E.diagonalMeasure x) ≤ ‖x‖ * ‖h‖ := by
  let μ := E.diagonalMeasure x
  have hh : MemLp (fun r => ‖h r‖) (ENNReal.ofReal 2) μ := by
    simpa using (Lp.memLp h).norm
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ (fun _ => zero_le_one : ∀ _ : ℝ, (0 : ℝ) ≤ 1))
    (ae_of_all μ (fun r => norm_nonneg (h r)))
    (memLp_const (1 : ℝ)) hh
  have hx : μ.real Set.univ = ‖x‖ ^ 2 := by
    simp [μ, Measure.real]
  simp only [one_mul, one_pow, MeasureTheory.integral_const, smul_eq_mul, mul_one, hx,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _), Real.rpow_two] at hb
  rw [← sqNorm h, Real.sqrt_sq (norm_nonneg _)] at hb
  exact hb

private lemma weight {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Measurable w) (hp : ∀ r, 0 ≤ w r)
    (he : μ = volume.withDensity (fun r => ENNReal.ofReal (w r)))
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (f : ℝ → K) :
    (Integrable f μ → Integrable (fun r => w r • f r)) ∧
    (∫ r, f r ∂μ) = ∫ r, w r • f r := by
  rw [he]
  have ht : ∀ᵐ r ∂volume, ENNReal.ofReal (w r) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal ht,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal ht]
  simp [ENNReal.toReal_ofReal, hp]

theorem orbitPairing : FourierSpec.orbitPairing.{u} := by
  intro H _ _ _ A ha x v w hw hp μ he
  let E := realResolution A ha
  obtain ⟨U, hU⟩ := cyclicBounded E x
  let T := U.toContinuousLinearMap
  let h : Lp ℂ 2 μ := ContinuousLinearMap.adjoint T v
  have hh : ‖h‖ ≤ ‖v‖ := by
    refine ((ContinuousLinearMap.adjoint T).le_opNorm v).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) U.norm_toContinuousLinearMap_le
  refine ⟨h, hh, ?_⟩
  intro g
  have hg : Measurable g := (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable h).measurable).mul (Complex.measurable_ofReal.comp hw)
  have hn (r) : ‖g r‖ = w r * ‖h r‖ := by
    simp [g, Real.norm_of_nonneg (hp r), mul_comm]
  have hi := weight hw hp he (fun r => ‖h r‖)
  simp only [smul_eq_mul, ← hn] at hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hi.1 ((Lp.memLp h).integrable (by norm_num)).norm).mono'
      hg.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)
  · rw [← hi.2]
    exact (normIntegral E x h).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  · intro t
    let f := fun r : ℝ => Complex.exp (Complex.I * ↑(-t) * r)
    have hf : Spec.IsBoundedMeasurable f := waveSymbol_bounded (-t)
    obtain ⟨C,hC⟩ := hf.2
    have hm : MemLp f 2 μ := MemLp.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ hC)
    have hr : ⟪h, hm.toLp f⟫_ℂ = ⟪v, E.spectralIntegral f x⟫_ℂ := by
      rw [← hU f hf hm]
      exact ContinuousLinearMap.adjoint_inner_left T _ v
    change ⟪v, E.spectralIntegral f x⟫_ℂ = ∫ r, f r * g r
    rw [← hr, L2.inner_def]
    calc
      _ = ∫ r, f r * conj (h r) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hm.coeFn_toLp] with r hr'
        rw [hr', RCLike.inner_apply]
      _ = _ := by
        rw [(weight hw hp he (fun r => f r * conj (h r))).2]
        apply integral_congr_ae
        filter_upwards with r
        simp only [Complex.real_smul, g]
        ring
  · intro hb
    let M := lpNorm w ∞ volume
    have hM : 0 ≤ M := lpNorm_nonneg
    have hs := weight hw hp he (fun r => ‖h r‖ ^ 2)
    simp only [smul_eq_mul] at hs
    have hj := (hs.1 ((memLp_two_iff_integrable_sq_norm
      (Lp.memLp h).aestronglyMeasurable).mp (Lp.memLp h))).const_mul M
    have hl : ∀ᵐ r ∂volume, ‖g r‖ ^ 2 ≤ M * (w r * ‖h r‖ ^ 2) := by
      filter_upwards [ae_le_lpNorm_exponent_top hb] with r hr
      rw [Real.norm_of_nonneg (hp r)] at hr
      rw [hn]
      calc
        _ = w r * (w r * ‖h r‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (mul_nonneg (hp r) (sq_nonneg _))
    have hk := hj.mono_nonneg (hg.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun r => sq_nonneg ‖g r‖) hl
    refine ⟨(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hk,
      (integral_mono_ae hk hj hl).trans ?_⟩
    rw [integral_const_mul, ← hs.2, ← sqNorm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hM

end FourVolumeAnalysis.AN09
