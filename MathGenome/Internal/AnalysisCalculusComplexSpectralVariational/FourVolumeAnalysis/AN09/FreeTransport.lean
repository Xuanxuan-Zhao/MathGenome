import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.FreeTransport
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Multiplication
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WaveDefs

noncomputable section
open MeasureTheory Filter ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Models.CoordinateMultiplicationModel
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Semigroups.Stone
open scoped Topology Real FourierTransform SchwartzMap
namespace FourVolumeAnalysis.AN09
open FreeTransportSpec

abbrev freeTransport : operatorType := operatorValue

theorem freeTransportSelfAdjoint : FreeTransportSpec.selfAdjoint := by
  have L := truncationLaws resolution Complex.ofReal Complex.measurable_ofReal
  have hs : star (Complex.ofReal : ℝ → ℂ) = Complex.ofReal := by ext; simp
  refine ⟨L.2.1, ?_⟩
  exact ((L.2.2.2.1).trans (congrArg (PVMSpec.pvmIntegralValue resolution) hs)).symm

private abbrev coord := coordinatePVM (M := ℂ) (volume : Measure ℝ)
private abbrev E := coord.conjugate FT.symm
private abbrev m := Complex.ofReal ∘ freq
private theorem hm : Measurable m := Complex.measurable_ofReal.comp measurable_freq

private theorem diag (f : Space) :
    E.diagonalMeasure f = coord.diagonalMeasure (FT f) := by
  ext B hB
  rw [E.diagonalMeasure_apply f B hB, coord.diagonalMeasure_apply _ B hB]
  change ENNReal.ofReal (‖FT.symm (coord B (FT f))‖ ^ 2) = _
  rw [LinearIsometryEquiv.norm_map]

private theorem conjugation (a : ℝ → ℂ)
    (ha : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable a) (f : Space) :
    FT (E.spectralIntegral a f) = coord.spectralIntegral a (FT f) := by
  obtain ⟨⟨C⟩, hc⟩ := realizationLaws coord
  rw [← ((realizationLaws E).2 (C.conjugate FT.symm)).2.1 a ha, ← (hc C).2.1 a ha]
  exact FT.apply_symm_apply _

private theorem same (h : FreeTransportSpec.selfAdjoint) (B : Set ℝ) (hB : MeasurableSet B) :
    realResolution freeTransport h B = resolution B := by
  obtain ⟨hn, h₁⟩ := stoneRealResolution freeTransport _ (realResolution_integral freeTransport h)
  obtain ⟨_, h₂⟩ := stoneRealResolution freeTransport resolution rfl
  have he : Complex.ofReal ⁻¹' (Complex.re ⁻¹' B) = B := by ext; simp
  simpa only [he] using (h₁ _ (Complex.measurable_re hB)).trans (h₂ _ (Complex.measurable_re hB)).symm

private theorem sameIntegral (h : FreeTransportSpec.selfAdjoint) (t : ℝ) :
    waveEvolution freeTransport h t =
      resolution.spectralIntegral (fun r => Complex.exp (Complex.I * t * r)) := by
  obtain ⟨⟨a, ha⟩, hl⟩ := (boundedIntegral resolution).2 _ (waveSymbol_bounded t)
  have hr := ((boundedIntegral (realResolution freeTransport h)).2 _ (waveSymbol_bounded t)).2 a ha
  refine tendsto_nhds_unique (hr.congr ?_) (hl a ha)
  intro n
  apply Finset.sum_congr rfl
  intro z _
  rw [same h _ ((a n).measurable (measurableSet_singleton z))]

theorem freeTransportMultiplier : multiplier := by
  have he : operatorValue = pvmIntegral E m :=
    ((pvmImageLaws E freq measurable_freq).2.2.1 _ Complex.measurable_ofReal).1
  unfold FreeTransportSpec.multiplier
  rw [he]
  have L := truncationLaws E m hm
  have R := truncationLaws coord m hm
  have M := multiplicationIntegralAction volume m hm
  have hd (f : Space) : f ∈ (pvmIntegral E m).domain ↔
      FT f ∈ (pvmIntegral coord m).domain := by
    rw [L.1, R.1, diag]
  refine ⟨fun f => (hd f).trans (M.1 _), ?_⟩
  intro f
  let g : (pvmIntegral coord m).domain := ⟨FT f.val, (hd _).mp f.property⟩
  have ht := (FT.continuous.tendsto _).comp (L.2.2.2.2.1 f)
  have heq := tendsto_nhds_unique (ht.congr ( fun n =>
    conjugation _ (boundedMeasurable_truncation hm n) f.val)) (R.2.2.2.2.1 g)
  rw [heq]
  exact M.2 g

private theorem scaleDensity (w : ℝ → ℝ) :
    ((volume.withDensity fun x => ENNReal.ofReal (w x)).map freq) =
    volume.withDensity (fun r => ENNReal.ofReal ((2 * π)⁻¹ * w (r / (2 * π)))) := by
  have hp : 0 < 2 * π := by positivity
  have emb := measurable_freq.measurableEmbedding (show Function.Injective freq from
    fun _ _ h => mul_left_cancel₀ hp.ne' h)
  let v := fun r => ENNReal.ofReal (w (r / (2 * π)))
  have hm : (volume.map freq) = ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure ℝ) := by
    unfold freq
    simpa only [freq, smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hp)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hp.ne'
  trans (volume.map freq).withDensity v
  · ext B hB
    rw [Measure.map_apply measurable_freq hB, withDensity_apply _ (measurable_freq hB),
      withDensity_apply _ hB, Measure.restrict_map measurable_freq hB, emb.lintegral_map]
    simp only [v, freq, mul_div_cancel_left₀ _ hp.ne']
  · rw [hm, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext r
    exact (ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)).symm

theorem freeTransportDensity : density := by
  intro h f
  have he : (realResolution freeTransport h).diagonalMeasure f = resolution.diagonalMeasure f := by
    ext B hB
    rw [ProjectionValuedMeasure.diagonalMeasure_apply _ f B hB,
      resolution.diagonalMeasure_apply f B hB, same h B hB]
  refine he.trans ?_
  rw [resolution, (pvmImageLaws E freq measurable_freq).1, diag, multiplicationDiagonalDensity]
  exact scaleDensity (fun x => ‖FT f x‖ ^ 2)

theorem freeTransportPureAC : pureAC := by
  intro h
  apply top_unique
  intro f _
  apply (acSpace_characterization freeTransport h).2 f |>.mpr
  rw [freeTransportDensity h f]
  exact withDensity_absolutelyContinuous _ _

private theorem evolutionFT (h : FreeTransportSpec.selfAdjoint) (t : ℝ) (f : Space) :
    ⇑(FT (waveEvolution freeTransport h (-t) f)) =ᵐ[volume]
      fun r => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * freq r) * FT f r := by
  let a := fun r : ℝ => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * r)
  have ha : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (a ∘ freq) :=
    ⟨(waveSymbol_bounded (-t)).1.comp measurable_freq, 1, fun r => by
      simp [a, Complex.norm_exp]⟩
  obtain ⟨⟨C⟩, hc⟩ := realizationLaws coord
  rw [sameIntegral h, resolution, (pvmImageLaws E freq measurable_freq).2.1 _ (waveSymbol_bounded _),
    conjugation _ ha, ← (hc C).2.1 _ ha]
  exact bounded_integral_representative volume C _ ha (FT f)

private theorem shiftFourier (t : ℝ) (f : 𝓢(ℝ, ℂ)) (r : ℝ) :
    𝓕 (f.compSubConstCLM ℂ t) r =
      Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * freq r) * 𝓕 f r := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun v : ℝ =>
    Complex.exp (↑(-2 * π * v * r) * Complex.I) • f.compSubConstCLM ℂ t v) t]
  apply integral_congr_ae
  filter_upwards with x
  simp only [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, smul_eq_mul,
    ← mul_assoc, ← Complex.exp_add, freq, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_add]
  congr 2
  ring

private theorem FT_schwartz (u : 𝓢(ℝ, ℂ)) :
    ⇑(FT (u.toLp 2)) =ᵐ[volume] ⇑(𝓕 u : 𝓢(ℝ, ℂ)) := by
  have he : FT (u.toLp 2) = (𝓕 u).toLp 2 := SchwartzMap.toLp_fourier_eq u
  rw [he]
  exact (𝓕 u).coeFn_toLp 2

theorem freeTransportTranslation : FreeTransportSpec.translation := by
  intro h t f
  have ht := measurePreserving_sub_right (volume : Measure ℝ) t
  let T : Space →ₗᵢ[ℂ] Space := Lp.compMeasurePreservingₗᵢ ℂ _ ht
  have he : ⇑(waveEvolution freeTransport h (-t)) = ⇑T := by
    apply (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume)
      (p := 2) ENNReal.ofNat_ne_top).equalizer (ContinuousLinearMap.continuous _) T.continuous
    funext u
    change waveEvolution freeTransport h (-t) (u.toLp 2) = T (u.toLp 2)
    trans (u.compSubConstCLM ℂ t).toLp 2
    · apply FT.injective
      apply Lp.ext
      refine (evolutionFT h t _).trans ?_
      filter_upwards [FT_schwartz u, FT_schwartz (u.compSubConstCLM ℂ t)] with r hr hr'
      rw [hr, hr', shiftFourier]
    · apply Lp.ext
      exact ((u.compSubConstCLM ℂ t).coeFn_toLp 2).trans
        ((ht.quasiMeasurePreserving.ae_eq_comp (u.coeFn_toLp 2).symm).trans
          (Lp.coeFn_compMeasurePreserving _ ht).symm)
  change ⇑(waveEvolution freeTransport h (-t) f) =ᵐ[volume] _
  rw [he]
  exact Lp.coeFn_compMeasurePreserving _ ht

private theorem reversed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : UnitaryGroup H) (x y : H) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (U.operators (-t) x - x)) (𝓝[>] 0) (𝓝 y) ↔
      HasDerivative U x (-y) := by
  change Tendsto (fun t => differenceQuotient U.reverse t x) _ _ ↔ _
  rw [← U.reverse.has_positive_limit_iff, ← U.reverse.hasDerivative_iff_positive_limit]
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr ht
  constructor
  · intro h
    have hl := (Tendsto.comp (show Tendsto _ _ _ from h) hn).neg
    simpa only [Function.comp_def, differenceQuotient, UnitaryGroup.reverse,
      neg_neg, Complex.ofReal_neg, inv_neg, neg_smul, HasDerivative] using hl
  · intro h
    have hl := (Tendsto.comp (show Tendsto _ _ _ from h) hn).neg
    simpa only [Function.comp_def, differenceQuotient, UnitaryGroup.reverse,
      neg_neg, Complex.ofReal_neg, inv_neg, neg_smul, HasDerivative] using hl

theorem freeTransportGenerator : FreeTransportSpec.generator := by
  intro h f g
  obtain ⟨⟨C⟩, hc⟩ := realizationLaws resolution
  have hd := spectral_derivative Space freeTransport (spectralGroup C) h
    ⟨resolution, C, (hc C).2.2 Complex.ofReal Complex.measurable_ofReal, fun _ => rfl⟩
  have hu (t : ℝ) : WaveSpec.waveEvolutionValue operatorValue h t f =
      (spectralGroup C).operators t f := by
    change waveEvolution freeTransport h t f = _
    rw [sameIntegral h, ← (hc C).2.1 _ (waveSymbol_bounded t)]
    rfl
  simp_rw [hu]
  rw [reversed, hd, LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  simp only [LinearPMap.smul_apply, neg_smul, neg_eq_iff_eq_neg]
  rfl

end FourVolumeAnalysis.AN09
