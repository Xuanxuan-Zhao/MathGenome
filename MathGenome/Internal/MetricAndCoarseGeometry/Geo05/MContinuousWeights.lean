import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MContinuousWeights
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCoefficients

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Geo05.MContinuousWeights

open _root_.Specs.Geo05.MContinuousWeights

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]

private theorem integral_tendsto_of_continuous {ms : ℕ → ProbabilityMeasure Z}
    {m : ProbabilityMeasure Z} (hm : Tendsto ms atTop (𝓝 m))
    {g : Z → ℝ} (hg : Continuous g) :
    Tendsto (fun j => ∫ x, g x ∂(ms j).toMeasure) atTop (𝓝 (∫ x, g x ∂m.toMeasure)) :=
  (ProbabilityMeasure.continuous_integral_continuousMap (⟨g, hg⟩ : C(Z, ℝ))).continuousAt.tendsto.comp hm

theorem normalizedLaw_toMeasure_of_integral_eq_one (m : ProbabilityMeasure Z)
    (f : C(Z, ℝ)) (hf : ∀ x, 0 < f x) (hm : (∫ x, f x ∂m.toMeasure) = 1) :
    (normalizedLaw m f hf).toMeasure = m.toMeasure.withDensity (fun x => ENNReal.ofReal (f x)) := by
  change m.toMeasure.withDensity (fun x => ENNReal.ofReal (normalizedDensity m f x)) = _
  simp [normalizedDensity, hm]

private theorem integral_normalizedLaw (m : ProbabilityMeasure Z) (f : C(Z, ℝ))
    (hf : ∀ x, 0 < f x) (g : Z → ℝ) :
    (∫ x, g x ∂(normalizedLaw m f hf).toMeasure) =
      (∫ x, f x * g x ∂m.toMeasure) / (∫ x, f x ∂m.toMeasure) := by
  have hm := normalizingMass_pos m f hf
  have hmeas : Measurable (fun x => ENNReal.ofReal (normalizedDensity m f x)) :=
    (f.continuous.div_const (∫ x, f x ∂m.toMeasure)).measurable.ennreal_ofReal
  change (∫ x, g x ∂m.toMeasure.withDensity (fun x => ENNReal.ofReal (normalizedDensity m f x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [div_eq_mul_inv, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (ENNReal.ofReal (f x / (∫ y, f y ∂m.toMeasure))).toReal • g x = _
  rw [ENNReal.toReal_ofReal (div_nonneg (hf x).le hm.le),
    smul_eq_mul, div_mul_eq_mul_div, div_eq_mul_inv]

theorem normalizedLaw_tendsto : normalizedLaw_tendstoType := by
  intro Z _ _ _ _ ms m f hf hm hfint
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp_rw [integral_normalizedLaw _ f hf g]
  exact (integral_tendsto_of_continuous hm (f.continuous.mul g.continuous)).div
    (integral_tendsto_of_continuous hm f.continuous) (by rw [hfint]; exact one_ne_zero)

private theorem coefficientIntegral_tendsto {ms : ℕ → ProbabilityMeasure Z}
    {m : ProbabilityMeasure Z} (hm : Tendsto ms atTop (𝓝 m))
    {qs : ℕ → ProbabilityMeasure (Z × Z)} {q : ProbabilityMeasure (Z × Z)}
    (hq : Tendsto qs atTop (𝓝 q))
    (K N t L : ℝ) (hN : 1 < N) (ht : 0 < t) (ht' : t < 1)
    (hL : 0 ≤ L) (hD : ENNReal.ofReal L < MDistortion.D K N)
    (hqsL : ∀ j, ∀ᵐ z ∂(qs j).toMeasure, dist z.1 z.2 ≤ L)
    (hqL : ∀ᵐ z ∂q.toMeasure, dist z.1 z.2 ≤ L)
    (f : C(Z, ℝ)) (hf : ∀ x, 0 < f x) (hfint : (∫ x, f x ∂m.toMeasure) = 1)
    (coord : Z × Z → Z) (hcoord : Continuous coord) :
    Tendsto (fun j => coefficientIntegral K N t (qs j) (normalizedDensity (ms j) f) coord)
      atTop (𝓝 (coefficientIntegral K N t q f coord)) := by
  let c : ℝ → ℝ := fun r => (MDistortion.tau K N t (min (max 0 r) L)).toReal
  have hc : Continuous c := (MCoefficients.tau_clamped K N t L hN ht ht' hL hD).1
  have hd : Continuous (fun z : Z × Z => dist z.1 z.2) := continuous_fst.dist continuous_snd
  let p : ℝ := -(1 / N)
  let g : Z × Z → ℝ := fun z => c (dist z.1 z.2) * f (coord z) ^ p
  have hfp : Continuous (fun z => f (coord z) ^ p) :=
    (f.continuous.comp hcoord).rpow_const (fun z => .inl (hf (coord z)).ne')
  have hg : Continuous g := (hc.comp hd).mul hfp
  let A : ProbabilityMeasure Z → ℝ := fun ν => ∫ x, f x ∂ν.toMeasure
  have hA (ν : ProbabilityMeasure Z) : 0 < A ν := normalizingMass_pos ν f hf
  have hlimA : Tendsto (fun j => (A (ms j)) ^ p) atTop (𝓝 (1 : ℝ)) := by
    have ha : Tendsto (A ∘ ms) atTop (𝓝 (1 : ℝ)) := by
      rw [← hfint]
      exact integral_tendsto_of_continuous hm f.continuous
    simpa only [Real.one_rpow, Function.comp_def] using
      ha.rpow_const (p := p) (.inl one_ne_zero)
  have hlim : Tendsto (fun j => (∫ z, g z ∂(qs j).toMeasure) / (A (ms j)) ^ p)
      atTop (𝓝 ((∫ z, g z ∂q.toMeasure) / 1)) :=
    (integral_tendsto_of_continuous hq hg).div hlimA one_ne_zero
  rw [div_one] at hlim
  have htest (ν : ProbabilityMeasure (Z × Z)) (hν : ∀ᵐ z ∂ν.toMeasure, dist z.1 z.2 ≤ L) :
      coefficientIntegral K N t ν f coord = ∫ z, g z ∂ν.toMeasure := by
    apply integral_congr_ae
    filter_upwards [hν] with z hz
    change (MDistortion.tau K N t (dist z.1 z.2)).toReal * f (coord z) ^ p = g z
    simp [g, c, min_eq_left hz]
  have hver (j : ℕ) :
      coefficientIntegral K N t (qs j) (normalizedDensity (ms j) f) coord =
        (∫ z, g z ∂(qs j).toMeasure) / (A (ms j)) ^ p := by
    rw [div_eq_mul_inv, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hqsL j] with z hz
    change (MDistortion.tau K N t (dist z.1 z.2)).toReal *
      (f (coord z) / A (ms j)) ^ p = g z * ((A (ms j)) ^ p)⁻¹
    rw [Real.div_rpow (hf (coord z)).le (hA (ms j)).le, div_eq_mul_inv, ← mul_assoc]
    simp [g, c, min_eq_left hz]
  simpa only [hver, htest q hqL] using hlim

theorem coefficientIntegrals_tendsto : coefficientIntegrals_tendstoType := by
  intro Z _ _ _ _ ms m f₀ f₁ hf₀ hf₁ qs q K N hm hf₀int hf₁int hq _ _ hN hbounded
    t N' ht ht' hNN'
  have hN' : 1 < N' := hN.trans_le hNN'
  have hL : ∃ L : ℝ, 0 ≤ L ∧ ENNReal.ofReal L < MDistortion.D K N' ∧
      (∀ j, ∀ᵐ z ∂(qs j).toMeasure, dist z.1 z.2 ≤ L) ∧
      (∀ᵐ z ∂q.toMeasure, dist z.1 z.2 ≤ L) := by
    by_cases hK : 0 < K
    · obtain ⟨L, hL, hD, hqsL, hqL⟩ := hbounded hK
      exact ⟨L, hL, hD.trans_le (MCoefficients.D_mono K N N' hN hNN'), hqsL, hqL⟩
    · have hd : Continuous (fun z : Z × Z => dist z.1 z.2) := continuous_fst.dist continuous_snd
      obtain ⟨R, hR⟩ := isCompact_univ.bddAbove_image hd.continuousOn
      have hdist (z : Z × Z) : dist z.1 z.2 ≤ max 0 R :=
        (hR ⟨z, Set.mem_univ z, rfl⟩).trans (le_max_right _ _)
      have hD : MDistortion.D K N' = ⊤ := by rw [MDistortion.D_eq K N' hN', ite_eq_right hK]
      exact ⟨max 0 R, le_max_left _ _, by rw [hD]; exact ENNReal.ofReal_lt_top,
        fun _ => Filter.Eventually.of_forall hdist, Filter.Eventually.of_forall hdist⟩
  obtain ⟨L, hL₀, hDL, hqsL, hqL⟩ := hL
  exact ⟨coefficientIntegral_tendsto hm hq K N' (1 - t) L hN' (sub_pos.mpr ht')
      (sub_lt_self _ ht) hL₀ hDL hqsL hqL f₀ hf₀ hf₀int Prod.fst continuous_fst,
    coefficientIntegral_tendsto hm hq K N' t L hN' ht ht' hL₀ hDL hqsL hqL f₁ hf₁ hf₁int
      Prod.snd continuous_snd⟩

end Geo05.MContinuousWeights
