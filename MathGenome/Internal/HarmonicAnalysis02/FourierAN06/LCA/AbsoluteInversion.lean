import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.RepresentingMeasures
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.ApproximateUnits
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.CompatibleDualHaar
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.AbsoluteInversion
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.CompatibleDualHaar
/-! Absolute inversion for regular Haar measure and its compatible dual. -/

noncomputable section

open Filter MeasureTheory Set
open scoped CompactlySupported ComplexConjugate ENNReal Topology

namespace FourierAN06.LCA

universe u v

open private fourier_pairing inverseComplex_withDensity integral_inv_mul_swap
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.RepresentingMeasures
open Specs.FourierAN06.LCA (absoluteInversionProp convolutionSquareInitialInversionProp
  convolutionSquareValue)

private theorem tendsto_integral_norm_mul_sub_one
    {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.Regular]
    {ι : Type v} {l : Filter ι} {d : X → ℂ} (hd : Integrable d m)
    (a : ι → X → ℂ) (ha : ∀ i, AEStronglyMeasurable (a i) m)
    (hbound : ∀ i x, ‖a i x‖ ≤ 1)
    (hcompact : ∀ K : Set X, IsCompact K → TendstoUniformlyOn a 1 l K) :
    Tendsto (fun i => ∫ x, ‖d x * (a i x - 1)‖ ∂m) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨b, hbK, hbclose, _, hbLp⟩ :=
    ExpandedFA.BanachAlgebra.GroupAlgebraCharacters.exists_compact_continuous_approximation
      ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hd) (ENNReal.ofReal_ne_zero_iff.mpr hε')
  have hbi := memLp_one_iff_integrable.mp hbLp
  have hbclose' : (∫ x, ‖d x - b x‖ ∂m) ≤ ε / 4 := by
    change (∫ x, ‖(d - b) x‖ ∂m) ≤ _
    have hmeas := (hd.sub hbi).aestronglyMeasurable
    rw [integral_norm_eq_lintegral_enorm hmeas, ← eLpNorm_one_eq_lintegral_enorm hmeas]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbclose).trans_eq
      (ENNReal.toReal_ofReal hε'.le)
  let B : ℝ := ∫ x, ‖b x‖ ∂m
  have hB : 0 ≤ B := integral_nonneg_of_ae (Eventually.of_forall fun x => norm_nonneg (b x))
  let δ := ε / (2 * (B + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hcompact _ hbK) δ hδ] with i hi
  have htwo (x : X) : ‖a i x - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖a i x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hbound i x]
  have hbδ (x : X) : ‖b x‖ * ‖a i x - 1‖ ≤ δ * ‖b x‖ := by
    by_cases hx : x ∈ tsupport b
    · have h := hi x hx
      rw [dist_comm, dist_eq_norm] at h
      exact (mul_le_mul_of_nonneg_left h.le (norm_nonneg _)).trans_eq (mul_comm _ _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hin : Integrable (fun x => d x * (a i x - 1)) m :=
    hd.mul_bdd ((ha i).sub aestronglyMeasurable_const) (Eventually.of_forall htwo)
  have h₁ : Integrable (fun x => 2 * ‖d x - b x‖) m :=
    (hd.sub hbi).norm.const_mul (2 : ℝ)
  have h₂ := hbi.norm.const_mul δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫ x, 2 * ‖d x - b x‖ + δ * ‖b x‖ ∂m := by
      refine integral_mono hin.norm (h₁.add h₂) fun x => ?_
      rw [norm_mul]
      calc
        _ ≤ (‖d x - b x‖ + ‖b x‖) * ‖a i x - 1‖ := by
          gcongr
          simpa only [add_comm] using norm_le_norm_add_norm_sub' (d x) (b x)
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add
            ((mul_le_mul_of_nonneg_left (htwo x) (norm_nonneg _)).trans_eq (mul_comm _ _))
            (hbδ x)
    _ = 2 * (∫ x, ‖d x - b x‖ ∂m) + δ * B := by
      rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
    _ < ε := by
      have hδB : δ * B < ε / 2 := by
        calc
          δ * B < δ * (B + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
          _ = ε / 2 := by dsimp [δ]; field_simp
      linarith [hbclose']

section Inversion

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  (m : Measure (PontryaginDual G)) [m.Regular]

private def inverseIntegral (d : PontryaginDual G → ℂ) (x : G) : ℂ :=
  ∫ χ, d χ * characterEval x χ ∂m

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [m.Regular] in
private theorem inverseIntegral_integrable {d : PontryaginDual G → ℂ}
    (hd : Integrable d m) (x : G) :
    Integrable (fun χ => d χ * characterEval x χ) m :=
  hd.mul_bdd (continuous_characterEval x).aestronglyMeasurable
    (Eventually.of_forall fun χ => (norm_characterEval x χ).le)

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_inverseIntegral {d : PontryaginDual G → ℂ} (hd : Integrable d m) :
    Continuous (inverseIntegral m d) := by
  have h := (continuous_fourierIntegral m hd).comp
    (AN06.Groups.continuous_bidualEval G).inv
  convert h using 1
  ext x
  apply integral_congr_ae
  exact Eventually.of_forall fun χ => by
    change d χ * (χ x : ℂ) = d χ * conj (↑((χ x)⁻¹ : Circle) : ℂ)
    simp only [Circle.coe_inv_eq_conj, Complex.conj_conj]

private theorem inverseIntegral_mul_fourierSquare
    (initial : convolutionSquareInitialInversionProp.{u})
    (hm : IsCompatibleDualHaar μ m) (h : C_c(G, ℂ))
    {f : G → ℂ} (hf : Integrable f μ) (x : G) :
    inverseIntegral m (fun χ => fourierIntegral μ f χ *
      fourierIntegral μ (convolutionSquareValue μ h) χ) x =
    convolutionIntegral μ (convolutionSquareValue μ h) f x := by
  obtain ⟨_, ν, hfin, _, heq, hd, hν⟩ := initial μ m hm h
  let _ := hfin
  let c := convolutionSquareValue μ h
  let d := fourierIntegral μ c
  have hc (y : G) : c y = ∫ χ, characterEval y χ * d χ ∂m := by
    change c = inversePositive ν at heq
    change measureToComplex ν = m.withDensityᵥ d at hν
    rw [show c y = inversePositive ν y from congrFun heq y,
      ← inverseComplex_ofMeasure ν, hν]
    exact inverseComplex_withDensity m hd y
  calc
    _ = ∫ χ, characterEval x χ * (fourierIntegral μ f χ * d χ) ∂m :=
      integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    _ = ∫ y, f y * (∫ χ, characterEval (y⁻¹ * x) χ * d χ ∂m) ∂μ :=
      fourier_pairing μ m hf hd x
    _ = ∫ y, f y * c (y⁻¹ * x) ∂μ := by simp only [hc]
    _ = _ := integral_inv_mul_swap μ f c x

end Inversion

/-- Absolute inversion follows from initial inversion on the convolution squares
of the compactly supported approximate units. -/
theorem absoluteInversion_conditional
    (initial : convolutionSquareInitialInversionProp.{u}) : absoluteInversionProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m hm f hf hd
  let _ : m.Regular := hm.2.1
  let d := fourierIntegral μ f
  change Integrable d m at hd
  change Continuous (inverseIntegral m d) ∧ f =ᵐ[μ] inverseIntegral m d
  refine ⟨continuous_inverseIntegral m hd, ?_⟩
  obtain ⟨u, k, hker, hLp, hbound, hcompact⟩ := ApproximateUnits.exists_approximateUnits μ
  let I := Specs.FourierAN06.LCA.ApproximateUnits.IdentityNeighborhoods G
  let _ : (atBot : Filter I).NeBot := ApproximateUnits.identityNeighborhoods_atBot_neBot G
  let a (V : I) := fourierIntegral μ (k V)
  let F (V : I) := inverseIntegral m (fun χ => d χ * a V χ)
  have ha (V : I) : AEStronglyMeasurable (a V) m :=
    (continuous_fourierIntegral μ
      ((k V).continuous.integrable_of_hasCompactSupport (k V).hasCompactSupport)).aestronglyMeasurable
  have hbound' (V : I) (χ : PontryaginDual G) : ‖a V χ‖ ≤ 1 := (hbound V χ).2
  have herr := tendsto_integral_norm_mul_sub_one m hd a ha hbound'
    (fun K hK => (hcompact K hK).2)
  have hdist (V : I) (x : G) :
      dist (F V x) (inverseIntegral m d x) ≤ ∫ χ, ‖d χ * (a V χ - 1)‖ ∂m := by
    have hda : Integrable (fun χ => d χ * a V χ) m :=
      hd.mul_bdd (ha V) (Eventually.of_forall (hbound' V))
    rw [dist_eq_norm]
    unfold F inverseIntegral
    rw [← integral_sub (inverseIntegral_integrable m hda x)
      (inverseIntegral_integrable m hd x)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1 with χ
    rw [← sub_mul, ← mul_sub_one, norm_mul, norm_characterEval, mul_one]
  have hfLp := memLp_one_iff_integrable.mpr hf
  let f₁ := hfLp.toLp f
  let A (V : I) := ApproximateUnits.kernelAverage μ (k V) f₁
  have hA : Tendsto A atBot (𝓝 f₁) := (hLp ENNReal.one_ne_top f₁).2.1
  have hcongr (V : I) : A V =ᵐ[μ] F V := by
    have hk : (k V : G → ℂ) = convolutionSquareValue μ (u V) := (hker V).2.2.2.2
    have hV := (ApproximateUnits.kernelAverage_ae μ ENNReal.one_ne_top (k V) f₁).2.2
    refine hV.trans (Eventually.of_forall fun x => ?_)
    have hs := (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
    have he : convolutionIntegral μ (k V) f₁ x = convolutionIntegral μ (k V) f x := by
      apply integral_congr_ae
      filter_upwards [hs.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hfLp)] with y hy
      change k V y * f₁ (y⁻¹ * x) = k V y * f (y⁻¹ * x)
      rw [show f₁ (y⁻¹ * x) = f (y⁻¹ * x) from hy]
    change convolutionIntegral μ (k V) f₁ x = F V x
    rw [he]
    change convolutionIntegral μ (k V) f x =
      inverseIntegral m (fun χ => d χ * fourierIntegral μ (k V) χ) x
    rw [hk]
    exact (inverseIntegral_mul_fourierSquare μ m initial hm (u V) hf x).symm
  have hmeasure : TendstoInMeasure μ F atBot f :=
    (tendstoInMeasure_of_tendsto_Lp hA).congr hcongr (MemLp.coeFn_toLp hfLp)
  -- Uniform control makes each positive error level have measure zero.
  have hnull (ε : ℝ) (hε : 0 < ε) :
      μ {x | ε ≤ dist (f x) (inverseIntegral m d x)} = 0 := by
    have hsmall : ∀ᶠ V : I in atBot, (∫ χ, ‖d χ * (a V χ - 1)‖ ∂m) < ε / 2 :=
      herr.eventually (gt_mem_nhds (half_pos hε))
    have ht := tendstoInMeasure_iff_dist.mp hmeasure (ε / 2) (half_pos hε)
    apply le_antisymm ?_ bot_le
    apply ge_of_tendsto ht
    filter_upwards [hsmall] with V hV
    apply measure_mono
    intro x hx
    change ε ≤ dist (f x) (inverseIntegral m d x) at hx
    change ε / 2 ≤ dist (F V x) (f x)
    have htriangle := dist_triangle (f x) (F V x) (inverseIntegral m d x)
    linarith [dist_comm (f x) (F V x), (hdist V x).trans_lt hV]
  have hlevels (n : ℕ) : ∀ᵐ x ∂μ, dist (f x) (inverseIntegral m d x) < 1 / (n + 1 : ℝ) := by
    rw [ae_iff]
    simpa only [not_lt] using hnull (1 / (n + 1 : ℝ)) (by positivity)
  filter_upwards [ae_all_iff.mpr hlevels] with x hx
  apply dist_eq_zero.mp
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (lt_of_le_of_ne dist_nonneg (Ne.symm hn))
  exact (hx n).not_gt hn'

end FourierAN06.LCA

universe v8_closure_2cef3c54e0205e78_u0
theorem _root_.«FourierAN06».«LCA».«absoluteInversion» : _root_.«Specs».«FourierAN06».«LCA».«absoluteInversionProp».{v8_closure_2cef3c54e0205e78_u0} :=
  @_root_.«FourierAN06».«LCA».«absoluteInversion_conditional».{v8_closure_2cef3c54e0205e78_u0} (@_root_.«FourierAN06».«LCA».«convolutionSquare_initialInversion».{v8_closure_2cef3c54e0205e78_u0})
