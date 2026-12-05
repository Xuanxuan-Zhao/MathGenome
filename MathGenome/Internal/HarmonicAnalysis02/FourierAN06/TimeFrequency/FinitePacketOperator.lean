import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.FinitePacketOperator
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.PacketRestrictedPairing
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.Tiles
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.OffDiagonalMarcinkiewicz
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.WeakLorentzBanach
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketRestrictedPairing
open MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

open AN06.Interpolation
open AN06.Interpolation.OffDiagonalLorentzSpec (MemLorentz WeakBound sumDomain)

noncomputable section

private abbrev leb : Measure ℝ := volume
private abbrev posLeb : Measure ℝ := leb.restrict (Ioi 0)

private theorem measurable_packet (φ : SchwartzMap ℝ ℂ) (R : Tile) :
    Measurable (packet φ R) := by
  rw [show packet φ R = ⇑(packetSchwartz φ R) from funext (fun y => (packetSchwartz_apply φ R y).symm)]
  exact (packetSchwartz φ R).continuous.measurable

private theorem integrable_coefficient_of_memLp (φ : SchwartzMap ℝ ℂ) (R : Tile)
    {p : ℝ} (hp : 1 < p) {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) leb) :
    Integrable (fun y => f y * (starRingEnd ℂ) (packet φ R y)) leb := by
  let q := p.conjExponent
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  have hR : MemLp (packet φ R) (ENNReal.ofReal q) leb := by
    rw [show packet φ R = ⇑(packetSchwartz φ R) from funext (fun y => (packetSchwartz_apply φ R y).symm)]
    exact (packetSchwartz φ R).memLp (ENNReal.ofReal q) leb
  have hRstar : MemLp (fun y => (starRingEnd ℂ) (packet φ R y)) (ENNReal.ofReal q) leb :=
    hR.congr_norm ((Complex.continuous_conj.measurable.comp
      (measurable_packet φ R)).aestronglyMeasurable) (ae_of_all _ fun _ => by simp)
  exact hf.integrable_mul hRstar

private theorem packetOutput_congr (P : Finset Tile) (N : ℝ → ℝ)
    (φ : SchwartzMap ℝ ℂ) {f g : ℝ → ℂ} (h : f =ᵐ[leb] g) :
    packetOutput P N φ f = packetOutput P N φ g := by
  have hcoeff (R : Tile) : coefficient φ f R = coefficient φ g R :=
    integral_congr_ae (h.mono fun _ hy => by simp only [hy])
  funext x
  simp only [packetOutput, Specs.FourierAN06.TimeFrequency.packetOutput, hcoeff]

private theorem measurable_packetOutput (P : Finset Tile) (N : ℝ → ℝ) (hN : Measurable N)
    (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) : Measurable (packetOutput P N φ f) := by
  unfold packetOutput Specs.FourierAN06.TimeFrequency.packetOutput
  refine Finset.measurable_sum P fun R _ => ?_
  let A := N ⁻¹' R.frequency.right.carrier
  have hA : MeasurableSet A := hN (show MeasurableSet R.frequency.right.carrier from measurableSet_Ico)
  have hm : Measurable (A.indicator (fun x => coefficient φ f R * packet φ R x)) :=
    (measurable_const.mul (measurable_packet φ R)).indicator hA
  convert hm using 1
  funext x
  rfl

private theorem endpoint_memLp {r : ℝ} (hr : 1 < r) {f : ℝ → ℂ}
    (hf : MemLorentz leb r⁻¹ 1 f) : MemLp f (ENNReal.ofReal r) leb := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hfin : lorentzSize leb r 1 f < ∞ := by
    simpa only [OffDiagonalLorentzSpec.size, ite_eq_right (inv_ne_zero hr0.ne'), inv_inv] using hf.2
  exact (memLp_iff_lorentzSize_self_lt_top hr.le).2
    ⟨hf.1, lorentzSize_lt_top_of_secondary_le hr.le le_rfl
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le) hfin⟩

private theorem integrable_coefficient_of_sumDomain (φ : SchwartzMap ℝ ℂ) (R : Tile)
    {r₀ r₁ : ℝ} (hr₀ : 1 < r₀) (hr₁ : 1 < r₁) {f : ℝ → ℂ}
    (hf : sumDomain leb r₀⁻¹ r₁⁻¹ f) :
    Integrable (fun y => f y * (starRingEnd ℂ) (packet φ R y)) leb := by
  obtain ⟨g, h, hg, hh, heq⟩ := hf
  have hi := (integrable_coefficient_of_memLp φ R hr₀ (endpoint_memLp hr₀ hg)).add
    (integrable_coefficient_of_memLp φ R hr₁ (endpoint_memLp hr₁ hh))
  apply hi.congr
  filter_upwards [heq.symm] with y hy
  change g y * _ + h y * _ = f y * _
  rw [← add_mul, show g y + h y = f y from hy]

private theorem packetOutput_sublinear (P : Finset Tile) (N : ℝ → ℝ) (hN : Measurable N)
    (φ : SchwartzMap ℝ ℂ) {r₀ r₁ : ℝ} (hr₀ : 1 < r₀) (hr₁ : 1 < r₁) :
    ExpandedFA.Interpolation.MarcinkiewiczSpec.SublinearOn leb leb
      (sumDomain leb r₀⁻¹ r₁⁻¹) (packetOutput P N φ) := by
  classical
  constructor
  · exact fun f _ => (measurable_packetOutput P N hN φ f).aestronglyMeasurable
  · exact fun f g _ _ h => EventuallyEq.of_eq (packetOutput_congr P N φ h)
  · intro f g hf hg
    have ha (R : Tile) : coefficient φ (f + g) R = coefficient φ f R + coefficient φ g R := by
      unfold coefficient Specs.FourierAN06.TimeFrequency.coefficient
      simp only [Pi.add_apply, add_mul]
      exact integral_add (integrable_coefficient_of_sumDomain φ R hr₀ hr₁ hf)
        (integrable_coefficient_of_sumDomain φ R hr₀ hr₁ hg)
    refine ae_of_all _ fun x => ?_
    have heq : packetOutput P N φ (f + g) x =
        packetOutput P N φ f x + packetOutput P N φ g x := by
      simp only [packetOutput, Specs.FourierAN06.TimeFrequency.packetOutput, ha,
        add_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun R _ => by by_cases hx : N x ∈ R.frequency.right.carrier <;> simp [hx]
    rw [heq]
    exact norm_add_le _ _
  · intro c f _
    have hs (R : Tile) : coefficient φ (c • f) R = c * coefficient φ f R := by
      unfold coefficient Specs.FourierAN06.TimeFrequency.coefficient
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    refine ae_of_all _ fun x => ?_
    have heq : packetOutput P N φ (c • f) x = c * packetOutput P N φ f x := by
      simp only [packetOutput, Specs.FourierAN06.TimeFrequency.packetOutput, hs,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_congr rfl fun R _ => by by_cases hx : N x ∈ R.frequency.right.carrier <;> simp [hx]
    rw [heq, norm_mul]

private theorem distribution_lt_top {r t : ℝ} (hr : 1 < r) (ht : 0 < t)
    {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal r) leb) :
    distribution leb f t < ∞ := by
  have hm := hf.meas_ge_lt_top'_enorm
    (ENNReal.ofReal_pos.2 (zero_lt_one.trans hr)).ne' ENNReal.ofReal_ne_top
    (ε := ENNReal.ofReal t) (ENNReal.ofReal_pos.2 ht).ne' (fun h => (ENNReal.ofReal_ne_top h).elim)
  refine (measure_mono (s := {x | t < ‖f x‖}) ?_).trans_lt hm
  intro x hx
  exact (ENNReal.ofReal_le_ofReal (le_of_lt hx)).trans_eq (ofReal_norm (f x))

private theorem lintegral_weight_Ioo {a : ℝ} (ha : 0 < a) {d : ℝ≥0∞} (hd : d < ∞) :
    (∫⁻ s in Ioo 0 d.toReal, ENNReal.ofReal (s ^ (a - 1)) ∂leb) =
      ENNReal.ofReal a⁻¹ * d ^ a := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (a - 1)) leb 0 d.toReal :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1,
    ← intervalIntegral.integral_of_le ENNReal.toReal_nonneg,
    integral_rpow (Or.inl (by linarith : -1 < a - 1))]
  · rw [sub_add_cancel, Real.zero_rpow ha.ne', sub_zero, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha.le, ENNReal.ofReal_toReal hd.ne]
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      Real.rpow_nonneg (show 0 ≤ s from hs.1.le) _

private theorem posLeb_ofReal_lt (z : ℝ≥0∞) : posLeb {t | ENNReal.ofReal t < z} = z := by
  rw [Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  by_cases hz : z = ∞
  · rw [hz, show {t : ℝ | ENNReal.ofReal t < ∞} ∩ Ioi 0 = Ioi 0 from
      inter_eq_right.mpr fun t _ => ENNReal.ofReal_lt_top, Real.volume_Ioi]
  · have he : {t : ℝ | ENNReal.ofReal t < z} ∩ Ioi 0 = Ioo 0 z.toReal := by
      ext t
      change (ENNReal.ofReal t < z ∧ 0 < t) ↔ _
      rw [and_comm]
      exact and_congr_right fun ht => by
        calc
          _ ↔ ENNReal.ofReal t < ENNReal.ofReal z.toReal := by rw [ENNReal.ofReal_toReal hz]
          _ ↔ _ := ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
    rw [he, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hz]

/-- The Lorentz (L^{r,1}) expression integrates the (1/r)-power of the
distribution function. The factor (r) comes from the normalization (ds/s). -/
private theorem lorentzSize_one_eq_distribution {r : ℝ} (hr : 1 < r) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal r) leb) :
    lorentzSize leb r 1 f =
      ENNReal.ofReal r * ∫⁻ t, distribution leb f t ^ (1 / r) ∂posLeb := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let a : ℝ := 1 / r
  have ha : 0 < a := one_div_pos.mpr hr0
  let W := fun s : ℝ => ENNReal.ofReal (s ^ (a - 1))
  let F := rearrangement leb f
  have hW : Measurable W := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hF : Measurable F := measurable_rearrangement leb f
  have hD : Measurable (fun t => distribution leb f t ^ a) :=
    (ENNReal.continuous_rpow_const (y := a)).measurable.comp (antitone_distribution leb f).measurable
  let K : ℝ → ℝ → ℝ≥0∞ := fun s t => {t | ENNReal.ofReal t < F s}.indicator (fun _ => W s) t
  have hK : Measurable (Function.uncurry K) := by
    change Measurable ({st : ℝ × ℝ | ENNReal.ofReal st.2 < F st.1}.indicator (fun st => W st.1))
    exact (hW.comp measurable_fst).indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hF.comp measurable_fst))
  have hleft (s : ℝ) : (∫⁻ t, K s t ∂posLeb) = W s * F s := by
    rw [show (fun t => K s t) = {t | ENNReal.ofReal t < F s}.indicator (fun _ => W s) from rfl,
      lintegral_indicator_const (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      posLeb_ofReal_lt]
  have hright : ∀ᵐ t ∂posLeb, (∫⁻ s, K s t ∂posLeb) =
      ENNReal.ofReal r * distribution leb f t ^ a := by
    filter_upwards [ae_restrict_mem (μ := leb) measurableSet_Ioi] with t ht
    change 0 < t at ht
    let d := distribution leb f t
    have hd : d < ∞ := distribution_lt_top hr ht hf
    calc
      (∫⁻ s, K s t ∂posLeb) = ∫⁻ s in {s | ENNReal.ofReal t < F s}, W s ∂posLeb := by
        rw [← lintegral_indicator (measurableSet_lt measurable_const hF)]
        apply lintegral_congr
        intro s
        by_cases h : ENNReal.ofReal t < F s <;> simp [K, h]
      _ = ∫⁻ s in Ioo 0 d.toReal, W s ∂leb := by
        rw [Measure.restrict_restrict (measurableSet_lt measurable_const hF)]
        congr 2
        ext s
        change (ENNReal.ofReal t < F s ∧ 0 < s) ↔ (0 < s ∧ s < d.toReal)
        rw [and_comm]
        refine and_congr_right fun hs => (lt_rearrangement_iff hf.aestronglyMeasurable.norm.aemeasurable hs ht.le).trans ?_
        calc
          _ ↔ ENNReal.ofReal s < ENNReal.ofReal d.toReal := by rw [ENNReal.ofReal_toReal hd.ne]
          _ ↔ _ := ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le
      _ = ENNReal.ofReal r * d ^ a := by
        rw [lintegral_weight_Ioo ha hd, show a⁻¹ = r by simp [a]]
  have hm : Measurable (fun s => ENNReal.ofReal s ^ a * F s) :=
    ((ENNReal.continuous_rpow_const (y := a)).measurable.comp ENNReal.measurable_ofReal).mul hF
  have hden : Measurable (fun s : ℝ => ENNReal.ofReal s⁻¹) :=
    ENNReal.measurable_ofReal.comp measurable_id.inv
  calc
    lorentzSize leb r 1 f = ∫⁻ s, ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s ^ a * F s) ∂posLeb := by
      simp only [lorentzSize, RearrangementSpec.lorentzSizeValue,
        RearrangementSpec.halfLineNormValue, ENNReal.one_ne_top, ite_false,
        ENNReal.toReal_one, ENNReal.rpow_one, div_one]
      exact lintegral_withDensity_eq_lintegral_mul _ hden hm
    _ = ∫⁻ s, W s * F s ∂posLeb := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := leb) measurableSet_Ioi] with s hs
      change 0 < s at hs
      rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg hs.le ha.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), ← Real.rpow_neg_one,
        ← Real.rpow_add hs, show -1 + a = a - 1 by ring]
    _ = ∫⁻ s, ∫⁻ t, K s t ∂posLeb ∂posLeb := lintegral_congr fun s => (hleft s).symm
    _ = ∫⁻ t, ∫⁻ s, K s t ∂posLeb ∂posLeb := lintegral_lintegral_swap hK.aemeasurable
    _ = ENNReal.ofReal r * ∫⁻ t, distribution leb f t ^ a ∂posLeb := by
      rw [lintegral_congr_ae hright, lintegral_const_mul _ hD]

private def layer (f : ℝ → ℂ) (t x : ℝ) : ℂ :=
  {x | t < ‖f x‖}.indicator (fun y => ‖f y‖⁻¹ • f y) x

private theorem layer_measurable_prod {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (fun xt : ℝ × ℝ => layer f xt.2 xt.1) := by
  change Measurable ({xt : ℝ × ℝ | xt.2 < ‖f xt.1‖}.indicator
    (fun xt => ‖f xt.1‖⁻¹ • f xt.1))
  exact ((hf.comp measurable_fst).norm.inv.smul (hf.comp measurable_fst)).indicator
    (measurableSet_lt measurable_snd (hf.comp measurable_fst).norm)

private theorem norm_layer_le (f : ℝ → ℂ) (t x : ℝ) :
    ‖layer f t x‖ ≤ {x | t < ‖f x‖}.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : t < ‖f x‖
  · simp only [layer, indicator_of_mem (show x ∈ {y | t < ‖f y‖} from h), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (f x)))]
    by_cases hz : ‖f x‖ = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ hz]
  · simp [layer, h]

private theorem posLeb_Iio (b : ℝ) : posLeb (Iio b) = ENNReal.ofReal b := by
  rw [Measure.restrict_apply measurableSet_Iio, inter_comm, Ioi_inter_Iio, Real.volume_Ioo,
    sub_zero]

private theorem layer_mul_slice (f : ℝ → ℂ) (x : ℝ) (c : ℂ) :
    (fun t => layer f t x * c) = (Iio ‖f x‖).indicator (fun _ => (‖f x‖⁻¹ • f x) * c) := by
  ext t
  by_cases ht : t < ‖f x‖ <;> simp [layer, ht]

private theorem integrable_layer_mul_slice (f : ℝ → ℂ) (x : ℝ) (c : ℂ) :
    Integrable (fun t => layer f t x * c) posLeb := by
  rw [layer_mul_slice, integrable_indicator_iff measurableSet_Iio]
  exact integrableOn_const (by rw [posLeb_Iio]; exact ENNReal.ofReal_ne_top)

private theorem integral_layer_mul_slice (f : ℝ → ℂ) (x : ℝ) (c : ℂ) :
    (∫ t, layer f t x * c ∂posLeb) = f x * c := by
  rw [layer_mul_slice, integral_indicator_const _ measurableSet_Iio, measureReal_def, posLeb_Iio,
    ENNReal.toReal_ofReal (norm_nonneg _), smul_mul_assoc, smul_smul]
  by_cases h : f x = 0
  · simp [h]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private theorem integral_norm_layer_mul_slice (f : ℝ → ℂ) (x : ℝ) (c : ℂ) :
    (∫ t, ‖layer f t x * c‖ ∂posLeb) = ‖f x * c‖ := by
  simp_rw [congrFun (layer_mul_slice f x c), norm_indicator_eq_indicator_norm]
  rw [integral_indicator_const _ measurableSet_Iio, measureReal_def, posLeb_Iio,
    ENNReal.toReal_ofReal (norm_nonneg _)]
  change ‖f x‖ * ‖‖f x‖⁻¹ • f x * c‖ = _
  calc
    _ = ‖‖f x‖ • (‖f x‖⁻¹ • f x * c)‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    _ = _ := ?_
  rw [smul_mul_assoc, smul_smul]
  by_cases h : f x = 0
  · simp [h]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-- Layer-cake decompositions can be passed through each of the finitely many
absolutely convergent packet coefficients. -/
private theorem coefficient_layers (φ : SchwartzMap ℝ ℂ) (R : Tile)
    {f : ℝ → ℂ} (hf : Measurable f)
    (hi : Integrable (fun y => f y * (starRingEnd ℂ) (packet φ R y)) leb) :
    Integrable (fun t => coefficient φ (layer f t) R) posLeb ∧
      coefficient φ f R = ∫ t, coefficient φ (layer f t) R ∂posLeb := by
  let K : ℝ → ℝ → ℂ := fun y t => layer f t y * (starRingEnd ℂ) (packet φ R y)
  have hK : Measurable (Function.uncurry K) :=
    (layer_measurable_prod hf).mul
      ((Complex.continuous_conj.measurable.comp (measurable_packet φ R)).comp measurable_fst)
  have hKi : Integrable (Function.uncurry K) (leb.prod posLeb) := by
    refine (integrable_prod_iff hK.stronglyMeasurable.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ (fun y => integrable_layer_mul_slice f y ((starRingEnd ℂ) (packet φ R y)))
    · simpa only [Function.uncurry, K, integral_norm_layer_mul_slice] using hi.norm
  refine ⟨hKi.integral_prod_right, ?_⟩
  calc
    coefficient φ f R = ∫ y, ∫ t, K y t ∂posLeb ∂leb := by
      simp only [K, integral_layer_mul_slice, coefficient, Specs.FourierAN06.TimeFrequency.coefficient]
    _ = ∫ t, ∫ y, K y t ∂leb ∂posLeb := integral_integral_swap hKi
    _ = _ := rfl

private theorem packetOutput_layers (P : Finset Tile) (N : ℝ → ℝ) (φ : SchwartzMap ℝ ℂ)
    {f : ℝ → ℂ} (hf : Measurable f)
    (hi : ∀ R ∈ P, Integrable (fun y => f y * (starRingEnd ℂ) (packet φ R y)) leb) (x : ℝ) :
    packetOutput P N φ f x = ∫ t, packetOutput P N φ (layer f t) x ∂posLeb := by
  classical
  unfold packetOutput Specs.FourierAN06.TimeFrequency.packetOutput
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun R hR => ?_
    by_cases hx : N x ∈ R.frequency.right.carrier
    · simp only [indicator_of_mem hx]
      rw [integral_mul_const]
      exact congrArg (fun c => c * packet φ R x) (coefficient_layers φ R hf (hi R hR)).2
    · simp [hx]
  · intro R hR
    by_cases hx : N x ∈ R.frequency.right.carrier
    · simp only [indicator_of_mem hx]
      exact (coefficient_layers φ R hf (hi R hR)).1.mul_const _
    · simp [hx]

private theorem measurable_packetOutput_layers (P : Finset Tile) (N : ℝ → ℝ) (hN : Measurable N)
    (φ : SchwartzMap ℝ ℂ) {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (fun xt : ℝ × ℝ => packetOutput P N φ (layer f xt.2) xt.1) := by
  unfold packetOutput Specs.FourierAN06.TimeFrequency.packetOutput
  refine Finset.measurable_sum P fun R _ => ?_
  have hR : Measurable (fun t => coefficient φ (layer f t) R) := by
    have hK : Measurable (fun yt : ℝ × ℝ =>
        layer f yt.2 yt.1 * (starRingEnd ℂ) (packet φ R yt.1)) :=
      (layer_measurable_prod hf).mul
        ((Complex.continuous_conj.measurable.comp (measurable_packet φ R)).comp measurable_fst)
    exact (hK.stronglyMeasurable.integral_prod_left' (μ := leb)).measurable
  have hset : MeasurableSet {xt : ℝ × ℝ | N xt.1 ∈ R.frequency.right.carrier} :=
    (hN.comp measurable_fst) (show MeasurableSet R.frequency.right.carrier from measurableSet_Ico)
  exact ((hR.comp measurable_snd).mul ((measurable_packet φ R).comp measurable_fst)).indicator hset

private theorem weakBound_of_packetRestrictedWeak
    (hweak : Specs.FourierAN06.TimeFrequency.PacketRestrictedWeak)
    (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ) {r : ℝ} (hr : 1 < r) :
    ∃ M : ℝ≥0, ∀ (P : Finset Tile) (N : ℝ → ℝ), Measurable N →
      WeakBound leb leb r⁻¹ r⁻¹ M (packetOutput P N φ) := by
  obtain ⟨C, hC, hCbound⟩ := hweak φ hφ r hr
  let B : ℝ≥0∞ := ENNReal.ofReal (r / (r - 1))
  have hB : 0 ≤ r / (r - 1) := by positivity
  let M : ℝ≥0 := ⟨r / (r - 1) * C, mul_nonneg hB hC.le⟩
  have hM : (M : ℝ≥0∞) = B * ENNReal.ofReal C := by
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_mul hB
  refine ⟨M, ?_⟩
  intro P N hN f hf
  let g := hf.1.mk f
  have hg : Measurable g := hf.1.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[leb] g := hf.1.ae_eq_mk
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hgLp := (endpoint_memLp hr hf).ae_eq hfg
  have hsize : OffDiagonalLorentzSpec.size leb r⁻¹ 1 f = lorentzSize leb r 1 g := by
    simp only [OffDiagonalLorentzSpec.size, ite_eq_right (inv_ne_zero hr0.ne'), inv_inv]
    exact lorentzSize_congr_ae hfg r 1
  rw [hsize, packetOutput_congr P N φ hfg]
  simp only [OffDiagonalLorentzSpec.size, ite_eq_right (inv_ne_zero hr0.ne'), inv_inv]
  let U : ℝ → ℂ := packetOutput P N φ g
  let G : ℝ → ℝ → ℂ := fun x t => packetOutput P N φ (layer g t) x
  have hG : Measurable (Function.uncurry G) := measurable_packetOutput_layers P N hN φ hg
  have hU : Measurable U := measurable_packetOutput P N hN φ g
  have hrep (x : ℝ) : U x = ∫ t, G x t ∂posLeb :=
    packetOutput_layers P N φ hg (fun R _ => integrable_coefficient_of_memLp φ R hr hgLp) x
  have hnorm (t : ℝ) (ht : 0 < t) :
      weakLorentzNorm leb r (fun x => G x t) ≤ (M : ℝ≥0∞) * distribution leb g t ^ (1 / r) := by
    let E := {x | t < ‖g x‖}
    have hEm : MeasurableSet E := measurableSet_lt measurable_const hg.norm
    have hl : Measurable (layer g t) := (layer_measurable_prod hg).comp
      (measurable_id.prodMk measurable_const)
    have hGt : Measurable (fun x => G x t) := measurable_packetOutput P N hN φ (layer g t)
    have hweak' := hCbound P N E (layer g t) hN hEm (distribution_lt_top hr ht hgLp)
      hl.aestronglyMeasurable (norm_layer_le g t)
    calc
      _ ≤ B * lorentzSize leb r ∞ (fun x => G x t) :=
        (weakLorentzNorm_comparison leb r hr _ hGt.norm.aemeasurable).2
      _ = B * weakSize leb r (fun x => G x t) := by
        rw [lorentzSize_top_eq_weakSize hGt.norm.aemeasurable hr.le]
      _ ≤ B * (ENNReal.ofReal C * distribution leb g t ^ (1 / r)) := mul_le_mul_right hweak' _
      _ = _ := by rw [hM, mul_assoc]
  have hD : Measurable (fun t => distribution leb g t ^ (1 / r)) :=
    (ENNReal.continuous_rpow_const (y := 1 / r)).measurable.comp
      (antitone_distribution leb g).measurable
  calc
    lorentzSize leb r ∞ U ≤ weakLorentzNorm leb r U :=
      (weakLorentzNorm_comparison leb r hr _ hU.norm.aemeasurable).1
    _ ≤ (M : ℝ≥0∞) * ∫⁻ t, distribution leb g t ^ (1 / r) ∂posLeb := by
      unfold weakLorentzNorm WeakLorentzBanachSpec.normValue
      refine iSup_le fun A => iSup_le fun hA => iSup_le fun hA0 => iSup_le fun hAfin => ?_
      let W := (leb A) ^ (1 / r - 1)
      calc
        W * (∫⁻ x in A, ‖U x‖ₑ ∂leb) ≤ W * ∫⁻ x in A, ∫⁻ t, ‖G x t‖ₑ ∂posLeb ∂leb :=
          mul_le_mul_right (lintegral_mono (μ := leb.restrict A) (fun x =>
            (congrArg enorm (hrep x)).le.trans (enorm_integral_le_lintegral_enorm _))) _
        _ = ∫⁻ t, W * (∫⁻ x in A, ‖G x t‖ₑ ∂leb) ∂posLeb := by
          rw [lintegral_lintegral_swap hG.enorm.aemeasurable]
          exact (lintegral_const_mul _ hG.enorm.lintegral_prod_left').symm
        _ ≤ ∫⁻ t, (M : ℝ≥0∞) * distribution leb g t ^ (1 / r) ∂posLeb := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := leb) measurableSet_Ioi] with t ht
          have htest : W * (∫⁻ x in A, ‖G x t‖ₑ ∂leb) ≤ weakLorentzNorm leb r (fun x => G x t) := by
            unfold weakLorentzNorm WeakLorentzBanachSpec.normValue
            exact le_iSup_of_le A (le_iSup_of_le hA (le_iSup_of_le hA0
              (le_iSup_of_le hAfin le_rfl)))
          exact htest.trans (hnorm t ht)
        _ = _ := lintegral_const_mul _ hD
    _ ≤ (M : ℝ≥0∞) * lorentzSize leb r 1 g := by
      rw [lorentzSize_one_eq_distribution hr hgLp]
      have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le
      exact mul_le_mul_right (by simpa only [one_mul] using mul_le_mul_left h _) _

theorem finitePacketOperator_bound_conditional
    (hweak : Specs.FourierAN06.TimeFrequency.PacketRestrictedWeak) :
    Specs.FourierAN06.TimeFrequency.FinitePacketOperatorBound := by
  intro φ hφ p hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  let a : ℝ := p⁻¹
  have ha : 0 < a := inv_pos.mpr hp0
  have ha' : a < 1 := inv_lt_one_of_one_lt₀ hp
  let a₀ := (1 + a) / 2
  let a₁ := a / 2
  let θ := 1 - a
  have hθ : 0 < θ := sub_pos.mpr ha'
  have hθ' : θ < 1 := sub_lt_self _ ha
  have ha₀ : 0 < a₀ := by dsimp [a₀]; linarith
  have ha₀' : a₀ < 1 := by dsimp [a₀]; linarith
  have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
  have hlt : a₁ < a₀ := by dsimp [a₀, a₁]; linarith
  have hr₀ : 1 < a₀⁻¹ := (one_lt_inv₀ ha₀).2 ha₀'
  have hr₁ : 1 < a₁⁻¹ := (one_lt_inv₀ ha₁).2 (hlt.trans ha₀')
  have hconv : (1 - θ) * a₀ + θ * a₁ = a := by dsimp [θ, a₀, a₁]; ring
  have hLor : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨M₀, hM₀⟩ := weakBound_of_packetRestrictedWeak hweak φ hφ hr₀
  obtain ⟨M₁, hM₁⟩ := weakBound_of_packetRestrictedWeak hweak φ hφ hr₁
  obtain ⟨C, hC⟩ := offDiagonal_marcinkiewicz_lorentz.{0, 0, 0} a₀ a₁ a₀ a₁ θ
    (ENNReal.ofReal p) M₀ M₁ ha₁.le hlt ha₀'.le ha₀.le ha₀'.le ha₁.le
    (hlt.trans ha₀').le hlt.ne' hθ hθ' hLor
  refine ⟨(C : ℝ) + 1, by positivity, ?_⟩
  intro P N f hN hf
  refine ⟨fun R _ => integrable_coefficient_of_memLp φ R hp hf, ?_⟩
  have hin (g : ℝ → ℂ) (hg : AEStronglyMeasurable g leb) :
      OffDiagonalLorentzSpec.size leb a (ENNReal.ofReal p) g = eLpNorm g (ENNReal.ofReal p) leb := by
    simp only [OffDiagonalLorentzSpec.size, ite_eq_right ha.ne', a, inv_inv]
    exact lorentzSize_self_eq_eLpNorm hg hp.le
  have hf' : MemLorentz leb a (ENNReal.ofReal p) f :=
    ⟨hf.aestronglyMeasurable, (hin f hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top⟩
  have hsub := packetOutput_sublinear P N hN φ hr₀ hr₁
  rw [inv_inv, inv_inv] at hsub
  have h₀ := hM₀ P N hN
  have h₁ := hM₁ P N hN
  rw [inv_inv] at h₀ h₁
  have h := hC leb leb (packetOutput P N φ) hsub h₀ h₁ f
  rw [hconv] at h
  obtain ⟨_, hmem, hbound⟩ := h hf'
  rw [hin _ hmem.1, hin _ hf'.1] at hbound
  have hLp : MemLp (packetOutput P N φ f) (ENNReal.ofReal p) leb :=
    (hin _ hmem.1).symm.trans_lt hmem.2
  have hCplus : (C : ℝ≥0∞) ≤ ENNReal.ofReal ((C : ℝ) + 1) := by
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  exact And.intro hLp (hbound.trans (mul_le_mul_left hCplus _))

end

end FourierAN06.TimeFrequency

theorem _root_.«FourierAN06».«TimeFrequency».«finitePacketOperator_bound» : _root_.«Specs».«FourierAN06».«TimeFrequency».«FinitePacketOperatorBound» :=
  @_root_.«FourierAN06».«TimeFrequency».«finitePacketOperator_bound_conditional» (@_root_.«FourierAN06».«TimeFrequency».«packet_restricted_weak»)
