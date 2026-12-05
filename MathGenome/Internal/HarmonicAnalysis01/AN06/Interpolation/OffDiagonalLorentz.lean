import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.OffDiagonalLorentz
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.LorentzEmbeddings
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Batteries.Tactic.OpenPrivate

/-!
We use logarithmic coordinates on the positive half-line. The measure `dt/t`
then becomes Lebesgue measure, and the two terms from clipping are bounded
by averages against one-sided exponential kernels.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace AN06.Interpolation

open OffDiagonalLorentzSpec

noncomputable section

private def weight (a x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a * x))

private theorem measurable_weight (a : ℝ) : Measurable (weight a) := by
  unfold weight
  fun_prop

private theorem weight_pos (a x : ℝ) : 0 < weight a x :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private theorem weight_ne_top (a x : ℝ) : weight a x ≠ ∞ := ENNReal.ofReal_ne_top

private theorem weight_add_exponent (a b x : ℝ) :
    weight (a + b) x = weight a x * weight b x := by
  rw [weight, add_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

private theorem weight_add_argument (a x y : ℝ) :
    weight a (x + y) = weight a x * weight a y := by
  rw [weight, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

private theorem weight_zero (x : ℝ) : weight 0 x = 1 := by simp [weight]

private theorem exp_rpow (a x : ℝ) : ENNReal.ofReal (Real.exp x) ^ a = weight a x := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos x), ← Real.exp_mul, mul_comm]
  rfl

private theorem measurePreserving_exp_dtOverT :
    MeasurePreserving Real.exp volume dtOverT := by
  refine ⟨Real.continuous_exp.measurable, ?_⟩
  apply Measure.ext_of_lintegral _
  intro F hF
  rw [lintegral_map hF Real.continuous_exp.measurable]
  unfold dtOverT RearrangementSpec.dtOverTValue
  have hd : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hF]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn (fun t => ENNReal.ofReal t⁻¹ * F t)
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  change (∫⁻ x, F (Real.exp x)) = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * F t
  rw [h]
  apply lintegral_congr
  intro x
  rw [abs_of_pos (Real.exp_pos x), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos x).le,
    mul_inv_cancel₀ (Real.exp_ne_zero x), ENNReal.ofReal_one, one_mul]

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {f : X → E}

private def profile (μ : Measure X) (a : ℝ) (f : X → E) (x : ℝ) : ℝ≥0∞ :=
  weight a x * rearrangement μ f (Real.exp x)

private theorem measurable_profile (μ : Measure X) (a : ℝ) (f : X → E) :
    Measurable (profile μ a f) :=
  (measurable_weight a).mul
    ((measurable_rearrangement μ f).comp Real.continuous_exp.measurable)

private theorem lorentzSize_eq_log_eLpNorm (μ : Measure X) (f : X → E)
    {a : ℝ} (ha : a ≠ 0) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    size μ a r f = eLpNorm (profile μ a f) r volume := by
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t ^ a * rearrangement μ f t
  have hF : Measurable F := (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal t ^ a).mul
    (measurable_rearrangement μ f)
  have hcomp : F ∘ Real.exp = profile μ a f := by
    ext x
    simp only [F, Function.comp_apply, exp_rpow, profile]
  rw [← hcomp, eLpNorm_comp_measurePreserving hF.aestronglyMeasurable
    measurePreserving_exp_dtOverT]
  unfold size RearrangementSpec.lorentzSizeValue RearrangementSpec.halfLineNormValue
  rw [ite_eq_right ha]
  simp only [one_div, inv_inv]
  by_cases ht : r = ∞
  · subst r
    rw [ite_eq_left rfl, eLpNorm_exponent_top hF.aestronglyMeasurable]
    rfl
  · rw [ite_eq_right ht, eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (zero_lt_one.trans_le hr)) ht
      hF.aestronglyMeasurable]
    simp only [enorm_eq_self, one_div]
    rfl

private theorem lorentzSize_one_eq_log_lintegral (μ : Measure X) (f : X → E)
    {a : ℝ} (ha : a ≠ 0) :
    size μ a 1 f = ∫⁻ x, profile μ a f x := by
  rw [lorentzSize_eq_log_eLpNorm μ f ha le_rfl,
    eLpNorm_one_eq_lintegral_enorm (measurable_profile μ a f).aestronglyMeasurable]
  rfl

open private le_of_forall_ofReal_lt from MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.InverseDistribution

private theorem rearrangement_le_weakSize (hf : AEMeasurable (fun x => ‖f x‖) μ)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    ENNReal.ofReal t ^ a * rearrangement μ f t ≤ weakSize μ a⁻¹ f := by
  apply le_of_forall_ofReal_lt (F := fun x => ENNReal.ofReal t ^ a * x)
  · exact ENNReal.continuous_const_mul
      (ENNReal.rpow_lt_top_of_nonneg ha ENNReal.ofReal_ne_top).ne
  · exact fun _ _ h => mul_le_mul_right h _
  · exact mul_zero _
  · intro c hc hcr
    have hd := (lt_rearrangement_iff hf ht hc.le).mp hcr
    calc
      _ ≤ ENNReal.ofReal c * distribution μ f c ^ a := by
        rw [mul_comm (ENNReal.ofReal t ^ a)]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow hd.le ha) _
      _ ≤ _ := by
        change _ ≤ ⨆ c : ℝ, ⨆ (_ : 0 < c), ENNReal.ofReal c *
          distribution μ f c ^ (1 / a⁻¹)
        simpa only [one_div, inv_inv] using
          (le_iSup₂ (f := fun (c : ℝ) (_ : 0 < c) =>
            ENNReal.ofReal c * distribution μ f c ^ a) c hc)

private theorem rearrangement_le_of_ae_norm_le {t k : ℝ} (hk : 0 ≤ k)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ k) :
    rearrangement μ f t ≤ ENNReal.ofReal k := by
  refine sInf_le ⟨k, ⟨hk, ?_⟩, rfl⟩
  change μ {x | k < ‖f x‖} ≤ _
  have : μ {x | k < ‖f x‖} = 0 := by
    have hn := ae_iff.mp h
    simpa only [not_le] using hn
  rw [this]
  exact zero_le

private theorem profile_le_weakEndpoint (hf : AEStronglyMeasurable f μ)
    {a x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    profile μ a f x ≤ size μ a ∞ f := by
  by_cases hzero : a = 0
  · subst a
    simp only [size, profile, weight_zero, one_mul]
    change _ ≤ essSup (fun x => ENNReal.ofReal ‖f x‖) μ
    let k := essSup (fun x => ENNReal.ofReal ‖f x‖) μ
    change _ ≤ k
    by_cases hk : k = ∞
    · rw [hk]; exact le_top
    · rw [← ENNReal.ofReal_toReal hk]
      apply rearrangement_le_of_ae_norm_le ENNReal.toReal_nonneg
      filter_upwards [ENNReal.ae_le_essSup (μ := μ) (fun x => ENNReal.ofReal ‖f x‖)] with x hx
      change ENNReal.ofReal ‖f x‖ ≤ k at hx
      rw [← ENNReal.ofReal_toReal hk] at hx
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
  · have hp : 1 ≤ a⁻¹ := by
      rw [← one_div, le_div_iff₀ (lt_of_le_of_ne ha (Ne.symm hzero)), one_mul]
      exact ha'
    simpa only [size, ite_eq_right hzero, lorentzSize_top_eq_weakSize hf.norm.aemeasurable hp,
      profile, ← exp_rpow] using rearrangement_le_weakSize hf.norm.aemeasurable ha (Real.exp_pos x)

private theorem profile_le_four_mul_size (hf : AEStronglyMeasurable f μ)
    {a x : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    profile μ a f x ≤ 4 * size μ a r f := by
  by_cases htop : r = ∞
  · subst r
    exact (profile_le_weakEndpoint hf ha.le ha').trans
      (by simpa only [one_mul] using
        (mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 4 by norm_num) (size μ a ∞ f)))
  · have hp : 1 ≤ a⁻¹ := by
      rw [← one_div, le_div_iff₀ ha, one_mul]
      exact ha'
    simpa only [size, ite_eq_right ha.ne', one_div, inv_inv, profile, ← exp_rpow] using
      lorentzProfile_le_four_mul_lorentzSize μ f hp hr htop (Real.exp_pos x)

private theorem rearrangement_lt_top_of_memLorentz {a x : ℝ} {r : ℝ≥0∞}
    (ha : 0 < a) (ha' : a ≤ 1) (hr : 1 ≤ r) (hf : MemLorentz μ a r f) :
    rearrangement μ f (Real.exp x) < ∞ := by
  have hw := profile_le_four_mul_size (x := x) hf.1 ha ha' hr
  have hfin : profile μ a f x < ∞ :=
    hw.trans_lt (ENNReal.mul_lt_top (by norm_num) hf.2)
  by_contra! h
  have := (eq_top_iff.mpr h : rearrangement μ f (Real.exp x) = ∞)
  rw [profile, this, ENNReal.mul_top (weight_pos a x).ne'] at hfin
  exact (lt_irrefl _ hfin)


private theorem distribution_le_of_ae_norm_le {g : X → E}
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) (a : ℝ) :
    distribution μ g a ≤ distribution μ f a := by
  apply measure_mono_ae
  filter_upwards [h] with x hx hxa
  exact (show a < ‖g x‖ from hxa).trans_le hx

private theorem rearrangement_le_of_ae_norm_mono {g : X → E}
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) (t : ℝ) :
    rearrangement μ g t ≤ rearrangement μ f t := by
  apply le_sInf
  rintro _ ⟨c, ⟨hc, hdc⟩, rfl⟩
  exact sInf_le ⟨c, ⟨hc, (distribution_le_of_ae_norm_le h c).trans hdc⟩, rfl⟩

private theorem rearrangement_le_add {g h : X → E}
    (hg : AEMeasurable (fun x => ‖g x‖) μ) (hh : AEMeasurable (fun x => ‖h x‖) μ)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖ + ‖h x‖)
    {t : ℝ} (ht : 0 < t) :
    rearrangement μ f (2 * t) ≤ rearrangement μ g t + rearrangement μ h t := by
  by_cases hgt : rearrangement μ g t = ∞
  · simp [hgt]
  by_cases hht : rearrangement μ h t = ∞
  · simp [hht]
  let c := (rearrangement μ g t).toReal
  let d := (rearrangement μ h t).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hc' : ENNReal.ofReal c = rearrangement μ g t := ENNReal.ofReal_toReal hgt
  have hd' : ENNReal.ofReal d = rearrangement μ h t := ENNReal.ofReal_toReal hht
  have hgc : distribution μ g c ≤ ENNReal.ofReal t := by
    rw [← not_lt, ← lt_rearrangement_iff hg ht hc, hc']
    exact lt_irrefl _
  have hhd : distribution μ h d ≤ ENNReal.ofReal t := by
    rw [← not_lt, ← lt_rearrangement_iff hh ht hd, hd']
    exact lt_irrefl _
  have hdist : distribution μ f (c + d) ≤ ENNReal.ofReal (2 * t) := by
    have hu : ∀ᵐ x ∂μ, x ∈ {x | c + d < ‖f x‖} →
        x ∈ {x | c < ‖g x‖} ∪ {x | d < ‖h x‖} := by
      filter_upwards [hle] with x hx hxf
      simp only [mem_ofPred_eq, mem_union] at hxf ⊢
      by_contra! hnot
      linarith [hnot.1, hnot.2]
    calc
      _ ≤ μ ({x | c < ‖g x‖} ∪ {x | d < ‖h x‖}) := measure_mono_ae hu
      _ ≤ distribution μ g c + distribution μ h d := measure_union_le _ _
      _ ≤ ENNReal.ofReal t + ENNReal.ofReal t := add_le_add hgc hhd
      _ = _ := by rw [← ENNReal.ofReal_add ht.le ht.le, two_mul]
  calc
    _ ≤ ENNReal.ofReal (c + d) := by
      apply sInf_le
      exact ⟨c + d, ⟨add_nonneg hc hd, hdist⟩, rfl⟩
    _ = _ := by rw [ENNReal.ofReal_add hc hd, hc', hd']

private def clipped [NormedSpace ℝ E] (f : X → E) (k : ℝ) : X → E :=
  fun x => min 1 (k / ‖f x‖) • f x

private theorem clipped_measurable [NormedSpace ℝ E] (hf : AEStronglyMeasurable f μ)
    (k : ℝ) : AEStronglyMeasurable (clipped f k) μ := by
  have hm : AEStronglyMeasurable (fun x => min 1 (k / ‖f x‖)) μ :=
    (aemeasurable_const.min (aemeasurable_const.div hf.norm.aemeasurable)).aestronglyMeasurable
  exact hm.smul hf

omit [MeasurableSpace X] in
private theorem norm_clipped [NormedSpace ℝ E] {k : ℝ} (hk : 0 ≤ k) (x : X) :
    ‖clipped f k x‖ = min k ‖f x‖ := by
  by_cases hfx : f x = 0
  · simp [clipped, hfx, hk]
  have hn : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
  have hm : 0 ≤ min 1 (k / ‖f x‖) := le_min zero_le_one (div_nonneg hk hn.le)
  rw [clipped, norm_smul, Real.norm_of_nonneg hm, min_mul_of_nonneg _ _ hn.le, one_mul,
    div_mul_cancel₀ _ hn.ne', min_comm]

omit [MeasurableSpace X] in
private theorem norm_excess [NormedSpace ℝ E] {k : ℝ} (hk : 0 ≤ k) (x : X) :
    ‖(f - clipped f k) x‖ = max (‖f x‖ - k) 0 := by
  have hnonneg : 0 ≤ min 1 (k / ‖f x‖) :=
    le_min zero_le_one (div_nonneg hk (norm_nonneg _))
  have hone : min 1 (k / ‖f x‖) ≤ 1 := min_le_left _ _
  calc
    _ = ‖(1 - min 1 (k / ‖f x‖)) • f x‖ := by rw [sub_smul, one_smul]; rfl
    _ = ‖f x‖ - min k ‖f x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hone), sub_mul, one_mul]
      congr 1
      simpa only [clipped, norm_smul, Real.norm_of_nonneg hnonneg] using
        (norm_clipped (f := f) hk x)
    _ = _ := by
      rcases le_total k ‖f x‖ with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]

private theorem rearrangement_excess_zero [NormedSpace ℝ E]
    (hf : AEStronglyMeasurable f μ) {v : ℝ}
    (hfin : rearrangement μ f (Real.exp v) ≠ ∞) {x : ℝ} (hx : v ≤ x) :
    rearrangement μ (f - clipped f (rearrangement μ f (Real.exp v)).toReal)
      (Real.exp x) = 0 := by
  let k := (rearrangement μ f (Real.exp v)).toReal
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hD : distribution μ f k ≤ ENNReal.ofReal (Real.exp v) := by
    rw [← not_lt, ← lt_rearrangement_iff hf.norm.aemeasurable (Real.exp_pos v) hk,
      ENNReal.ofReal_toReal hfin]
    exact lt_irrefl _
  apply le_antisymm _ zero_le
  refine sInf_le ⟨0, ⟨le_rfl, ?_⟩, ENNReal.ofReal_zero⟩
  calc
    distribution μ (f - clipped f k) 0 ≤ distribution μ f k := by
      refine measure_mono fun y hy => ?_
      change 0 < ‖(f - clipped f k) y‖ at hy
      rw [norm_excess hk, lt_max_iff, lt_self_iff_false, or_false, sub_pos] at hy
      exact hy
    _ ≤ ENNReal.ofReal (Real.exp v) := hD
    _ ≤ ENNReal.ofReal (Real.exp x) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)


private def kernel (s : Set ℝ) (d : ℝ) : Measure ℝ :=
  (volume.restrict s).withDensity (weight d)

private theorem kernel_mass (s : Set ℝ) (d : ℝ) :
    kernel s d univ = ∫⁻ u in s, weight d u := by
  simp [kernel, withDensity_apply]

private theorem finite_kernel_Ici {d : ℝ} (hd : d < 0) :
    kernel (Ici 0) d univ < ∞ := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (d * x)) (Ioi 0) := by
    simpa only [neg_neg] using exp_neg_integrableOn_Ioi 0 (neg_pos.mpr hd)
  have hi' : IntegrableOn (fun x : ℝ => Real.exp (d * x)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by norm_num)).mpr hi
  rw [kernel_mass]
  exact (lintegral_mono fun _ => Real.ofReal_le_enorm _).trans_lt hi'.2

private theorem finite_kernel_Iio {d : ℝ} (hd : 0 < d) :
    kernel (Iio 0) d univ < ∞ := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-d * x)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hd
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))).mpr hi
  have hi' : IntegrableOn (fun x : ℝ => Real.exp (d * x)) (Iio 0) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
      ext x
      change 0 < -x ↔ x < 0
      exact neg_pos
    change IntegrableOn (fun x : ℝ => Real.exp (-d * -x))
      ((fun x : ℝ => -x) ⁻¹' Ioi 0) at h
    simpa only [hpre, mul_neg, neg_mul, neg_neg] using h
  rw [kernel_mass]
  exact (lintegral_mono fun _ => Real.ofReal_le_enorm _).trans_lt hi'.2

private def average (ρ : Measure ℝ) (F : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, F (x + u) ∂ρ

private theorem average_le_of_bound (ρ : Measure ℝ) {F : ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (hF : ∀ x, F x ≤ B) (x : ℝ) :
    average ρ F x ≤ ρ univ * B := by
  rw [mul_comm, ← lintegral_const]
  exact lintegral_mono fun u => hF (x + u)

private theorem lintegral_translate (s : Set ℝ) (hs : MeasurableSet s)
    (v : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x in (fun u => v + u) '' s, F x) = ∫⁻ u in s, F (v + u) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun x _ => ((hasDerivAt_id x).const_add v).hasDerivWithinAt)
    (fun _ _ _ _ h => add_left_cancel h) F
  simpa using h

private theorem image_translate_Iio (v : ℝ) :
    (fun u => v + u) '' Iio 0 = Iio v := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (add_lt_add_iff_left v).mpr hu |>.trans_eq (add_zero v)
  · intro hx
    exact ⟨x - v, by exact sub_neg.mpr (show x < v from hx), by ring⟩

private theorem image_translate_Ici (v : ℝ) :
    (fun u => v + u) '' Ici 0 = Ici v := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (add_zero v).symm.trans_le ((add_le_add_iff_left v).mpr hu)
  · intro hx
    exact ⟨x - v, by exact sub_nonneg.mpr (show v ≤ x from hx), by ring⟩

private theorem weight_mul_endpoint (a c v u : ℝ) :
    weight (a - c) v * weight c (v + u) =
      weight (c - a) u * weight a (v + u) := by
  unfold weight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem weighted_translate_profile (a c v : ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    weight (a - c) v * (∫⁻ x in (fun u => v + u) '' s, profile μ c f x) =
      average (kernel s (c - a)) (profile μ a f) v := by
  have hm : Measurable (fun u => profile μ c f (v + u)) :=
    (measurable_profile μ c f).comp (measurable_const.add measurable_id)
  rw [lintegral_translate s hs, ← lintegral_const_mul _ hm]
  unfold average kernel
  have hm' : Measurable (fun u => profile μ a f (v + u)) :=
    (measurable_profile μ a f).comp (measurable_const.add measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_weight _) hm']
  apply lintegral_congr
  intro u
  simp only [profile, Pi.mul_apply, ← mul_assoc]
  rw [weight_mul_endpoint]

private theorem weighted_translate_constant (a c v : ℝ) :
    weight (a - c) v * (∫⁻ x in Iio v, weight c x *
      rearrangement μ f (Real.exp v)) =
      kernel (Iio 0) c univ * profile μ a f v := by
  have hm : Measurable (fun u => weight c (v + u) * rearrangement μ f (Real.exp v)) :=
    ((measurable_weight c).comp (measurable_const.add measurable_id)).mul_const _
  rw [← image_translate_Iio v, lintegral_translate _ measurableSet_Iio,
    ← lintegral_const_mul _ hm,
    kernel_mass, ← lintegral_mul_const _ (measurable_weight c)]
  apply lintegral_congr
  intro u
  rw [weight_add_argument, profile, ← mul_assoc, ← mul_assoc, ← weight_add_exponent]
  have h : a - c + c = a := by ring
  rw [h]
  ac_rfl

/-- The excess is supported below the cutoff scale in rearrangement coordinates.
The clipped part is bounded by the cutoff there and by the original rearrangement above it. -/
private theorem endpoint_clipping_estimates [NormedSpace ℝ E]
    (hf : AEStronglyMeasurable f μ) {a₀ a a₁ v : ℝ} (ha₀ : a₀ ≠ 0)
    (hfin : rearrangement μ f (Real.exp v) ≠ ∞) :
    let k := (rearrangement μ f (Real.exp v)).toReal
    let h := clipped f k
    let g := f - h
    weight (a - a₀) v * size μ a₀ 1 g ≤
      average (kernel (Iio 0) (a₀ - a)) (profile μ a f) v ∧
    weight (a - a₁) v * size μ a₁ 1 h ≤
      if a₁ = 0 then profile μ a f v
      else kernel (Iio 0) a₁ univ * profile μ a f v +
        average (kernel (Ici 0) (a₁ - a)) (profile μ a f) v := by
  dsimp only
  let k := (rearrangement μ f (Real.exp v)).toReal
  let h := clipped f k
  let g := f - h
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hk' : ENNReal.ofReal k = rearrangement μ f (Real.exp v) := ENNReal.ofReal_toReal hfin
  have hclip (y : X) : ‖h y‖ ≤ k := by
    rw [norm_clipped hk]
    exact min_le_left _ _
  have hh (y : X) : ‖h y‖ ≤ ‖f y‖ := by
    rw [norm_clipped hk]
    exact min_le_right _ _
  have hg (y : X) : ‖g y‖ ≤ ‖f y‖ := by
    rw [norm_excess hk]
    exact max_le (sub_le_self _ hk) (norm_nonneg _)
  constructor
  · change weight (a - a₀) v * size μ a₀ 1 g ≤ _
    rw [lorentzSize_one_eq_log_lintegral μ g ha₀,
      ← weighted_translate_profile (μ := μ) (f := f) a a₀ v _ measurableSet_Iio,
      image_translate_Iio]
    apply mul_le_mul_right
    calc
      (∫⁻ x, profile μ a₀ g x) = ∫⁻ x in Iio v, profile μ a₀ g x := by
        rw [← lintegral_indicator measurableSet_Iio]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ Iio v
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          change weight a₀ x *
            rearrangement μ (f - clipped f k) (Real.exp x) = 0
          rw [rearrangement_excess_zero hf hfin (le_of_not_gt (show ¬x < v from hx)), mul_zero]
      _ ≤ _ := lintegral_mono fun x => mul_le_mul_right
        (rearrangement_le_of_ae_norm_mono (ae_of_all μ hg) (Real.exp x)) _
  · change weight (a - a₁) v * size μ a₁ 1 h ≤ _
    by_cases hz : a₁ = 0
    · subst a₁
      simp only [sub_zero, ite_true]
      rw [size, ite_eq_left rfl]
      change weight a v * essSup (fun y => ENNReal.ofReal ‖h y‖) μ ≤ _
      rw [profile, ← hk']
      exact mul_le_mul_right (essSup_le_of_ae_le _ (ae_of_all μ fun y =>
        ENNReal.ofReal_le_ofReal (hclip y)) isCobounded_le_of_bot) _
    · rw [ite_eq_right hz, lorentzSize_one_eq_log_lintegral μ h hz,
        ← weighted_translate_constant (μ := μ) (f := f) a a₁ v,
        ← weighted_translate_profile (μ := μ) (f := f) a a₁ v _ measurableSet_Ici,
        image_translate_Ici, ← mul_add]
      apply mul_le_mul_right
      conv_lhs =>
        rw [← Measure.restrict_univ (μ := volume), ← Iio_union_Ici (a := v),
          lintegral_union measurableSet_Ici (Iio_disjoint_Ici le_rfl)]
      exact add_le_add
        (lintegral_mono fun x => mul_le_mul_right
          ((rearrangement_le_of_ae_norm_le hk (ae_of_all μ hclip)).trans_eq hk') _)
        (lintegral_mono fun x => mul_le_mul_right
          (rearrangement_le_of_ae_norm_mono (ae_of_all μ hh) (Real.exp x)) _)


private theorem clipping_memLorentz [NormedSpace ℝ E] {a₀ a a₁ v : ℝ} {r : ℝ≥0∞}
    (h₁ : 0 ≤ a₁) (hla : a₁ < a) (hau : a < a₀) (h₀ : a₀ ≤ 1)
    (hr : 1 ≤ r) (hf : MemLorentz μ a r f) :
    let h := clipped f (rearrangement μ f (Real.exp v)).toReal
    MemLorentz μ a₀ 1 (f - h) ∧ MemLorentz μ a₁ 1 h := by
  dsimp only
  let h := clipped f (rearrangement μ f (Real.exp v)).toReal
  have ha := h₁.trans_lt hla
  have ha' := hau.le.trans h₀
  have hfin := (rearrangement_lt_top_of_memLorentz (x := v) ha ha' hr hf).ne
  have he := endpoint_clipping_estimates (a₁ := a₁) (a := a) (a₀ := a₀) hf.1
    (ha.trans hau).ne' hfin
  let B := 4 * size μ a r f
  have hB : B < ∞ := ENNReal.mul_lt_top (by norm_num) hf.2
  have hF (x : ℝ) : profile μ a f x ≤ B :=
    profile_le_four_mul_size hf.1 ha ha' hr
  have havg₀ : average (kernel (Iio 0) (a₀ - a)) (profile μ a f) v < ∞ :=
    (average_le_of_bound _ hF _).trans_lt (ENNReal.mul_lt_top (finite_kernel_Iio
      (sub_pos.mpr hau)) hB)
  have havg₁ : average (kernel (Ici 0) (a₁ - a)) (profile μ a f) v < ∞ :=
    (average_le_of_bound _ hF _).trans_lt (ENNReal.mul_lt_top (finite_kernel_Ici
      (sub_neg.mpr hla)) hB)
  have hh : AEStronglyMeasurable h μ := clipped_measurable hf.1 _
  have fin_of_mul (c z : ℝ) {L : ℝ≥0∞} (hL : weight c z * L < ∞) : L < ∞ := by
    by_contra! ht
    rw [eq_top_iff.mpr ht, ENNReal.mul_top (weight_pos c z).ne'] at hL
    exact lt_irrefl _ hL
  refine ⟨⟨hf.1.sub hh, fin_of_mul _ _ (he.1.trans_lt havg₀)⟩, ⟨hh, fin_of_mul (a - a₁) v ?_⟩⟩
  refine he.2.trans_lt ?_
  by_cases hz : a₁ = 0
  · rw [ite_eq_left hz]
    exact (hF v).trans_lt hB
  · rw [ite_eq_right hz]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
      (finite_kernel_Iio (lt_of_le_of_ne h₁ (Ne.symm hz))) ((hF v).trans_lt hB), havg₁⟩

/-- Intermediate Lorentz functions admit an a.e. decomposition in the endpoint couple. -/
theorem lorentz_sum_membership : LorentzSumMembership := by
  intro X 𝕜 _ _ μ _ a₀ a a₁ r h₁ hla hau h₀ hr f hf
  let h := clipped f (rearrangement μ f (Real.exp 0)).toReal
  have hm := clipping_memLorentz (v := 0) h₁ hla hau h₀ hr hf
  exact ⟨f - h, h, hm.1, hm.2, ae_of_all μ fun x => (sub_add_cancel (f x) (h x)).symm⟩

private theorem measurable_average (ρ : Measure ℝ) [SFinite ρ] {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) : Measurable (average ρ F) :=
  (hF.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'

private theorem eLpNorm_translate {F : ℝ → ℝ≥0∞} (hF : Measurable F) (v : ℝ)
    (r : ℝ≥0∞) :
    eLpNorm (fun x => F (x + v)) r volume = eLpNorm F r volume :=
  eLpNorm_comp_measurePreserving hF.aestronglyMeasurable
    (measurePreserving_add_right volume v)

/-- Hölder on the probability measure and Tonelli give the finite-exponent bound.
Translation invariance and Fubini give the essential-supremum bound. -/
private theorem eLpNorm_average_prob_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (average ρ F) r volume ≤ eLpNorm F r volume := by
  have hG := measurable_average ρ hF
  by_cases ht : r = ∞
  · subst r
    rw [eLpNorm_exponent_top hG.aestronglyMeasurable,
      eLpNorm_exponent_top hF.aestronglyMeasurable]
    change essSup (average ρ F) volume ≤ essSup F volume
    let B := essSup F volume
    have hb : ∀ᵐ x ∂volume, ∀ᵐ u ∂ρ, F (x + u) ≤ B := by
      have hm : Measurable (fun p : ℝ × ℝ => F (p.1 + p.2)) :=
        hF.comp (measurable_fst.add measurable_snd)
      have hs : MeasurableSet {p : ℝ × ℝ | F (p.1 + p.2) ≤ B} :=
        measurableSet_le hm measurable_const
      rw [Measure.ae_ae_comm (μ := volume) (ν := ρ)
        (p := fun x u : ℝ => F (x + u) ≤ B) hs]
      exact ae_of_all ρ fun u =>
        (measurePreserving_add_right volume u).quasiMeasurePreserving.ae
          (ENNReal.ae_le_essSup F)
    apply essSup_le_of_ae_le _ _ isCobounded_le_of_bot
    filter_upwards [hb] with x hx
    exact (lintegral_mono_ae hx).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hR : 0 < r.toReal := ENNReal.toReal_pos hr0 ht
    have hp : ∀ x, average ρ F x ^ r.toReal ≤ ∫⁻ u, F (x + u) ^ r.toReal ∂ρ := by
      intro x
      have hm : Measurable (fun u => F (x + u)) :=
        hF.comp (measurable_const.add measurable_id)
      have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := ρ)
        (f := fun u => F (x + u)) hr
      rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ht hm.aestronglyMeasurable] at h
      simpa only [average, enorm_eq_self, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hR.ne',
        ENNReal.rpow_one] using ENNReal.rpow_le_rpow h hR.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ht hG.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ht hF.aestronglyMeasurable]
    simp only [enorm_eq_self]
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hR.le)
    refine (lintegral_mono hp).trans_eq ?_
    have hm : Measurable (fun z : ℝ × ℝ => F (z.1 + z.2) ^ r.toReal) := by
      exact (hF.comp (measurable_fst.add measurable_snd)).pow_const _
    rw [lintegral_lintegral_swap (f := fun x u => F (x + u) ^ r.toReal) hm.aemeasurable]
    have he (u : ℝ) : (∫⁻ x, F (x + u) ^ r.toReal) = ∫⁻ x, F x ^ r.toReal :=
      (measurePreserving_add_right volume u).lintegral_comp (hF.pow_const _)
    simp_rw [he, lintegral_const, measure_univ, mul_one]

private theorem eLpNorm_average_le (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (average ρ F) r volume ≤ ρ univ * eLpNorm F r volume := by
  by_cases hzero : ρ = 0
  · subst ρ
    have he : average (0 : Measure ℝ) F = 0 := by ext x; simp [average]
    simp [he]
  let m := ρ univ
  have hm₀ : m ≠ 0 := fun h => hzero (Measure.measure_univ_eq_zero.mp h)
  have hmTop : m ≠ ∞ := (measure_lt_top ρ univ).ne
  let σ : Measure ℝ := m⁻¹ • ρ
  have hσ : IsProbabilityMeasure σ := ⟨by
    change m⁻¹ * m = 1
    exact ENNReal.inv_mul_cancel hm₀ hmTop⟩
  have he : m • σ = ρ := by
    change m • (m⁻¹ • ρ) = ρ
    rw [smul_smul, ENNReal.mul_inv_cancel hm₀ hmTop, one_smul]
  have he' : average ρ F = fun x => m * average σ F x := by
    ext x
    conv_lhs => rw [← he]
    simp [average, lintegral_smul_measure]
  rw [he', eLpNorm_const_mul_ennreal (measurable_average σ hF).aestronglyMeasurable]
  exact mul_le_mul_right (eLpNorm_average_prob_le σ hF hr) _

private theorem eLpNorm_scale_argument {F : ℝ → ℝ≥0∞} (hF : Measurable F) {κ : ℝ}
    (hκ : κ ≠ 0) (r : ℝ≥0∞) :
    eLpNorm (fun x => F (κ * x)) r volume =
      ENNReal.ofReal |κ⁻¹| ^ (1 / r).toReal * eLpNorm F r volume := by
  have hp : MeasurePreserving (fun x => κ * x) volume
      (ENNReal.ofReal |κ⁻¹| • (volume : Measure ℝ)) :=
    ⟨measurable_const.mul measurable_id, Real.map_volume_mul_left hκ⟩
  exact (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hp).trans
    (eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr
      (abs_pos.mpr (inv_ne_zero hκ))).ne' _ _ _)


private theorem memLorentz_zero (μ : Measure X) (a : ℝ) :
    MemLorentz μ a 1 (0 : X → E) := by
  refine ⟨aestronglyMeasurable_zero, ?_⟩
  by_cases ha : a = 0
  · rw [size, ite_eq_left ha]
    change essSup (fun x : X => ENNReal.ofReal ‖(0 : X → E) x‖) μ < ∞
    apply lt_of_le_of_lt _ ENNReal.zero_lt_top
    exact essSup_le_of_ae_le 0 (ae_of_all μ fun _ => by simp) isCobounded_le_of_bot
  · rw [lorentzSize_one_eq_log_lintegral μ (0 : X → E) ha]
    have hzero (x : ℝ) : profile μ a (0 : X → E) x = 0 := by
      have hz : rearrangement μ (0 : X → E) (Real.exp x) ≤ ENNReal.ofReal 0 :=
        rearrangement_le_of_ae_norm_le le_rfl (ae_of_all μ fun _ => by simp)
      rw [ENNReal.ofReal_zero] at hz
      simp [profile, le_antisymm hz zero_le]
    simp [hzero]

private theorem sumDomain_of_left {a₀ a₁ : ℝ} (hf : MemLorentz μ a₀ 1 f) :
    sumDomain μ a₀ a₁ f :=
  ⟨f, 0, hf, memLorentz_zero μ a₁, by rw [add_zero]⟩

private theorem sumDomain_of_right {a₀ a₁ : ℝ} (hf : MemLorentz μ a₁ 1 f) :
    sumDomain μ a₀ a₁ f :=
  ⟨0, f, memLorentz_zero μ a₀, hf, by rw [zero_add]⟩

open ExpandedFA.Interpolation.MarcinkiewiczSpec (SublinearOn)

private theorem rearrangement_sublinear {Y 𝕜 : Type*}
    [MeasurableSpace Y] [RCLike 𝕜]
    {ν : Measure Y} {a₀ a₁ : ℝ} {T : (X → 𝕜) → Y → 𝕜}
    (hT : SublinearOn μ ν (sumDomain μ a₀ a₁) T) {f g h : X → 𝕜}
    (hg : MemLorentz μ a₀ 1 g) (hh : MemLorentz μ a₁ 1 h)
    (he : f =ᵐ[μ] g + h) {t : ℝ} (ht : 0 < t) :
    rearrangement ν (T f) (2 * t) ≤
      rearrangement ν (T g) t + rearrangement ν (T h) t := by
  have hgd := sumDomain_of_left (a₁ := a₁) hg
  have hhd := sumDomain_of_right (a₀ := a₀) hh
  have hfg := hT.congr f (g + h) ⟨g, h, hg, hh, he⟩ ⟨g, h, hg, hh, .rfl⟩ he
  rw [rearrangement_congr_ae hfg]
  exact rearrangement_le_add (hT.measurable g hgd).norm.aemeasurable
    (hT.measurable h hhd).norm.aemeasurable (hT.add_le g h hgd hhd) ht

private theorem weight_mul_profile_le {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {ν : Measure Y} {f : Y → E} (hf : AEStronglyMeasurable f ν)
    {d b x : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) {B : ℝ≥0∞}
    (hB : size ν d ∞ f ≤ B) :
    weight b x * rearrangement ν f (Real.exp x) ≤ weight (b - d) x * B := by
  have hw : weight b x = weight (b - d) x * weight d x := by
    rw [← weight_add_exponent, sub_add_cancel]
  rw [hw, mul_assoc]
  exact mul_le_mul_right ((profile_le_weakEndpoint (x := x) hf hd hd').trans hB) _

set_option maxHeartbeats 800000 in
/-- Off-diagonal Lorentz interpolation for a common sublinear operator.
The factor from dilating the logarithmic coordinate uses the absolute Jacobian,
so the same proof applies in both orders of the output exponents. -/
theorem offDiagonal_lorentz_interpolation : OffDiagonalInterpolation := by
  intro a₀ a₁ b₀ b₁ θ r M₀ M₁ ha₁ ha₁₀ ha₀ hb₀ hb₀' hb₁ hb₁' hbd hθ hθ' hr
  let a := (1 - θ) * a₀ + θ * a₁
  let b := (1 - θ) * b₀ + θ * b₁
  change ∃ C : ℝ≥0, _
  have haₗ : a₁ < a := by
    dsimp [a]
    nlinarith [mul_pos (sub_pos.mpr hθ') (sub_pos.mpr ha₁₀)]
  have haᵤ : a < a₀ := by
    dsimp [a]
    nlinarith [mul_pos hθ (sub_pos.mpr ha₁₀)]
  have ha : 0 < a := ha₁.trans_lt haₗ
  have ha' : a ≤ 1 := haᵤ.le.trans ha₀
  have hb : 0 < b := by
    dsimp [b]
    rcases lt_or_gt_of_ne hbd with h | h
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hθ'.le) hb₀) (mul_pos hθ (hb₀.trans_lt h))
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr hθ') (hb₁.trans_lt h)) (mul_nonneg hθ.le hb₁)
  let κ := (b₀ - b₁) / (a₀ - a₁)
  have hκ : κ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hbd) (sub_ne_zero.mpr ha₁₀.ne')
  have hkMul : (a₀ - a₁) * κ = b₀ - b₁ := by
    dsimp [κ]
    field_simp
  have hκ₀ : b - b₀ = (a - a₀) * κ := by
    calc
      b - b₀ = -θ * (b₀ - b₁) := by dsimp [b]; ring
      _ = -θ * ((a₀ - a₁) * κ) := by rw [hkMul]
      _ = _ := by dsimp [a]; ring
  have hκ₁ : b - b₁ = (a - a₁) * κ := by
    calc
      b - b₁ = (1 - θ) * (b₀ - b₁) := by dsimp [b]; ring
      _ = (1 - θ) * ((a₀ - a₁) * κ) := by rw [hkMul]
      _ = _ := by dsimp [a]; ring
  let ρ₀ := kernel (Iio 0) (a₀ - a)
  let ρ₁ := kernel (Ici 0) (a₁ - a)
  let m : ℝ≥0∞ := if a₁ = 0 then 1 else kernel (Iio 0) a₁ univ
  have hm : m < ∞ := by
    by_cases hz : a₁ = 0
    · simp [m, hz]
    · simpa only [m, ite_eq_right hz] using
        finite_kernel_Iio (lt_of_le_of_ne ha₁ (Ne.symm hz))
  have hρ₀ : ρ₀ univ < ∞ := finite_kernel_Iio (sub_pos.mpr haᵤ)
  have hρ₁ : ρ₁ univ < ∞ := finite_kernel_Ici (sub_neg.mpr haₗ)
  let : IsFiniteMeasure ρ₀ := ⟨hρ₀⟩
  let : IsFiniteMeasure ρ₁ := ⟨hρ₁⟩
  let J := ENNReal.ofReal |κ⁻¹| ^ (1 / r).toReal
  have hJ : J < ∞ := ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  let K := weight b (Real.log 2)
  let A := K * ((M₀ : ℝ≥0∞) * (J * ρ₀ univ) +
    (M₁ : ℝ≥0∞) * (J * (m + ρ₁ univ)))
  have hA : A < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (weight_ne_top b (Real.log 2)))
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top hJ hρ₀),
       ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top hJ (ENNReal.add_lt_top.mpr ⟨hm, hρ₁⟩))⟩)
  refine ⟨A.toNNReal, ?_⟩
  intro X Y 𝕜 _ _ _ μ ν _ _ T hT hM₀ hM₁ f hf
  have hf' : MemLorentz μ a r f := hf
  have hsum := lorentz_sum_membership μ ha₁ haₗ haᵤ ha₀ hr f hf'
  have hbnd : size ν b r (T f) ≤ A * size μ a r f := by
    rw [lorentzSize_eq_log_eLpNorm ν (T f) hb.ne' hr,
      lorentzSize_eq_log_eLpNorm μ f ha.ne' hr]
    let F := profile μ a f
    let G := profile ν b (T f)
    let L := average ρ₀ F
    let H := (fun v => m * F v) + average ρ₁ F
    have hF : Measurable F := measurable_profile μ a f
    have hG : Measurable G := measurable_profile ν b (T f)
    have hL : Measurable L := measurable_average ρ₀ hF
    have hAve₁ : Measurable (average ρ₁ F) := measurable_average ρ₁ hF
    have hH : Measurable H := (hF.const_mul m).add hAve₁
    have hpoint (x : ℝ) : G (x + Real.log 2) ≤
        K * ((M₀ : ℝ≥0∞) * L (κ * x) + (M₁ : ℝ≥0∞) * H (κ * x)) := by
      let v := κ * x
      let h := clipped f (rearrangement μ f (Real.exp v)).toReal
      let g := f - h
      have hmemb := clipping_memLorentz (v := v) ha₁ haₗ haᵤ ha₀ hr hf'
      have he : f =ᵐ[μ] g + h := ae_of_all μ fun y => (sub_add_cancel (f y) (h y)).symm
      have hunion := rearrangement_sublinear hT hmemb.1 hmemb.2 he (Real.exp_pos x)
      have hfin := (rearrangement_lt_top_of_memLorentz (x := v) ha ha' hr hf').ne
      have hclip := endpoint_clipping_estimates (a₀ := a₀) (a := a) (a₁ := a₁) hf'.1
        (ha.trans haᵤ).ne' hfin
      have hLpoint : weight (a - a₀) v * size μ a₀ 1 g ≤ L v := hclip.1
      have hHpoint : weight (a - a₁) v * size μ a₁ 1 h ≤ H v := by
        refine hclip.2.trans ?_
        by_cases hz : a₁ = 0
        · rw [ite_eq_left hz]
          change F v ≤ m * F v + average ρ₁ F v
          simp only [m, ite_eq_left hz, one_mul]
          exact le_self_add
        · rw [ite_eq_right hz]
          change kernel (Iio 0) a₁ univ * F v + average ρ₁ F v ≤
            m * F v + average ρ₁ F v
          rw [show m = kernel (Iio 0) a₁ univ from ite_eq_right hz]
      have hendpoint₀ := weight_mul_profile_le (b := b) (x := x)
        (hT.measurable g (sumDomain_of_left hmemb.1)) hb₀ hb₀' (hM₀ g hmemb.1)
      have hendpoint₁ := weight_mul_profile_le (b := b) (x := x)
        (hT.measurable h (sumDomain_of_right hmemb.2)) hb₁ hb₁' (hM₁ h hmemb.2)
      have hw (c : ℝ) : weight (c * κ) x = weight c v := by
        dsimp [weight, v]
        rw [mul_assoc]
      rw [hκ₀, hw] at hendpoint₀
      rw [hκ₁, hw] at hendpoint₁
      have hleft : weight b x * rearrangement ν (T g) (Real.exp x) ≤
          (M₀ : ℝ≥0∞) * L v :=
        hendpoint₀.trans (by
          change weight (a - a₀) v * ((M₀ : ℝ≥0∞) * size μ a₀ 1 g) ≤ _
          rw [mul_left_comm]
          exact mul_le_mul_right hLpoint _)
      have hright : weight b x * rearrangement ν (T h) (Real.exp x) ≤
          (M₁ : ℝ≥0∞) * H v :=
        hendpoint₁.trans (by
          change weight (a - a₁) v * ((M₁ : ℝ≥0∞) * size μ a₁ 1 h) ≤ _
          rw [mul_left_comm]
          exact mul_le_mul_right hHpoint _)
      have hexp : Real.exp (x + Real.log 2) = 2 * Real.exp x := by
        rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
      change weight b (x + Real.log 2) * rearrangement ν (T f)
        (Real.exp (x + Real.log 2)) ≤ _
      rw [hexp, weight_add_argument, mul_comm (weight b x), mul_assoc]
      apply mul_le_mul_right
      exact (mul_le_mul_right hunion (weight b x)).trans (by
        rw [mul_add]
        exact add_le_add hleft hright)
    have hLnorm : eLpNorm L r volume ≤ ρ₀ univ * eLpNorm F r volume :=
      eLpNorm_average_le ρ₀ hF hr
    have hHnorm : eLpNorm H r volume ≤ (m + ρ₁ univ) * eLpNorm F r volume := by
      refine (eLpNorm_add_le hr).trans ?_
      rw [eLpNorm_const_mul_ennreal hF.aestronglyMeasurable, add_mul]
      exact add_le_add_right (eLpNorm_average_le ρ₁ hF hr) _
    let L' : ℝ → ℝ≥0∞ := fun x => (M₀ : ℝ≥0∞) * L (κ * x)
    let H' : ℝ → ℝ≥0∞ := fun x => (M₁ : ℝ≥0∞) * H (κ * x)
    have hscale : Measurable (fun x => κ * x) := measurable_const.mul measurable_id
    have hLcomp : Measurable (fun x => L (κ * x)) := hL.comp hscale
    have hHcomp : Measurable (fun x => H (κ * x)) := hH.comp hscale
    have hL' : Measurable L' := hLcomp.const_mul _
    have hH' : Measurable H' := hHcomp.const_mul _
    change eLpNorm G r volume ≤ A * eLpNorm F r volume
    rw [← eLpNorm_translate hG (Real.log 2) r]
    have hmG : Measurable (fun x => G (x + Real.log 2)) :=
      hG.comp (measurable_id.add measurable_const)
    calc
      _ ≤ eLpNorm (fun x => K * (L' + H') x) r volume :=
        eLpNorm_mono_enorm hmG.aestronglyMeasurable hpoint
      _ ≤ K * (eLpNorm L' r volume + eLpNorm H' r volume) := by
        rw [eLpNorm_const_mul_ennreal (hL'.add hH').aestronglyMeasurable]
        exact mul_le_mul_right (eLpNorm_add_le hr) _
      _ ≤ A * eLpNorm F r volume := by
        have hleft : eLpNorm L' r volume ≤
            (M₀ : ℝ≥0∞) * (J * (ρ₀ univ * eLpNorm F r volume)) := by
          unfold L'
          rw [eLpNorm_const_mul_ennreal hLcomp.aestronglyMeasurable,
            eLpNorm_scale_argument hL hκ]
          exact mul_le_mul_right (mul_le_mul_right hLnorm _) _
        have hright : eLpNorm H' r volume ≤
            (M₁ : ℝ≥0∞) * (J * ((m + ρ₁ univ) * eLpNorm F r volume)) := by
          unfold H'
          rw [eLpNorm_const_mul_ennreal hHcomp.aestronglyMeasurable,
            eLpNorm_scale_argument hH hκ]
          exact mul_le_mul_right (mul_le_mul_right hHnorm _) _
        exact (mul_le_mul_right (add_le_add hleft hright) K).trans_eq (by
          simp only [A, mul_assoc, add_mul])
  exact ⟨hsum, ⟨hT.measurable f hsum, hbnd.trans_lt (ENNReal.mul_lt_top hA hf'.2)⟩,
    by simpa only [ENNReal.coe_toNNReal hA.ne] using hbnd⟩

end

end AN06.Interpolation
