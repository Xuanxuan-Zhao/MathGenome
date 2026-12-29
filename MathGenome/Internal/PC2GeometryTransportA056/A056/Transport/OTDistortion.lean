import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDistortion

noncomputable section
open MeasureTheory Set
namespace A056.Transport.Distortion

def s := Specs.A056.Transport.Distortion.s
def admissible := Specs.A056.Transport.Distortion.admissible
def sigma := Specs.A056.Transport.Distortion.sigma
def tau := Specs.A056.Transport.Distortion.tau
def weight := Specs.A056.Transport.Distortion.weight
def modelMeasure := Specs.A056.Transport.Distortion.modelMeasure

@[simp] theorem sigma_zero (κ t : ℝ) : sigma κ t 0 = t := ite_eq_left rfl

@[simp] theorem tau_zero (K N t : ℝ) (ht : 0 ≤ t) : tau K N t 0 = t := by
  change t ^ (1 / N) * sigma (K / (N - 1)) t 0 ^ (1 - 1 / N) = t
  rw [sigma_zero, ← Real.rpow_add' ht, add_sub_cancel, Real.rpow_one]
  rw [add_sub_cancel]
  exact one_ne_zero

theorem modelMeasure_probability (a b N : ℝ) (h : ℝ → ℝ) (hab : a < b) (hN : 1 < N)
    (hc : ContinuousOn h (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ h x)
    (hp : ∀ x ∈ Ioo a b, 0 < h x) : IsProbabilityMeasure (modelMeasure a b N h) := by
  let f : ℝ → ℝ := fun x => h x ^ (N - 1)
  have fc : ContinuousOn f (Icc a b) :=
    hc.rpow_const fun _ _ => Or.inr (sub_nonneg.mpr hN.le)
  have fi : Integrable f (volume.restrict (Icc a b)) := fc.integrableOn_Icc
  have fn : 0 ≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact Real.rpow_nonneg (hn x hx) _
  have pos : 0 < ∫ x in Icc a b, f x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae fn fi).2
    have hv : 0 < volume (Ioo a b) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr hab
    exact hv.trans_le (measure_mono fun x hx =>
      ⟨(Real.rpow_pos_of_pos (hp x hx) (N - 1)).ne', Ioo_subset_Icc_self hx⟩)
  let Z := ∫ x in Icc a b, f x
  have wn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun x => f x / Z := by
    filter_upwards [fn] with x hx
    exact div_nonneg hx pos.le
  constructor
  unfold modelMeasure Specs.A056.Transport.Distortion.modelMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x in Icc a b, ENNReal.ofReal (f x / Z)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (fi.div_const Z) wn, integral_div]
  exact (congrArg ENNReal.ofReal (div_self pos.ne')).trans ENNReal.ofReal_one

end A056.Transport.Distortion
