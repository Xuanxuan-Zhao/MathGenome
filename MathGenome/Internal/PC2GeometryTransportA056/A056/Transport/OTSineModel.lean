import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTSineModel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDistortion

noncomputable section
open MeasureTheory Set
namespace A056.Transport.SineModel

def length := Specs.A056.Transport.SineModel.length
def h := Specs.A056.Transport.SineModel.h
def w := Specs.A056.Transport.SineModel.w
def m := Specs.A056.Transport.SineModel.m

theorem model (K N : ℝ) (hK : 0 < K) (hN : 1 < N) :
    0 < length K N ∧
    ContinuousOn (h K N) (Icc 0 (length K N)) ∧
    (∀ x ∈ Icc 0 (length K N), 0 ≤ h K N x) ∧
    (∀ x ∈ Ioo 0 (length K N), 0 < h K N x) ∧
    ContDiffOn ℝ 2 (h K N) (Ioo 0 (length K N)) ∧
    (∀ x ∈ Ioo 0 (length K N), deriv (deriv (h K N)) x + K / (N - 1) * h K N x = 0) ∧
    IsProbabilityMeasure (m K N) ∧ w K N 0 = 0 ∧ w K N (length K N) = 0 := by
  let c := Real.sqrt (K / (N - 1))
  have hk : 0 < K / (N - 1) := div_pos hK (sub_pos.mpr hN)
  have hc : 0 < c := Real.sqrt_pos.2 hk
  have hl : 0 < length K N := div_pos Real.pi_pos hc
  have he : c * length K N = Real.pi := mul_div_cancel₀ _ hc.ne'
  have smooth : ContDiff ℝ 2 (h K N) :=
    (contDiff_const.mul contDiff_id).sin
  have hn : ∀ x ∈ Icc 0 (length K N), 0 ≤ h K N x := by
    intro x hx
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hc.le hx.1)
      ((mul_le_mul_of_nonneg_left hx.2 hc.le).trans_eq he)
  have hp : ∀ x ∈ Ioo 0 (length K N), 0 < h K N x := by
    intro x hx
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hc hx.1)
      ((mul_lt_mul_of_pos_left hx.2 hc).trans_eq he)
  have hw : ∀ x, h K N x = 0 → w K N x = 0 := by
    intro x hx
    change h K N x ^ (N - 1) / (∫ y in Icc 0 (length K N), h K N y ^ (N - 1)) = 0
    rw [hx, Real.zero_rpow (sub_pos.mpr hN).ne', zero_div]
  refine ⟨hl, smooth.continuous.continuousOn, hn, hp, smooth.contDiffOn, ?_,
    Distortion.modelMeasure_probability 0 _ N (h K N) hl hN
      smooth.continuous.continuousOn hn hp, hw _ ?_, hw _ ?_⟩
  · intro x _
    have lin (y : ℝ) : HasDerivAt (fun z : ℝ => c * z) c y := by
      simpa using (hasDerivAt_id' y).const_mul c
    have first : deriv (h K N) = fun y => Real.cos (c * y) * c :=
      funext fun y => (lin y).sin.deriv
    rw [first, ((lin x).cos.mul_const c).deriv]
    change -Real.sin (c * x) * c * c + K / (N - 1) * Real.sin (c * x) = 0
    have sq : c * c = K / (N - 1) := Real.mul_self_sqrt hk.le
    rw [mul_assoc, sq, neg_mul, mul_comm (Real.sin _), neg_add_cancel]
  · change Real.sin (c * 0) = 0
    rw [mul_zero, Real.sin_zero]
  · change Real.sin (c * length K N) = 0
    rw [he, Real.sin_pi]

end A056.Transport.SineModel
