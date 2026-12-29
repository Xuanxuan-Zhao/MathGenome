import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntervalDensityBound
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSineModel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open MeasureTheory Set Filter
open scoped Topology
namespace A056.Transport
open Specs.A056.Transport.Distortion

private theorem powerComparison {a b α κ : ℝ} {h : ℝ → ℝ}
    (ha : 0 < α) (ha' : α ≤ 1)
    (hp : ∀ x ∈ Ioo a b, 0 < h x) (hc : ContDiffOn ℝ 2 h (Ioo a b))
    (hi : ∀ x ∈ Ioo a b, deriv (deriv h) x + κ * h x ≤ 0)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    deriv (deriv (fun y => h y ^ α)) x + α * κ * h x ^ α ≤ 0 := by
  have D (y : ℝ) (hy : y ∈ Ioo a b) :=
    (hc.differentiableOn (by norm_num) y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)
  have hc' : ContDiffOn ℝ 1 (deriv h) (Ioo a b) :=
    hc.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have D' := (hc'.differentiableOn one_ne_zero x hx).differentiableAt
    (isOpen_Ioo.mem_nhds hx)
  have he : deriv (fun y => h y ^ α) =ᶠ[𝓝 x]
      fun y => deriv h y * α * h y ^ (α - 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact deriv_rpow_const (D y hy) (Or.inl (hp y hy).ne')
  have hz := hp x hx
  have hd := (D'.hasDerivAt.mul_const α).mul
    ((D x hx).hasDerivAt.rpow_const (p := α - 1) (Or.inl hz.ne'))
  have eq : h x ^ (α - 1) * h x = h x ^ α := by
    rw [Real.rpow_sub_one hz.ne', div_mul_cancel₀ _ hz.ne']
  rw [he.deriv_eq]
  erw [hd.deriv]
  refine le_trans (b := α * h x ^ (α - 1) * (deriv (deriv h) x + κ * h x) +
      α * (α - 1) * h x ^ (α - 1 - 1) * (deriv h x)^2) ?_ ?_
  · apply le_of_eq
    rw [← eq]
    ring
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ha.le (Real.rpow_nonneg hz.le _)) (hi x hx))
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr ha'))
        (Real.rpow_nonneg hz.le _)) (sq_nonneg _))

theorem finiteModel : IntervalSpec.finiteModel := by
  intro a b K N h hab hn hl hc hnn hp hd hi M hnm
  let α := (N - 1) / (M - 1)
  let g := fun x => h x ^ α
  have hm := hn.trans_le hnm
  have pn := sub_pos.mpr hn
  have pm := sub_pos.mpr hm
  have ha : 0 < α := div_pos pn pm
  have ha' : α ≤ 1 := (div_le_one pm).mpr (sub_le_sub_right hnm 1)
  have len : 0 < K/(M-1) → b-a ≤ Real.pi / Real.sqrt (K/(M-1)) := by
    intro hk
    have hK : 0 < K := (div_pos_iff_of_pos_right pm).mp hk
    have le := div_le_div_of_nonneg_left hK.le pn (sub_le_sub_right hnm 1)
    exact (hl (hk.trans_le le)).trans (div_le_div_of_nonneg_left Real.pi_pos.le
      (Real.sqrt_pos.mpr hk) (Real.sqrt_le_sqrt le))
  have gi : ∀ x ∈ Ioo a b, deriv (deriv g) x + K/(M-1) * g x ≤ 0 := by
    have e : K/(M-1) = α * (K/(N-1)) := by
      unfold α
      field_simp
    rw [e]
    exact powerComparison ha ha' hp hd hi
  have poweq : EqOn (fun x => g x ^ (M-1)) (fun x => h x ^ (N-1)) (Icc a b) := by
    intro x hx
    change (h x ^ ((N-1)/(M-1))) ^ (M-1) = h x ^ (N-1)
    rw [← Real.rpow_mul (hnn x hx), div_mul_cancel₀ _ pm.ne']
  have we : EqOn (weight a b M g) (weight a b N h) (Icc a b) := by
    intro x hx
    unfold weight
    exact congrArg₂ (· / ·) (poweq hx) (setIntegral_congr_fun measurableSet_Icc poweq)
  have me : modelMeasure a b M g = modelMeasure a b N h := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact congrArg ENNReal.ofReal (we hx)
  refine ⟨len, gi, we, me, ?_⟩
  rw [← me]
  exact (intervalDensityBound a b K M g hab hm len
    (hc.rpow_const fun _ _ => Or.inr ha.le)
    (fun x hx => Real.rpow_nonneg (hnn x hx) _)
    (fun x hx => Real.rpow_pos_of_pos (hp x hx) _)
    (hd.rpow_const_of_ne fun x hx => (hp x hx).ne') gi).2.2.2.2.2

theorem sineFiniteModel : IntervalSpec.sineFiniteModel := by
  refine ⟨SineModel.model, ?_⟩
  intro K N hk hn
  obtain ⟨hl, hc, hnn, hp, hd, he, _⟩ := SineModel.model K N hk hn
  exact finiteModel 0 _ K N _ hl hn (fun _ => by rw [sub_zero]; exact le_rfl)
    hc hnn hp hd (fun x hx => (he x hx).le)

end A056.Transport
