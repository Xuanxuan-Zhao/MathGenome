import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LogFields
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

namespace YeChenExp

/-- The pullback of a constant unit coefficient by any logarithm branch
on a disk avoiding zero. -/
theorem pullback_log_constant : Specs.YeChenExp.LogFields.pullback_log_constant_type := by
  intro a r L ω _ hL hexp _ z hz
  have he : (Complex.exp ∘ L) =ᶠ[nhds z] id :=
    Filter.eventually_of_mem (hL.1.mem_nhds hz) hexp
  have hcomp := (Complex.hasDerivAt_exp (L z)).comp z (hL.2 z hz).hasDerivAt
  have hmul : z * deriv L z = 1 := by
    have h : Complex.exp (L z) * deriv L z = 1 :=
      (hcomp.congr_of_eventuallyEq he.symm).deriv.symm.trans (hasDerivAt_id z).deriv
    have hzexp : Complex.exp (L z) = z := hexp hz
    rwa [hzexp] at h
  have hd : deriv L z = z⁻¹ := eq_inv_of_mul_eq_one_right hmul
  change ω * (starRingEnd ℂ (deriv L z) / deriv L z) = ω * (z / starRingEnd ℂ z)
  rw [hd, map_inv₀, inv_div_inv]

/-- The square of a unit vector encodes the real line that it spans. -/
private theorem unit_square_eq_iff (z : ℂ) (hz : z ≠ 0) (u : T) :
    (u : ℂ) ^ 2 = z / starRingEnd ℂ z ↔ ∃ t : ℝ, (u : ℂ) = t • z := by
  have hunorm : ‖(u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hu : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
    rw [Complex.mul_conj', hunorm]
    simp
  have hcu : starRingEnd ℂ (u : ℂ) ≠ 0 := by
    intro h
    simp [h] at hu
  have hcz : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hz
  have hsq : (u : ℂ) ^ 2 = (u : ℂ) / starRingEnd ℂ (u : ℂ) := by
    rw [eq_div_iff hcu, pow_two, mul_assoc, hu, mul_one]
  have hreal : (u : ℂ) ^ 2 = z / starRingEnd ℂ z ↔
      starRingEnd ℂ ((u : ℂ) / z) = (u : ℂ) / z := by
    rw [hsq, map_div₀, div_eq_div_iff hcu hcz, div_eq_div_iff hcz hz, mul_comm z, eq_comm]
  rw [hreal, Complex.conj_eq_iff_real]
  simp only [Complex.real_smul, div_eq_iff hz]

/-- The field with phase `z / conj z` is the radial field. -/
theorem radial_line_coefficient : Specs.YeChenExp.LogFields.radial_line_coefficient_type :=
  unit_square_eq_iff

/-- The field with phase `-(z / conj z)` is tangent to the centered circles. -/
theorem tangent_line_coefficient : Specs.YeChenExp.LogFields.tangent_line_coefficient_type := by
  intro z hz u
  have hphase : Complex.I * z / starRingEnd ℂ (Complex.I * z) = -(z / starRingEnd ℂ z) := by
    rw [map_mul, Complex.conj_I, neg_mul, div_neg, mul_div_mul_left _ _ Complex.I_ne_zero]
  rw [← hphase]
  exact unit_square_eq_iff (Complex.I * z) (mul_ne_zero Complex.I_ne_zero hz) u

end YeChenExp
