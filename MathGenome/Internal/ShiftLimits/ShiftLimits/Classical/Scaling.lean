import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Scaling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApScaling
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Classical.Scaling

open LocalUniformity.Eisenstein LocalUniformity.Eisenstein.KubSpec
open OrdinaryV89.ApScalingSpec
open Matrix

open private primitive_rowMul rowMul_reduce ratio_mul from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
open private lambda_prime lambda_sq primary_not_lambda from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private unitPart_eq primaryFactor swap_unramified rowMul_upperShear from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCuspScale

theorem primitive_lift : ScalingSpec.primitiveLift :=
  OrdinaryV89.ApScaling.primitive_lift

theorem unit_modulo_three : ScalingSpec.unitModuloThree :=
  OrdinaryV89.ApScaling.unit_part_congruence

theorem ratio_on_lift : ScalingSpec.ratioOnLift :=
  OrdinaryV89.ApScaling.ratio_well_defined

theorem twist_on_lift : ScalingSpec.twistOnLift :=
  OrdinaryV89.ApScaling.twist_well_defined

theorem primitive_action : ScalingSpec.primitiveAction :=
  OrdinaryV89.ApScaling.primitive_act

theorem primitive_scale : ScalingSpec.primitiveScale :=
  OrdinaryV89.ApScaling.primitive_scale

theorem independent_lifts : ScalingSpec.independentLifts := by
  intro β v hβ hv
  obtain ⟨w, hw⟩ := (primitive_lift v).mp hv
  obtain ⟨z, hz⟩ := (primitive_lift _).mp (primitive_scale β v hβ hv)
  exact ⟨w, z, hw, hz⟩

theorem ratio_scaling : ScalingSpec.ratioScaling :=
  OrdinaryV89.ApScaling.ratio_scaling

private theorem lift_act {v : ResidueRow} {w : Row} (hw : IsLift v w) (A : Group) :
    IsLift (act v A) (rowMul w A) := by
  refine ⟨primitive_rowMul hw.1 A, ?_⟩
  change reduce ∘ rowMul w A = act v A
  rw [rowMul_reduce]
  exact congrArg (fun r => act r A) hw.2

theorem ratio_product : ScalingSpec.ratioProduct := by
  intro v A B hv
  obtain ⟨w, hw⟩ := (primitive_lift v).mp hv
  rw [ratio_on_lift _ _ _ hw, ratio_on_lift _ _ _ hw, ratio_on_lift _ _ _ (lift_act hw A),
    ratio_mul hw.1, mul_comm]

theorem signed_interchange : ScalingSpec.signedInterchange :=
  OrdinaryV89.ApScaling.signed_swap_scaling

theorem shear : ScalingSpec.shear :=
  OrdinaryV89.ApScaling.shear_scaling

private theorem unit_mul_primary_unramified (u : Integerˣ) {c : Integer} (hc : IsPrimary c) :
    ¬ ramifiedInteger ∣ (u : Integer) * c := by
  rw [lambda_prime.dvd_mul]
  exact not_or.mpr ⟨fun h => lambda_prime.not_isUnit (isUnit_of_dvd_unit h u.isUnit),
    primary_not_lambda hc⟩

theorem interchange_unit_formula : ScalingSpec.interchangeUnitFormula := by
  intro v u s c d hv hc hd hx hy
  have hpair : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [ratio_on_lift _ _ _ ⟨hv, rfl⟩, ← hpair]
  exact swap_unramified Kub.ratio_depends_on_residue u s hc hd hx hy
    (hx ▸ unit_mul_primary_unramified u hc) (hy ▸ unit_mul_primary_unramified s hd) hv

theorem shear_twist_modulo_three : ScalingSpec.shearTwistModuloThree := by
  intro β t v hv h3
  let x := v 0
  let y := v 1
  have hp : ![x, y] = v := by
    funext i
    fin_cases i <;> rfl
  have hl : IsLift (reduceRow v) v := ⟨hv, rfl⟩
  rw [twist_on_lift _ _ _ hl, twist_on_lift _ _ _ (lift_act hl (upperShear t)), ← hp,
    rowMul_upperShear]
  have hd : ramifiedInteger ∣ (3 : Integer) := by
    refine ⟨-ramifiedInteger, ?_⟩
    rw [mul_neg, ← pow_two, lambda_sq, neg_neg]
  have hx : ramifiedInteger ∣ x := hd.trans h3
  have hy : ¬ ramifiedInteger ∣ y :=
    fun hdvd => lambda_prime.not_isUnit (hv.isUnit_of_dvd' hx hdvd)
  have hy' : ¬ ramifiedInteger ∣ y + t * x := by
    intro hdvd
    exact hy (by simpa using dvd_sub hdvd (dvd_mul_of_dvd_right hx t))
  obtain ⟨s, d, hprimary, he⟩ := primaryFactor hy
  have hunit : unitPart y = s := unitPart_eq s hprimary he
  have hm := (unit_modulo_three y hy s).mpr hunit
  have hm' : (3 : Integer) ∣ y + t * x - (s : Integer) := by
    rw [show y + t * x - (s : Integer) = (y - (s : Integer)) + t * x by ring]
    exact dvd_add hm (dvd_mul_of_dvd_right h3 t)
  have hunit' := (unit_modulo_three _ hy' s).mp hm'
  simp only [rowUnit, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hunit, hunit']
  rfl

theorem twist_on_primary_support : ScalingSpec.twistOnPrimarySupport :=
  OrdinaryV89.ApScaling.twist_on_primary_indicator

theorem correction_at_zero : ScalingSpec.correctionAtZero :=
  OrdinaryV89.ApScaling.correction_at_zero

theorem twist_at_zero : ScalingSpec.twistAtZero := by
  intro β u c D hc hv
  rw [twist_on_lift _ _ _ ⟨hv, rfl⟩]
  have he : ZCuspScaleSpec.row u 0 c D 0 = (u : Integer) * c := by
    simp [ZCuspScaleSpec.row]
  have hn : ¬ ramifiedInteger ∣ ZCuspScaleSpec.row u 0 c D 0 :=
    he ▸ unit_mul_primary_unramified u hc
  have hunit : unitPart ((u : Integer) * c) = u := unitPart_eq u hc rfl
  rw [rowUnit, ite_eq_right hn, he, hunit]

theorem correction_at_positive_valuation : ScalingSpec.correctionAtPositiveValuation :=
  OrdinaryV89.ApScaling.correction_at_positive_valuation

theorem correction_scaling : ScalingSpec.correctionScaling :=
  OrdinaryV89.ApScaling.correction_under_scaling

theorem cusp_residue : ScalingSpec.cuspResidue :=
  OrdinaryV89.ApScaling.cusp_factor_depends_on_residue

theorem cusp_period : ScalingSpec.cuspPeriod :=
  OrdinaryV89.ApScaling.cusp_factor_periodic

theorem cusp_scaled_lift : ScalingSpec.cuspScaledLift :=
  OrdinaryV89.ApScaling.cusp_scaled_lift

theorem cusp_scaling : ScalingSpec.cuspScaling :=
  OrdinaryV89.ApScaling.cusp_factor_scaling

end ShiftLimits.Classical.Scaling
