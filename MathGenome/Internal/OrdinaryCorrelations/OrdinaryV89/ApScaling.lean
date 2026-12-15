import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApScaling
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCuspScale
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.ApScaling

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.KubSpec
open OrdinaryV89.ApScalingSpec
open Matrix

open private lambda_prime lambda_maximal primary_not_lambda from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private exists_congr_one coprime_of_congr_one primitive_rowMul W_ne_zero
  ratio_swap_ramified ratio_upper_unramified ratio_upper_level_change from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
open private unitPart_eq unitPart_scaled primaryFactor scales_ratio correction_scaling
  correction_formula twist_primary W_eq_J_pair J_ne_zero from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCuspScale

noncomputable section
open Classical

private instance : (principal ramifiedInteger).IsPrime := lambda_maximal.isPrime

private theorem modRamified_reduce (x : Integer) :
    modRamified (reduce x) = 0 ↔ ramifiedInteger ∣ x := by
  change Ideal.Quotient.mk (principal ramifiedInteger) x = 0 ↔ ramifiedInteger ∣ x
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private theorem primitiveReduce {w : Row} (hw : Primitive w) :
    PrimitiveResidue (reduceRow w) := by
  unfold PrimitiveResidue
  simp only [reduceRow, ne_eq, modRamified_reduce]
  by_contra! h
  exact lambda_prime.not_isUnit (hw.isUnit_of_dvd' h.1 h.2)

private theorem liftOther {x : Integer} (hx : ¬ ramifiedInteger ∣ x) (y : Integer) :
    ∃ z : Integer, IsCoprime x z ∧ reduce z = reduce y := by
  have hc : IsCoprime x ramifiedInteger :=
    (lambda_prime.irreducible.coprime_iff_not_dvd.mpr hx).symm
  obtain ⟨z, hzy, hz⟩ := exists_congr_one (m := level) hc.pow_right y
  exact ⟨z, (coprime_of_congr_one hz).symm,
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton.mpr hzy)⟩

theorem primitive_lift (v : ResidueRow) : PrimitiveResidue v ↔ ∃ w : Row, IsLift v w := by
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := principal level) (v 0)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := principal level) (v 1)
    change reduce x = v 0 at hx
    change reduce y = v 1 at hy
    rcases hv with h | h
    · obtain ⟨z, hc, hz⟩ := liftOther (fun hd => h (hx ▸ (modRamified_reduce x).mpr hd)) y
      refine ⟨![x, z], hc, funext ?_⟩
      intro i
      fin_cases i
      · exact hx
      · exact hz.trans hy
    · obtain ⟨z, hc, hz⟩ := liftOther (fun hd => h (hy ▸ (modRamified_reduce y).mpr hd)) x
      refine ⟨![z, y], hc.symm, funext ?_⟩
      intro i
      fin_cases i
      · exact hz.trans hx
      · exact hy
  · rintro ⟨w, hw, rfl⟩
    exact primitiveReduce hw

private theorem lift_spec {v : ResidueRow} (hv : PrimitiveResidue v) : IsLift v (lift v) :=
  Classical.epsilon_spec ((primitive_lift _).mp hv)

private theorem IsLift.reduce_eq {v : ResidueRow} {w : Row} (hw : IsLift v w) (i : Fin 2) :
    reduce (w i) = v i := congrFun hw.2 i

theorem unit_part_congruence : unitPartStatement := by
  intro x hx u
  constructor
  · rintro ⟨a, ha⟩
    have he : x = (u : Integer) * (1 + 3 * (↑u⁻¹ * a)) := by
      rw [mul_add, mul_one, mul_left_comm (u : Integer) 3, ← mul_assoc (u : Integer)]
      simp only [Units.mul_inv, one_mul]
      linear_combination ha
    have hp : IsPrimary (1 + 3 * (↑u⁻¹ * a)) :=
      Ideal.mem_span_singleton.mpr ⟨↑u⁻¹ * a, by ring⟩
    exact unitPart_eq u hp he
  · intro hu
    obtain ⟨s, c, hc, he⟩ := primaryFactor hx
    have hsu : s = u := (unitPart_eq s hc he).symm.trans hu
    rw [← hsu]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hc
    refine ⟨(s : Integer) * a, ?_⟩
    rw [he]
    linear_combination (s : Integer) * ha

theorem ratio_well_defined : ratioStatement := by
  intro v w A hw
  have hl := lift_spec ((primitive_lift _).mpr ⟨w, hw⟩)
  exact Kub.ratio_depends_on_residue A _ w hl.1 hw.1
    (fun i => (IsLift.reduce_eq hl i).trans (IsLift.reduce_eq hw i).symm)

private theorem rowUnit_congr {v w : Row} (hv : Primitive v)
    (he : reduceRow w = reduceRow v) : rowUnit w = rowUnit v := by
  have h (i : Fin 2) : reduce (w i) = reduce (1 * v i) := by
    rw [one_mul]
    exact congrFun he i
  have h₀ : (ramifiedInteger ∣ w 0) ↔ ramifiedInteger ∣ v 0 := by
    rw [← modRamified_reduce, ← modRamified_reduce, show reduce (w 0) = reduce (v 0) from congrFun he 0]
  have hp : IsPrimary (1 : Integer) := ZCuspScaleSpec.primaryElements.one_mem
  unfold rowUnit
  by_cases hx : ramifiedInteger ∣ v 0
  · have hy : ¬ ramifiedInteger ∣ v 1 :=
      fun hy => lambda_prime.not_isUnit (hv.isUnit_of_dvd' hx hy)
    rw [ite_eq_left (h₀.mpr hx), ite_eq_left hx]
    exact unitPart_scaled hp hy (h 1)
  · rw [ite_eq_right (mt h₀.mp hx), ite_eq_right hx]
    exact unitPart_scaled hp hx (h 0)

theorem twist_well_defined : twistStatement := by
  intro β v w hw
  have hl := lift_spec ((primitive_lift _).mpr ⟨w, hw⟩)
  unfold E
  rw [rowUnit_congr hw.1 (hl.2.trans hw.2.symm)]

private theorem reduceRow_act (w : Row) (A : Group) :
    reduceRow (rowMul w A) = act (reduceRow w) A := by
  funext i
  simp [reduceRow, rowMul, act, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem primitive_act : actionStatement := by
  intro v A hv
  obtain ⟨w, hw, rfl⟩ := (primitive_lift _).mp hv
  rw [← reduceRow_act]
  exact primitiveReduce (primitive_rowMul hw A)

theorem primitive_scale : scaleStatement := by
  intro β v hβ hv
  unfold PrimitiveResidue scale at *
  simp only [map_mul]
  have hb := fun hz => primary_not_lambda hβ ((modRamified_reduce β).mp hz)
  exact hv.imp (mul_ne_zero hb) (mul_ne_zero hb)

theorem ratio_scaling : ratioScalingStatement := by
  intro β v A hβ hv
  have hs := primitive_scale β v hβ hv
  obtain ⟨w, hw⟩ := (primitive_lift _).mp hv
  obtain ⟨z, hz⟩ := (primitive_lift _).mp hs
  have hAct : IsLift (act v A) (rowMul w A) := by
    refine ⟨primitive_rowMul hw.1 A, ?_⟩
    rw [reduceRow_act, hw.2]
  have h (i : Fin 2) : reduce (z i) = reduce (β * w i) := by
    rw [IsLift.reduce_eq hz i, map_mul, IsLift.reduce_eq hw i, scale]
  unfold ScalingAt
  rw [ratio_well_defined _ _ _ hz, ratio_well_defined _ _ _ hw,
    twist_well_defined _ _ _ hw, twist_well_defined _ _ _ hAct]
  have hRatio := scales_ratio Kub.ratio_depends_on_residue hβ A w z hw.1 hz.1 h
  apply (div_eq_iff (div_ne_zero (W_ne_zero hAct.1) (W_ne_zero hw.1))).mpr
  exact hRatio.trans (mul_comm _ _)

private theorem swap_is_one {v : ResidueRow} (hv : PrimitiveResidue v)
    (h : modRamified (v 0) = 0 ∨ modRamified (v 1) = 0) :
    rowRatio v signedSwap = 1 := by
  obtain ⟨w, hw⟩ := (primitive_lift _).mp hv
  rw [ratio_well_defined _ _ _ hw]
  exact ratio_swap_ramified hw.1
    (h.imp (fun h => (modRamified_reduce _).mp ((IsLift.reduce_eq hw 0).symm ▸ h))
      (fun h => (modRamified_reduce _).mp ((IsLift.reduce_eq hw 1).symm ▸ h)))

private theorem shear_is_one {v : ResidueRow} (hv : PrimitiveResidue v) (t : Integer)
    (h : modRamified (v 0) ≠ 0 ∨ v 0 = 0) : rowRatio v (upperShear t) = 1 := by
  obtain ⟨w, hw⟩ := (primitive_lift _).mp hv
  rw [ratio_well_defined _ _ _ hw]
  rcases h with h | h
  · exact ratio_upper_unramified t hw.1
      (fun hd => h (IsLift.reduce_eq hw 0 ▸ (modRamified_reduce _).mpr hd))
  · have hz : reduce (w 0) = 0 := (IsLift.reduce_eq hw 0).trans h
    have hd : level ∣ w 0 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    exact ratio_upper_level_change Recip.cubic_reciprocity Recip.cubic_omega_supplement
      Recip.cubic_lambda_supplement t hw.1 (dvd_mul_of_dvd_right hd t)

theorem signed_swap_scaling : swapStatement := by
  intro β v hβ hv
  have hs := ratio_scaling β v signedSwap hβ hv
  refine ⟨hs, fun h => ?_⟩
  have hp (i : Fin 2) (h : modRamified (v i) = 0) : modRamified (scale β v i) = 0 := by
    rw [scale, map_mul, h, mul_zero]
  have hv₁ := swap_is_one hv h
  have hw₁ := swap_is_one (primitive_scale β v hβ hv) (h.imp (hp 0) (hp 1))
  unfold ScalingAt at hs
  rw [hw₁, hv₁, div_one] at hs
  exact ⟨hw₁, hv₁, eq_of_div_eq_one hs.symm⟩

theorem shear_scaling : ApScalingSpec.shearStatement := by
  intro β t v hβ hv
  have hs := ratio_scaling β v (upperShear t) hβ hv
  refine ⟨hs, fun h => ?_⟩
  have h' : modRamified (scale β v 0) ≠ 0 ∨ scale β v 0 = 0 := by
    rcases h with h | h
    · left
      rw [scale, map_mul]
      exact mul_ne_zero (fun hz => primary_not_lambda hβ ((modRamified_reduce β).mp hz)) h
    · right
      simp [scale, h]
  have hv₁ := shear_is_one hv t h
  have hw₁ := shear_is_one (primitive_scale β v hβ hv) t h'
  unfold ScalingAt at hs
  rw [hw₁, hv₁, div_one] at hs
  exact ⟨hw₁, hv₁, eq_of_div_eq_one hs.symm⟩

theorem twist_on_primary_indicator : primaryIndicatorStatement := by
  intro β v g hβ hv hp
  rw [← reduceRow_act, twist_well_defined _ _ _ ⟨primitive_rowMul hv _, rfl⟩]
  exact twist_primary hβ _ hp

theorem correction_at_zero : correctionZeroStatement := by
  intro u c D hc hv
  have hn : ¬ ramifiedInteger ∣ (u : Integer) * c := by
    rw [lambda_prime.dvd_mul]
    exact not_or.mpr ⟨fun h => lambda_prime.not_isUnit (isUnit_of_dvd_unit h u.isUnit),
      primary_not_lambda hc⟩
  have hW : W (ZCuspScaleSpec.row u 0 c D) = J (ZCuspScaleSpec.row u 0 c D) := by
    simpa only [ZCuspScaleSpec.row, pow_zero, mul_one] using W_eq_J_pair (y := D) hn
  rw [correction, hW, div_self (J_ne_zero hv)]

theorem correction_at_positive_valuation : correctionFormulaStatement := by
  intro u k c D hk hc hv
  obtain ⟨s, d, hd, hD, -, h⟩ :=
    correction_formula Kub.ratio_depends_on_residue u hk hc hv
  exact ⟨s, d, hd, hD, h⟩

theorem correction_under_scaling : correctionScalingStatement := by
  intro u k c D β c₁ D₁ _ hc hβ hc₁ hv hw hrC hrD
  rw [twist_well_defined _ _ _ ⟨hv, rfl⟩]
  exact correction_scaling Kub.ratio_depends_on_residue u k hc hc₁ hβ hv hw hrC hrD

theorem cusp_factor_depends_on_residue : cuspResidueStatement :=
  ZCuspScale.factor_depends_on_residue

theorem cusp_factor_periodic : cuspPeriodicStatement :=
  ZCuspScale.factor_periodic

theorem cusp_scaled_lift : cuspScaledLiftStatement :=
  ZCuspScale.scaled_lift

theorem cusp_factor_scaling : cuspScalingStatement :=
  ZCuspScale.factor_scaling

end

end OrdinaryV89.ApScaling
