import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CenteredTransfer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongComplete
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Transfer

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Transfer
open Filter MeasureTheory
open scoped Topology BigOperators

namespace OrdinaryV89.CenteredTransfer

open LocalUniformity DilSpec PowerSpec

universe u v

private theorem uniformity_nonneg {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (r : ArithmeticSequence) (X H : ℝ) :
    0 ≤ AtomSpec.localUniformity F r X H := by
  apply integral_nonneg
  intro x
  exact Real.iSup_nonneg fun _ => norm_nonneg _

private theorem cutoff_eventually_ge (E : ℝ) :
    ∀ᶠ X : ℝ in atTop, Real.log X ^ E ≤ modelCutoff X := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (max 0 E)]
    with X hlog hloglog
  change max 0 E ≤ Real.log (Real.log X) at hloglog
  rw [Real.rpow_def_of_pos hlog, modelCutoff, Real.exp_le_exp,
    modelLogLog, modelLog, pow_two]
  exact mul_le_mul_of_nonneg_left ((le_max_right 0 E).trans hloglog)
    ((le_max_left 0 E).trans hloglog)

private theorem divide_remainder {A C D κ K X : ℝ} {f : ArithmeticSequence} {a : ModelPair}
    (h : LongTwistBound A C D κ K X (ScalarSpec.completeRemainder f X a)) :
    LongTwistBound A C D κ K X (centered f X a) := by
  intro Z t hlo hhi ht Q inst hQ χ
  have hsum : longTwistedSum (centered f X a) χ Z t =
      longTwistedSum (ScalarSpec.completeRemainder f X a) χ Z t / 3 := by
    simp only [longTwistedSum, centered, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hsum, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans (h Z t hlo hhi ht Q hQ χ)

private theorem rescale_long_bound {A C D κ K X d : ℝ} {r : ArithmeticSequence}
    (hd : 1 ≤ d) (hlogY : 0 < Real.log (X / d)) (hlogX : d ≤ Real.log X)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hX : 0 < X) (h : LongTwistBound A C (D + 1) κ K X r) :
    LongTwistBound A C D κ K (X / d) r := by
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  have hYpos : 0 < X / d := div_pos hX hdpos
  have hYX : X / d ≤ X := div_le_self hX.le hd
  have hlogs := Real.log_le_log hYpos hYX
  have hlogXpos : 0 < Real.log X := hdpos.trans_le hlogX
  intro Z t hlo hhi ht Q inst hQ χ
  have hlo' : X * Real.log X ^ (-(D + 1)) ≤ Z := calc
    _ = X * Real.log X ^ (-D) / Real.log X := by
      rw [show -(D + 1) = -D + -1 by ring, Real.rpow_add hlogXpos,
        Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
    _ ≤ X * Real.log X ^ (-D) / d :=
      div_le_div_of_nonneg_left (mul_nonneg hX.le (Real.rpow_nonneg hlogXpos.le _)) hdpos hlogX
    _ = (X / d) * Real.log X ^ (-D) := by rw [mul_div_right_comm]
    _ ≤ (X / d) * Real.log (X / d) ^ (-D) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hlogY hlogs (neg_nonpos.mpr hD)) hYpos.le
    _ ≤ Z := hlo
  have hhi' : Z ≤ X * Real.log X ^ (D + 1) :=
    hhi.trans (mul_le_mul hYX
      ((Real.rpow_le_rpow hlogY.le hlogs hD).trans
        (Real.rpow_le_rpow_of_exponent_le (hd.trans hlogX) (by linarith)))
      (Real.rpow_nonneg hlogY.le _) hX.le)
  have hZ : 0 ≤ Z := (mul_nonneg hYpos.le (Real.rpow_nonneg hlogY.le _)).trans hlo
  refine (h Z t hlo' hhi' (ht.trans (Real.rpow_le_rpow hYpos.le hYX hA)) Q
    (hQ.trans (Real.rpow_le_rpow hlogY.le hlogs hC)) χ).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hlogY hlogs (neg_nonpos.mpr hκ)) hZ) hK

theorem centeredTransfer_conditional
    (transfer : TransferSpec.transferStatement.{u,v}) :
    CenteredTransferSpec.centeredTransferStatement.{u,v} := by
  intro N k dim M basis F hF X H f a hsc hdata d hd
  let Y : ℕ → ℝ := fun j => X j / d
  let J : ℕ → ℝ := fun j => H j / d
  let r : ℕ → ArithmeticSequence := fun j => centered (f j) (X j) (a j)
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hY : Tendsto Y atTop atTop := hsc.1.atTop_div_const hdpos
  have hJ : Tendsto J atTop atTop := hsc.2.1.atTop_div_const hdpos
  have hshort : ∀ᶠ j in atTop, ShortAdmissible (Y j) (J j) :=
    hsc.2.2.mono fun j hj => ⟨div_pos hj.1 hdpos, div_le_div_of_nonneg_right hj.2 hdpos.le⟩
  have hXpos : ∀ᶠ j in atTop, 0 < X j := hsc.1.eventually_gt_atTop 0
  have hlogY : Tendsto (fun j => Real.log (Y j)) atTop atTop := Real.tendsto_log_atTop.comp hY
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hshort] with j hj
    exact hb.trans_le (div_nonneg (uniformity_nonneg F (r j) (Y j) (J j))
      (mul_nonneg (hj.1.trans_le hj.2).le hj.1.le))
  · intro ε hε
    obtain ⟨C, B, A, hC, hB, hA, htransfer⟩ := transfer basis F hF ε hε
    have hdil : DilationAlong B Y r := by
      filter_upwards [hdata, hsc.1.eventually LongComplete.remainderDilation,
        hsc.1.eventually (cutoff_eventually_ge (B + 1)), hlogY.eventually_gt_atTop 0,
        hshort, hXpos] with j hj hdil hcut hlog hjshort hjX
      obtain ⟨hb, hprime⟩ := hdil (f j) (a j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
      have hlogle : Real.log (Y j) ≤ Real.log (X j) :=
        Real.log_le_log (hjshort.1.trans_le hjshort.2) (div_le_self hjX.le hd1)
      refine ⟨f j, hb, fun p hp hpY => hprime p hp (hpY.trans ?_)⟩
      exact (Real.rpow_le_rpow hlog.le hlogle (by linarith)).trans hcut
    have hlong : LongCriterion A C Y r := by
      obtain ⟨κ, hκ, hcomplete⟩ := LongComplete.longComplete
      refine ⟨κ, hκ, fun D hD => ?_⟩
      obtain ⟨K, hK, hest⟩ := hcomplete A C (D + 1) hA.le (by linarith) (by linarith)
      refine ⟨K, hK, ?_⟩
      filter_upwards [hdata, hsc.1.eventually hest, hlogY.eventually_gt_atTop 0,
        (Real.tendsto_log_atTop.comp hsc.1).eventually_ge_atTop (d : ℝ), hXpos]
        with j hj hjest hjlog hjlogX hjX
      exact rescale_long_bound hd1 hjlog hjlogX (by linarith) (by linarith) (by linarith)
        hκ.le hK.le hjX (divide_remainder (hjest (f j) (a j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2))
    filter_upwards [hshort, htransfer Y J r ⟨hY, hJ, hshort⟩ hdil hlong] with j hj hest
    apply (div_lt_iff₀ (mul_pos (hj.1.trans_le hj.2) hj.1)).mpr
    simpa only [mul_assoc] using hest

end OrdinaryV89.CenteredTransfer

universe v8_closure_54185431a1677047_u0 v8_closure_54185431a1677047_u1
theorem _root_.«OrdinaryV89».«CenteredTransfer».«centeredTransfer» : _root_.«OrdinaryV89».«CenteredTransferSpec».«centeredTransferStatement».{v8_closure_54185431a1677047_u0, v8_closure_54185431a1677047_u1} :=
  @_root_.«OrdinaryV89».«CenteredTransfer».«centeredTransfer_conditional».{v8_closure_54185431a1677047_u0, v8_closure_54185431a1677047_u1} (@_root_.«OrdinaryV89».«Transfer».«transfer».{v8_closure_54185431a1677047_u0, v8_closure_54185431a1677047_u1})
