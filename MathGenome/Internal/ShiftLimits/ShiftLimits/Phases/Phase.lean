import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase

namespace ShiftLimits

noncomputable section

namespace Phases

abbrev Phase := ShiftLimits.Phase
abbrev ofFun := Phase.ofFun
abbrev one : Phase := 1
abbrev mul (v w : Phase) : Phase := v * w
abbrev pow (v : Phase) (a : ℤ) : Phase := v ^ a
abbrev ofPrimeValues := Phase.ofPrimeValues
abbrev twist := Phase.twist
abbrev characterPrimeValue := Phase.characterPrimeValue
abbrev characterStar := Phase.characterStar
abbrev toArithmeticSequence := Phase.toArithmeticSequence
abbrev zeroExtend := Phase.zeroExtend
abbrev circleExtend := Phase.circleExtend
abbrev conj := Phase.conj
abbrev delta := Phase.delta
abbrev mean := Phase.mean
abbrev PrimeConvergence := Phase.PrimeConvergence
abbrev BoundedPrimeDistance := Phase.BoundedPrimeDistance
abbrev RowConditions := Phase.RowConditions

abbrev mixedShiftAverage {ι : Type*} [Fintype ι] :=
  @Phase.mixedShiftAverage ι _

end Phases

namespace Phase

@[ext] theorem ext {v w : Phase} (h : ∀ n : ℕ, v n = w n) : v = w :=
  Subtype.ext (funext h)

@[simp] theorem one_eval (n : ℕ) : (1 : Phase) n = 1 := rfl

@[simp] theorem mul_eval (v w : Phase) (n : ℕ) : (v * w) n = v n * w n := rfl

@[simp] theorem npow_eval (v : Phase) (a n : ℕ) : (v ^ a) n = v n ^ a := rfl

@[simp] theorem zpow_eval (v : Phase) (a : ℤ) (n : ℕ) : (v ^ a) n = v n ^ a := rfl

@[simp] theorem inv_eval (v : Phase) (n : ℕ) : v⁻¹ n = (v n)⁻¹ := rfl

@[simp] theorem coe_conj_eval (v : Phase) (n : ℕ) : (v.conj n : ℂ) = star (v n : ℂ) :=
  Circle.coe_inv_eq_conj (v n)

@[simp] theorem toArithmeticSequence_apply (v : Phase) (n : ℕ) :
    v.toArithmeticSequence n = (v n : ℂ) := rfl

@[simp] theorem coe_arithmetic_apply (v : Phase) (n : ℕ) :
    (v : OrdinaryV89.ArithmeticSequence) n = (v n : ℂ) := rfl

theorem zeroExtend_of_pos (v : Phase) {n : ℤ} (hn : 0 < n) :
    v.zeroExtend n = (v n.toNat : ℂ) := by
  simp [zeroExtend, LocalUniformity.zeroExtend, hn]

theorem zeroExtend_of_nonpos (v : Phase) {n : ℤ} (hn : n ≤ 0) :
    v.zeroExtend n = 0 := by
  simp [zeroExtend, LocalUniformity.zeroExtend, not_lt_of_ge hn]

theorem circleExtend_of_nonpos (v : Phase) {n : ℤ} (hn : n ≤ 0) :
    v.circleExtend n = 1 := by
  simp [circleExtend, Int.toNat_eq_zero.mpr hn]

end Phase

theorem Phases.pointwise_operations : PhaseSpec.pointwiseOperations :=
  ⟨Phase.one_eval, Phase.mul_eval, Phase.zpow_eval, Phase.coe_conj_eval⟩

end
end ShiftLimits
