import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineConvolutions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineUnitPhase
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace OrdinaryV89.AffineUnitPhase

open AffineConvolutions (unitPhase)
open private unitPhase_mul from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineConvolutions

theorem unitPhase_completelyMultiplicative (b : ArithmeticSequence) (_ : OneBounded b)
    (_ : Multiplicative b) : CompletelyMultiplicative (unitPhase b) :=
  unitPhase_mul b

theorem norm_unitPhase (b : ArithmeticSequence) (_ : OneBounded b)
    (_ : Multiplicative b) (n : ℕ) (_ : 0 < n) : ‖unitPhase b n‖ = 1 := by
  classical
  change ‖∏ p ∈ n.primeFactors,
    (if b p = 0 then 1 else b p / (‖b p‖ : ℂ)) ^ n.factorization p‖ = 1
  rw [Complex.norm_prod]
  apply Finset.prod_eq_one
  intro p _
  rw [Complex.norm_pow]
  have hphase : ‖(if b p = 0 then 1 else b p / (‖b p‖ : ℂ))‖ = 1 := by
    split_ifs with hp
    · exact norm_one
    · rw [Complex.norm_div, Complex.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hp)]
  rw [hphase, one_pow]

theorem norm_sub_unitPhase_prime (b : ArithmeticSequence) (hb : OneBounded b)
    (hm : Multiplicative b) (p : ℕ) (hp : p.Prime) : ‖b p - unitPhase b p‖ = 1 - ‖b p‖ := by
  classical
  have hprime : unitPhase b p = if b p = 0 then 1 else b p / (‖b p‖ : ℂ) :=
    LocalUniformity.ModelData.completeExtension_prime _ p hp
  by_cases hz : b p = 0
  · simp [hprime, hz]
  · have hnorm : (‖b p‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul : unitPhase b p * (‖b p‖ : ℂ) = b p := by
      rw [hprime, ite_eq_right hz, div_mul_cancel₀ _ hnorm]
    have hsub : unitPhase b p - b p = unitPhase b p * ((1 - ‖b p‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one, hmul]
    rw [norm_sub_rev, hsub, Complex.norm_mul, norm_unitPhase b hb hm p hp.pos, one_mul,
      Complex.norm_of_nonneg (sub_nonneg.mpr (hb p hp.pos))]

end OrdinaryV89.AffineUnitPhase
