import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineForward
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineUnitPhase
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineEulerSum
import Mathlib.Analysis.PSeries

namespace OrdinaryV89.AffineForward

open AffineConvolutions (forward_coefficient convolution_identities)
open AffineConvolutionsSpec (forwardCoefficient unitPhase)
open AffineUnitPhase (norm_unitPhase norm_sub_unitPhase_prime)

private theorem norm_forward_prime (b : ArithmeticSequence) (hb : OneBounded b)
    (hm : Multiplicative b) (p : ℕ) (hp : p.Prime) :
    ‖forwardCoefficient b p‖ = 1 - ‖b p‖ := by
  have hcoeff : forwardCoefficient b p = b p - unitPhase b p := by
    simpa only [pow_one, Nat.sub_self, pow_zero, hm.1, mul_one] using
      (forward_coefficient b).2 p 1 hp Nat.one_pos
  rw [hcoeff]
  exact norm_sub_unitPhase_prime b hb hm p hp

private theorem norm_forward_prime_pow_le (b : ArithmeticSequence) (hb : OneBounded b)
    (hm : Multiplicative b) (p j : ℕ) (hp : p.Prime) (hj : 2 ≤ j) :
    ‖forwardCoefficient b (p ^ j)‖ ≤ 2 := by
  rw [(forward_coefficient b).2 p j hp (by omega)]
  calc
    _ ≤ ‖b (p ^ j)‖ + ‖unitPhase b p * b (p ^ (j - 1))‖ := norm_sub_le _ _
    _ = ‖b (p ^ j)‖ + ‖b (p ^ (j - 1))‖ := by
      rw [norm_mul, norm_unitPhase b hb hm p hp.pos, one_mul]
    _ ≤ 2 := by
      simpa only [one_add_one_eq_two] using
        add_le_add (hb _ (pow_pos hp.pos j)) (hb _ (pow_pos hp.pos (j - 1)))

private theorem forward_local_sum (b : ArithmeticSequence) (hb : OneBounded b)
    (hm : Multiplicative b) (p : Nat.Primes) :
    let f := fun j : ℕ ↦ ‖forwardCoefficient b ((p : ℕ) ^ (j + 1))‖ /
      ((p : ℕ) : ℝ) ^ (j + 1)
    Summable f ∧ (∑' j : ℕ, f j) ≤
      (1 - ‖b (p : ℕ)‖) / ((p : ℕ) : ℝ) + 4 / ((p : ℕ) : ℝ) ^ 2 := by
  intro f
  let r : ℝ := (p : ℕ)
  have hr : 2 ≤ r := by
    dsimp [r]
    exact_mod_cast p.property.two_le
  have hrpos : 0 < r := by linarith
  have hgeom := summable_geometric_two.mul_left (2 / r ^ 2)
  have hcompare (j : ℕ) : f (j + 1) ≤ (2 / r ^ 2) * (1 / 2 : ℝ) ^ j := by
    change ‖forwardCoefficient b ((p : ℕ) ^ (j + 2))‖ / r ^ (j + 2) ≤ _
    calc
      _ ≤ 2 / r ^ (j + 2) :=
        div_le_div_of_nonneg_right (norm_forward_prime_pow_le b hb hm _ _ p.property
          (by omega)) (pow_nonneg hrpos.le _)
      _ = (2 / r ^ 2) * (r⁻¹) ^ j := by
        rw [pow_add, mul_comm (r ^ j), div_mul_eq_div_div, inv_pow, ← div_eq_mul_inv]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (inv_nonneg.mpr hrpos.le) _ j
        rw [one_div]
        exact (inv_le_inv₀ hrpos (by norm_num)).2 hr
  have htail : Summable (fun j : ℕ ↦ f (j + 1)) :=
    Summable.of_nonneg_of_le (fun j ↦ by dsimp [f]; positivity) hcompare hgeom
  have hf : Summable f := (summable_nat_add_iff 1).mp htail
  refine ⟨hf, ?_⟩
  rw [hf.tsum_eq_zero_add]
  have hfirst : f 0 = (1 - ‖b (p : ℕ)‖) / r := by
    simp only [f, Nat.zero_add, pow_one, norm_forward_prime b hb hm _ p.property, r]
  rw [hfirst]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑' j : ℕ, (2 / r ^ 2) * (1 / 2 : ℝ) ^ j := htail.tsum_le_tsum hcompare hgeom
    _ = 4 / r ^ 2 := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- The unit-phase convolution has an absolutely summable forward coefficient
with weight the reciprocal of the argument. -/
theorem forward_convolution : AffineForwardSpec.forwardConvolutionStatement := by
  intro b hb hm hdefect
  refine ⟨(forward_coefficient b).1, fun n hn ↦ (convolution_identities b hm n hn).1,
    norm_forward_prime b hb hm, norm_forward_prime_pow_le b hb hm, ?_⟩
  have hreciprocal : Summable (fun p : Nat.Primes ↦ 4 / ((p : ℕ) : ℝ) ^ 2) := by
    have hs := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
    have hp : Summable (fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ 2) :=
      hs.comp_injective Nat.Primes.coe_nat_injective
    simpa only [mul_one_div] using hp.mul_left (4 : ℝ)
  have hsum := hdefect.add hreciprocal
  exact (AffineEulerSum.summable_norm_div (forwardCoefficient b) (forward_coefficient b).1
    (fun p ↦ (forward_local_sum b hb hm p).1)
    (Summable.of_nonneg_of_le (fun p ↦ tsum_nonneg fun j ↦ by positivity)
      (fun p ↦ (forward_local_sum b hb hm p).2) hsum)).1

end OrdinaryV89.AffineForward
