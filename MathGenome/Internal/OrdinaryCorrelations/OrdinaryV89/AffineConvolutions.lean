import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConvolutions
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData

open scoped BigOperators

namespace OrdinaryV89.AffineConvolutions

open AffineConvolutionsSpec (extendPrimePowers reverseLocalCoefficient)

noncomputable section

abbrev unitPhase := AffineConvolutionsSpec.unitPhase
abbrev oddPart := AffineConvolutionsSpec.oddPart
abbrev convolution := AffineConvolutionsSpec.convolution
abbrev forwardCoefficient := AffineConvolutionsSpec.forwardCoefficient
abbrev reverseCoefficient := AffineConvolutionsSpec.reverseCoefficient

private theorem extension_multiplicative (a : ℕ → ℕ → ℂ) :
    Multiplicative (extendPrimePowers a) := by
  refine ⟨by simp [extendPrimePowers], ?_⟩
  intro m n hm hn hmn
  simp only [extendPrimePowers, hm.ne', hn.ne', (Nat.mul_pos hm hn).ne', ite_false]
  rw [Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors a

private theorem extension_prime_pow (a : ℕ → ℕ → ℂ) (p j : ℕ)
    (hp : p.Prime) (hj : 0 < j) : extendPrimePowers a (p ^ j) = a p j := by
  rw [extendPrimePowers, ite_eq_right (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  simp [Finsupp.prod, Finsupp.support_single _ hj.ne']

theorem convolution_divisors : AffineConvolutionsSpec.convolutionDivisorsStatement := by
  intro w f n _
  exact Nat.sum_divisorsAntidiagonal (fun d m => w d * f m)

theorem forward_coefficient : AffineConvolutionsSpec.forwardCoefficientStatement := by
  intro b
  exact ⟨extension_multiplicative _, fun p j hp hj => extension_prime_pow _ p j hp hj⟩

private theorem reverseLocalCoefficient_zero (b : ArithmeticSequence) (p : ℕ) :
    reverseLocalCoefficient b p 0 = 1 := by
  rw [reverseLocalCoefficient, ite_eq_left rfl]

theorem reverse_coefficient : AffineConvolutionsSpec.reverseCoefficientStatement := by
  intro b
  have hm : Multiplicative (AffineConvolutionsSpec.reverseCoefficient b) :=
    extension_multiplicative _
  refine ⟨hm, ?_, ?_⟩
  · intro j
    cases j with
    | zero => simpa only [pow_zero] using hm.1
    | succ j =>
      unfold AffineConvolutionsSpec.reverseCoefficient
      rw [extension_prime_pow _ 2 _ Nat.prime_two (Nat.succ_pos j), ite_eq_left rfl]
  · intro p j hp hp2
    cases j with
    | zero => rw [pow_zero, hm.1, reverseLocalCoefficient_zero]
    | succ j =>
      unfold AffineConvolutionsSpec.reverseCoefficient
      rw [extension_prime_pow _ p _ hp (Nat.succ_pos j), ite_eq_right hp2]

private theorem unitPhase_mul (b : ArithmeticSequence) :
    CompletelyMultiplicative (unitPhase b) :=
  ⟨LocalUniformity.ModelData.completeExtension_one _,
    LocalUniformity.ModelData.completeExtension_multiplicative _⟩

private theorem unitPhase_prime_pow (b : ArithmeticSequence) (p j : ℕ)
    (hp : p.Prime) : unitPhase b (p ^ j) = unitPhase b p ^ j := by
  induction j with
  | zero => simp [(unitPhase_mul b).1]
  | succ j ih =>
    rw [pow_succ p, (unitPhase_mul b).2 _ _ (pow_pos hp.pos _) hp.pos, ih, pow_succ]

private theorem oddPart_mul {b : ArithmeticSequence} (hb : Multiplicative b) :
    Multiplicative (oddPart b) := by
  refine ⟨by simpa [oddPart, AffineConvolutionsSpec.oddPart] using hb.1, ?_⟩
  intro m n hm hn hmn
  unfold oddPart AffineConvolutionsSpec.oddPart
  by_cases h₂m : 2 ∣ m <;> by_cases h₂n : 2 ∣ n <;>
    simp [Nat.prime_two.dvd_mul, h₂m, h₂n, hb.2 m n hm hn hmn]

private theorem convolution_prime_pow (w f : ArithmeticSequence) (p j : ℕ)
    (hp : p.Prime) :
    convolution w f (p ^ j) = ∑ i ∈ Finset.range (j + 1), w (p ^ i) * f (p ^ (j - i)) := by
  have h : convolution w f (p ^ j) = ∑ d ∈ (p ^ j).divisors, w d * f (p ^ j / d) :=
    convolution_divisors w f (p ^ j) (pow_pos hp.pos _)
  rw [h, Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  congr 2
  exact Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
    (by rw [← pow_add, Nat.sub_add_cancel hij])

private theorem forward_at_prime_pow (b : ArithmeticSequence) (hb : Multiplicative b)
    (p j : ℕ) (hp : p.Prime) :
    convolution (forwardCoefficient b) (unitPhase b) (p ^ j) = b (p ^ j) := by
  simp only [convolution_prime_pow _ _ p _ hp, unitPhase_prime_pow _ p _ hp]
  induction j with
  | zero => simp [(forward_coefficient b).1.1, hb.1]
  | succ j ih =>
    have hcoeff : forwardCoefficient b (p ^ (j + 1)) =
        b (p ^ (j + 1)) - unitPhase b p * b (p ^ j) := by
      simpa only [Nat.add_sub_cancel] using (forward_coefficient b).2 p (j + 1) hp (Nat.succ_pos j)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hcoeff]
    have hsum :
        (∑ i ∈ Finset.range (j + 1), forwardCoefficient b (p ^ i) * unitPhase b p ^ (j + 1 - i)) =
          b (p ^ j) * unitPhase b p := by
      rw [← ih, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hil := Finset.mem_range.mp hi
      rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ, mul_assoc]
    rw [hsum]
    ring

private theorem oddPart_at_odd_prime_pow (b : ArithmeticSequence) (p j : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) : oddPart b (p ^ j) = b (p ^ j) := by
  apply ite_eq_right
  intro hd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow hd)).symm

private theorem reverse_at_prime_pow (b : ArithmeticSequence) (hb : Multiplicative b)
    (p j : ℕ) (hp : p.Prime) :
    convolution (reverseCoefficient b) (oddPart b) (p ^ j) = unitPhase b (p ^ j) := by
  rw [convolution_prime_pow _ _ p j hp, unitPhase_prime_pow b p j hp]
  by_cases hp2 : p = 2
  · subst p
    rw [Finset.sum_eq_single j]
    · simp [oddPart, AffineConvolutionsSpec.oddPart, hb.1, (reverse_coefficient b).2.1]
    · intro i hi hij
      have hil : i < j := by
        have := Finset.mem_range.mp hi
        omega
      have hd : 2 ∣ 2 ^ (j - i) := dvd_pow_self 2 (by omega)
      simp [oddPart, AffineConvolutionsSpec.oddPart, hd]
    · simp
  · have hcoeff (i : ℕ) : reverseCoefficient b (p ^ i) = reverseLocalCoefficient b p i :=
      (reverse_coefficient b).2.2 p i hp hp2
    simp only [oddPart_at_odd_prime_pow b p _ hp hp2, hcoeff]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, hb.1, mul_one]
    cases j with
    | zero => simp only [Finset.sum_range_zero, zero_add, pow_zero, reverseLocalCoefficient_zero]
    | succ j =>
      have hrec : reverseLocalCoefficient b p (j + 1) =
          unitPhase b p ^ (j + 1) -
            ∑ i ∈ Finset.range (j + 1), reverseLocalCoefficient b p i * b (p ^ (j + 1 - i)) := by
        rw [reverseLocalCoefficient, ite_eq_right (Nat.succ_ne_zero j)]
        exact congrArg (fun sum : ℂ => unitPhase b p ^ (j + 1) - sum)
          (Fin.sum_univ_eq_sum_range (fun i => reverseLocalCoefficient b p i * b (p ^ (j + 1 - i)))
            (j + 1))
      rw [hrec]
      ring

/-- Change the auxiliary value at zero to use Mathlib's convolution ring. -/
private def asArithmeticFunction (f : ArithmeticSequence) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩

private theorem asArithmeticFunction_multiplicative {f : ArithmeticSequence}
    (hf : Multiplicative f) : (asArithmeticFunction f).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simpa [asArithmeticFunction] using hf.1, ?_⟩
  intro m n hm hn hmn
  simpa [asArithmeticFunction, hm, hn, mul_ne_zero hm hn] using
    hf.2 m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hmn

private theorem asArithmeticFunction_mul (w f : ArithmeticSequence) (n : ℕ) :
    (asArithmeticFunction w * asArithmeticFunction f) n = convolution w f n := by
  unfold convolution AffineConvolutionsSpec.convolution LocalUniformity.PrimePowersSpec.dirichletConvolution
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro dm hdm
  simp [asArithmeticFunction, Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm,
    Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm]

private theorem convolution_of_prime_powers {w f a : ArithmeticSequence}
    (hw : Multiplicative w) (hf : Multiplicative f) (ha : Multiplicative a)
    (h : ∀ p j : ℕ, p.Prime → convolution w f (p ^ j) = a (p ^ j))
    (n : ℕ) (hn : 0 < n) : a n = convolution w f n := by
  have hconv := (asArithmeticFunction_multiplicative hw).mul (asArithmeticFunction_multiplicative hf)
  have heq : asArithmeticFunction w * asArithmeticFunction f = asArithmeticFunction a :=
    (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      hconv _ (asArithmeticFunction_multiplicative ha)).mpr (by
        intro p j hp
        rw [asArithmeticFunction_mul, h p j hp]
        simp [asArithmeticFunction, hp.ne_zero])
  have heval := congrArg (fun a : ArithmeticFunction ℂ => a n) heq.symm
  rwa [asArithmeticFunction_mul, show asArithmeticFunction a n = a n by
    simp [asArithmeticFunction, hn.ne']] at heval

theorem convolution_identities : AffineConvolutionsSpec.convolutionIdentitiesStatement := by
  intro b hb n hn
  have hv : Multiplicative (unitPhase b) :=
    ⟨(unitPhase_mul b).1, fun m n hm hn _ => (unitPhase_mul b).2 m n hm hn⟩
  exact ⟨convolution_of_prime_powers (forward_coefficient b).1 hv hb
      (forward_at_prime_pow b hb) n hn,
    convolution_of_prime_powers (reverse_coefficient b).1 (oddPart_mul hb) hv
      (reverse_at_prime_pow b hb) n hn⟩

end
end OrdinaryV89.AffineConvolutions
