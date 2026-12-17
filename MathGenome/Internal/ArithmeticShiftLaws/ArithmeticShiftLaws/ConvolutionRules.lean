import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConvolutionRules
import Mathlib.Data.Nat.Factorization.PrimePow

open scoped BigOperators ArithmeticFunction.zeta

namespace ArithmeticShiftLaws

noncomputable section

abbrev toArithmeticFunction := @ConvolutionRulesSpec.toArithmeticFunction
abbrev SupportedOnPrimePowers := @ConvolutionRulesSpec.SupportedOnPrimePowers
abbrev convolutionProduct := @ConvolutionRulesSpec.convolutionProduct
abbrev InPrimePowerConvolutionClass := ConvolutionRulesSpec.InPrimePowerConvolutionClass
abbrev InGeneratedConvolutionClass := ConvolutionRulesSpec.InGeneratedConvolutionClass

@[simp]
theorem toArithmeticFunction_apply {R : Type*} [Zero R] (f : ℕ → R) {n : ℕ}
    (hn : 0 < n) : toArithmeticFunction f n = f n :=
  ite_eq_right hn.ne'

private theorem toArithmeticFunction_eq_iff {R : Type*} [Zero R] {f g : ℕ → R} :
    toArithmeticFunction f = toArithmeticFunction g ↔ EqOnPositive f g := by
  constructor
  · intro h n hn
    simpa only [toArithmeticFunction_apply _ hn] using
      congrArg (fun a : ArithmeticFunction R => a n) h
  · intro h
    apply ArithmeticFunction.ext
    intro n
    rcases n with _ | n
    · simp
    · simpa only [toArithmeticFunction_apply _ (Nat.succ_pos n)] using h _ (Nat.succ_pos n)

private theorem convolution_eq_sum_antidiagonal {R : Type*} [Semiring R]
    (f g : ℕ → R) (n : ℕ) :
    dirichletConvolution f g n = ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 :=
  (Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)).symm

theorem toArithmeticFunction_mul {R : Type*} [Semiring R] (f g : ℕ → R) :
    toArithmeticFunction (dirichletConvolution f g) =
      toArithmeticFunction f * toArithmeticFunction g := by
  apply ArithmeticFunction.ext
  intro n
  rcases n with _ | n
  · simp
  · rw [toArithmeticFunction_apply _ (Nat.succ_pos n), convolution_eq_sum_antidiagonal,
      ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [toArithmeticFunction_apply _ (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)),
      toArithmeticFunction_apply _ (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx))]

theorem toArithmeticFunction_isMultiplicative {R : Type*} [MonoidWithZero R] (f : ℕ → R) :
    (toArithmeticFunction f).IsMultiplicative ↔ IsMultiplicative f := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · rintro ⟨hone, hmul⟩
    refine ⟨?_, fun m n hm hn hc => ?_⟩
    · simpa only [toArithmeticFunction_apply _ Nat.one_pos] using hone
    · simpa only [toArithmeticFunction_apply _ hm, toArithmeticFunction_apply _ hn,
        toArithmeticFunction_apply _ (Nat.mul_pos hm hn)] using hmul hm.ne' hn.ne' hc
  · rintro ⟨hone, hmul⟩
    refine ⟨?_, fun {m n} hm hn hc => ?_⟩
    · simpa only [toArithmeticFunction_apply _ Nat.one_pos] using hone
    · have hm' := Nat.pos_of_ne_zero hm
      have hn' := Nat.pos_of_ne_zero hn
      simpa only [toArithmeticFunction_apply _ hm', toArithmeticFunction_apply _ hn',
        toArithmeticFunction_apply _ (Nat.mul_pos hm' hn')] using hmul m n hm' hn' hc

theorem dirichletConvolution_congr {R : Type*} [Semiring R] {f f' g g' : ℕ → R}
    (hf : EqOnPositive f f') (hg : EqOnPositive g g') :
    EqOnPositive (dirichletConvolution f g) (dirichletConvolution f' g') := by
  rw [← toArithmeticFunction_eq_iff, toArithmeticFunction_mul, toArithmeticFunction_mul,
    toArithmeticFunction_eq_iff.mpr hf, toArithmeticFunction_eq_iff.mpr hg]

theorem dirichletConvolution_assoc {R : Type*} [Semiring R] (f g h : ℕ → R) :
    EqOnPositive (dirichletConvolution (dirichletConvolution f g) h)
      (dirichletConvolution f (dirichletConvolution g h)) := by
  rw [← toArithmeticFunction_eq_iff]
  simp only [toArithmeticFunction_mul, mul_assoc]

theorem dirichletConvolution_comm {R : Type*} [CommSemiring R] (f g : ℕ → R) :
    EqOnPositive (dirichletConvolution f g) (dirichletConvolution g f) := by
  rw [← toArithmeticFunction_eq_iff, toArithmeticFunction_mul, toArithmeticFunction_mul, mul_comm]

private theorem toArithmeticFunction_pointMass_one {R : Type*} [Semiring R] :
    toArithmeticFunction (pointMass (R := R) 1) = 1 := by
  apply ArithmeticFunction.ext
  intro n
  rcases n with _ | n
  · simp
  · rw [toArithmeticFunction_apply _ (Nat.succ_pos n), ArithmeticFunction.one_apply]
    rfl

theorem pointMass_one_unit {R : Type*} [Semiring R] (f : ℕ → R) :
    EqOnPositive (dirichletConvolution (pointMass 1) f) f ∧
      EqOnPositive (dirichletConvolution f (pointMass 1)) f := by
  simp only [← toArithmeticFunction_eq_iff, toArithmeticFunction_mul,
    toArithmeticFunction_pointMass_one, one_mul, mul_one, and_self]

theorem pointMass_convolution {R : Type*} [Semiring R] (u v : ℕ) (_hu : 0 < u) (_hv : 0 < v) :
    EqOnPositive (dirichletConvolution (pointMass (R := R) u) (pointMass v))
      (pointMass (u * v)) := by
  intro n hn
  rw [convolution_eq_sum_antidiagonal]
  calc
    _ = ∑ x ∈ n.divisorsAntidiagonal, (if x = (u, v) then (1 : R) else 0) := by
      apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ _
      by_cases ha : a = u <;> by_cases hb : b = v <;>
        simp [CoreSpec.pointMass, ha, hb]
    _ = pointMass (u * v) n := by
      simp [Finset.sum_ite_eq', Nat.mem_divisorsAntidiagonal, CoreSpec.pointMass, hn.ne', eq_comm]

private theorem toArithmeticFunction_constantOne {R : Type*} [Semiring R] :
    toArithmeticFunction (constantOne (R := R)) = (ζ : ArithmeticFunction R) := by
  apply ArithmeticFunction.ext
  intro n
  rcases n with _ | n
  · simp
  · rw [toArithmeticFunction_apply _ (Nat.succ_pos n), ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne (Nat.succ_ne_zero n)]
    simp [CoreSpec.constantOne]

private theorem toArithmeticFunction_moebius :
    toArithmeticFunction moebius = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
  apply ArithmeticFunction.ext
  intro n
  rcases n with _ | n
  · simp
  · rw [toArithmeticFunction_apply _ (Nat.succ_pos n), ArithmeticFunction.intCoe_apply]
    rfl

theorem moebius_inverse :
    EqOnPositive (dirichletConvolution moebius constantOne) (pointMass 1) ∧
      EqOnPositive (dirichletConvolution constantOne moebius) (pointMass 1) := by
  simp only [← toArithmeticFunction_eq_iff, toArithmeticFunction_mul,
    toArithmeticFunction_moebius, toArithmeticFunction_constantOne,
    toArithmeticFunction_pointMass_one, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.coe_zeta_mul_coe_moebius, and_self]

theorem moebius_prime_coeff (p : ℕ) (hp : p.Prime) (k : ℕ) :
    moebius (p ^ k) = if k = 0 then 1 else if k = 1 then -1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, CoreSpec.moebius]
  · rw [ite_eq_right hk]
    change (↑(ArithmeticFunction.moebius (p ^ k)) : ℂ) = _
    rw [ArithmeticFunction.moebius_apply_prime_pow hp hk]
    split_ifs <;> simp

theorem moebius_isMultiplicative : IsMultiplicative moebius := by
  rw [← toArithmeticFunction_isMultiplicative, toArithmeticFunction_moebius]
  exact ArithmeticFunction.isMultiplicative_moebius.intCast

theorem dirichletConvolution_isMultiplicative {R : Type*} [CommSemiring R] {f g : ℕ → R}
    (hf : IsMultiplicative f) (hg : IsMultiplicative g) :
    IsMultiplicative (dirichletConvolution f g) := by
  rw [← toArithmeticFunction_isMultiplicative, toArithmeticFunction_mul]
  exact ((toArithmeticFunction_isMultiplicative f).mpr hf).mul
    ((toArithmeticFunction_isMultiplicative g).mpr hg)

theorem constantOne_convolution_apply {R : Type*} [Semiring R] (f : ℕ → R) (n : ℕ)
    (_hn : 0 < n) : dirichletConvolution constantOne f n = ∑ d ∈ n.divisors, f d := by
  rw [convolution_eq_sum_antidiagonal,
    Nat.sum_divisorsAntidiagonal' (fun a b => constantOne (R := R) a * f b)]
  simp [CoreSpec.constantOne]

theorem constantOne_convolution_isAdditive {R : Type*} [Semiring R] {f : ℕ → R}
    (hf : SupportedOnPrimePowers f) : IsAdditive (dirichletConvolution constantOne f) := by
  classical
  have hsum (n : ℕ) (hn : 0 < n) :
      dirichletConvolution constantOne f n = ∑ d ∈ n.divisors.filter IsPrimePow, f d := by
    rw [constantOne_convolution_apply f n hn]
    symm
    apply Finset.sum_filter_of_ne
    intro d hd hfd
    by_contra hpow
    exact hfd (hf d (Nat.pos_of_mem_divisors hd) hpow)
  intro m n hm hn hc
  rw [hsum (m * n) (Nat.mul_pos hm hn), hsum m hm, hsum n hn,
    Nat.mul_divisors_filter_prime_pow hc, Finset.filter_union,
    Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hc)]

end

end ArithmeticShiftLaws
