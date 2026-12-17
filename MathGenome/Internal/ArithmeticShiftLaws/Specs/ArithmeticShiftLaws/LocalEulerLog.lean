import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConvolutionRules
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitLog
import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.RingTheory.PowerSeries.Inverse

namespace ArithmeticShiftLaws.LocalEulerLog.Specs

open CoreSpec ConvolutionRulesSpec

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The formal local series, whose coefficient at degree zero is the value at one. -/
def primeSeries (V : ℕ → A) (p : ℕ) : PowerSeries A :=
  PowerSeries.mk fun k => V (p ^ k)

/-- Divide the local series by the scalar series embedded in the same algebra.
The inverse uses the constant coefficient one. -/
noncomputable def normalizedFactor (χ : A →ₐ[ℂ] ℂ) (V : ℕ → A) (p : ℕ) : PowerSeries A :=
  primeSeries V p *
    (primeSeries (fun n => algebraMap ℂ A (χ (V n))) p).invOfUnit 1

abbrev primeSeriesType := type_of% @primeSeries
abbrev normalizedFactorType := type_of% @normalizedFactor

def normalizedFactorStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] (χ : A →ₐ[ℂ] ℂ)
    (V : ℕ → A), IsMultiplicative V → ∀ p : ℕ, p.Prime →
    let Q := normalizedFactor χ V p
    Q * primeSeries (fun n => algebraMap ℂ A (χ (V n))) p = primeSeries V p ∧
    PowerSeries.constantCoeff Q = 1 ∧
    ∀ k : ℕ, PowerSeries.coeff k (Q - 1) ∈ RingHom.ker χ.toRingHom

/-- In this statement, multiplication and powers inside the exponential are
Dirichlet convolution in the bundled arithmetic-function ring. Its unit is δ₁. -/
def expansionStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] (χ : A →ₐ[ℂ] ℂ)
    (V : ℕ → A), IsMultiplicative V → ∀ b : ℕ, 0 < b →
    (RingHom.ker χ.toRingHom) ^ b = ⊥ →
    ∃ H : ℕ → A, SupportedOnPrimePowers H ∧
      (∀ n : ℕ, H n ∈ RingHom.ker χ.toRingHom) ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ,
        H (p ^ k) = PowerSeries.coeff k
          (UnitLog.logOneAdd b (normalizedFactor χ V p - 1))) ∧
      EqOnPositive V (dirichletConvolution (fun n => algebraMap ℂ A (χ (V n)))
        (⇑(UnitLog.exp (A := ArithmeticFunction A) b (toArithmeticFunction H))))

end ArithmeticShiftLaws.LocalEulerLog.Specs
