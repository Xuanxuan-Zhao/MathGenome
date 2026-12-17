import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core

open scoped BigOperators

namespace ArithmeticShiftLaws.ConvolutionRulesSpec

open CoreSpec

noncomputable section

/-- Bundle a function on positive integers by assigning zero at zero. -/
def toArithmeticFunction {R : Type*} [Zero R] (f : ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else f n, ite_eq_left rfl⟩

def toArithmeticFunctionType := ∀ {R : Type*} [Zero R], (ℕ → R) → ArithmeticFunction R

def toArithmeticFunction_mulStatement : Prop :=
  ∀ {R : Type*} [Semiring R] (f g : ℕ → R),
    toArithmeticFunction (dirichletConvolution f g) =
      toArithmeticFunction f * toArithmeticFunction g

def toArithmeticFunction_isMultiplicativeStatement : Prop :=
  ∀ {R : Type*} [MonoidWithZero R] (f : ℕ → R),
    (toArithmeticFunction f).IsMultiplicative ↔ IsMultiplicative f

def dirichletConvolution_congrStatement : Prop :=
  ∀ {R : Type*} [Semiring R] {f f' g g' : ℕ → R},
    EqOnPositive f f' → EqOnPositive g g' →
      EqOnPositive (dirichletConvolution f g) (dirichletConvolution f' g')

def dirichletConvolution_assocStatement : Prop :=
  ∀ {R : Type*} [Semiring R] (f g h : ℕ → R),
    EqOnPositive (dirichletConvolution (dirichletConvolution f g) h)
      (dirichletConvolution f (dirichletConvolution g h))

def dirichletConvolution_commStatement : Prop :=
  ∀ {R : Type*} [CommSemiring R] (f g : ℕ → R),
    EqOnPositive (dirichletConvolution f g) (dirichletConvolution g f)

def pointMass_one_unitStatement : Prop :=
  ∀ {R : Type*} [Semiring R] (f : ℕ → R),
    EqOnPositive (dirichletConvolution (pointMass 1) f) f ∧
      EqOnPositive (dirichletConvolution f (pointMass 1)) f

def pointMass_convolutionStatement : Prop :=
  ∀ {R : Type*} [Semiring R] (u v : ℕ), 0 < u → 0 < v →
    EqOnPositive (dirichletConvolution (pointMass (R := R) u) (pointMass v))
      (pointMass (u * v))

def moebius_inverseStatement : Prop :=
  EqOnPositive (dirichletConvolution moebius constantOne) (pointMass 1) ∧
    EqOnPositive (dirichletConvolution constantOne moebius) (pointMass 1)

/-- Coefficients of the local Möbius series (1-X), including the constant coefficient. -/
def moebius_prime_coeffStatement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ k : ℕ,
    moebius (p ^ k) = if k = 0 then 1 else if k = 1 then -1 else 0

def moebius_isMultiplicativeStatement : Prop :=
  IsMultiplicative moebius

def dirichletConvolution_isMultiplicativeStatement : Prop :=
  ∀ {R : Type*} [CommSemiring R] {f g : ℕ → R},
    IsMultiplicative f → IsMultiplicative g → IsMultiplicative (dirichletConvolution f g)

def constantOne_convolution_applyStatement : Prop :=
  ∀ {R : Type*} [Semiring R] (f : ℕ → R) (n : ℕ), 0 < n →
    dirichletConvolution constantOne f n = ∑ d ∈ n.divisors, f d

/-- On positive arguments the function vanishes away from positive powers of primes. -/
def SupportedOnPrimePowers {R : Type*} [Zero R] (f : ℕ → R) : Prop :=
  ∀ n : ℕ, 0 < n → ¬IsPrimePow n → f n = 0

def SupportedOnPrimePowersType := ∀ {R : Type*} [Zero R], (ℕ → R) → Prop

def constantOne_convolution_isAdditiveStatement : Prop :=
  ∀ {R : Type*} [Semiring R] {f : ℕ → R},
    SupportedOnPrimePowers f → IsAdditive (dirichletConvolution constantOne f)

/-- The convolution product of a list, with (delta_1) as the empty product. -/
def convolutionProduct {R : Type*} [Semiring R] (fs : List (ℕ → R)) : ℕ → R :=
  fs.foldr dirichletConvolution (pointMass 1)

def convolutionProductType := ∀ {R : Type*} [Semiring R], List (ℕ → R) → ℕ → R

/-- Finite sums of a scalar times a multiplicative function convolved with prime-power factors. -/
def InPrimePowerConvolutionClass (F : ℕ → ℂ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℂ) (m : Fin k → ℕ → ℂ) (η : Fin k → List (ℕ → ℂ)),
    (∀ i, IsMultiplicative (m i)) ∧
    (∀ i, ∀ f ∈ η i, SupportedOnPrimePowers f) ∧
    EqOnPositive F (fun n => ∑ i, c i * dirichletConvolution (m i) (convolutionProduct (η i)) n)

def InPrimePowerConvolutionClassType := (ℕ → ℂ) → Prop

/-- The smallest class containing the multiplicative and additive functions and closed under
linear combinations, convolution, and changing the value at zero. -/
def InGeneratedConvolutionClass (F : ℕ → ℂ) : Prop :=
  ∀ C : Set (ℕ → ℂ),
    (∀ f, IsMultiplicative f → f ∈ C) →
    (∀ f, IsAdditive f → f ∈ C) →
    (∀ f g, f ∈ C → EqOnPositive f g → g ∈ C) →
    (∀ c d : ℂ, ∀ f g, f ∈ C → g ∈ C → (fun n => c * f n + d * g n) ∈ C) →
    (∀ f g, f ∈ C → g ∈ C → dirichletConvolution f g ∈ C) →
    F ∈ C

def InGeneratedConvolutionClassType := (ℕ → ℂ) → Prop

end

end ArithmeticShiftLaws.ConvolutionRulesSpec
