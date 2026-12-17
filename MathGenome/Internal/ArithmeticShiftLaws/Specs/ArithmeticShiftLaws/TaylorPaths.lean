import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Background

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.TaylorPathsSpec

noncomputable section

/-- The Taylor polynomial in the signed shift, evaluated at position x. -/
def taylorAngle (D : ℕ) (M t x : ℝ) (h : ℤ) : ℝ :=
  t * Real.log M + t * Real.log x +
    ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k * t * (h : ℝ) ^ (k + 1) /
      (((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * x ^ (k + 1))

/-- The normalized coefficient of an integer Fourier test, including degree zero. -/
def frequencyCoefficient {I : Type*} (S : Finset (I × ℤ)) (a : I × ℤ → ℤ)
    (M : ℝ) (t : I → ℝ) (k : ℕ) : ℝ :=
  (M ^ k)⁻¹ * ∑ p ∈ S, (a p : ℝ) * t p.1 * (p.2 : ℝ) ^ k

/-- Evaluate one coefficient vector on every integer shift. -/
def polynomialPath (D : ℕ) (c : Fin (D + 1) → Circle) (h : ℤ) : Circle :=
  ∏ k : Fin (D + 1), c k ^ (h ^ (k : ℕ))

def multiplicativeDifference (f : ℤ → Circle) (h : ℤ) : Circle :=
  f (h + 1) / f h

def uniformTaylorStatement : Prop :=
  ∀ {I : Type*} (N : ℕ → ℕ+) (t : ℕ → I → ℝ) (S : Finset (I × ℤ))
    (D : ℕ) (C K δ : ℝ),
    1 ≤ C → C < D → 0 ≤ K → 0 < δ →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ᶠ j in atTop, ∀ p ∈ S, |t j p.1| ≤ K * (((N j : ℕ) : ℝ) ^ C)) →
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ (n : ℕ), n ≤ (N j : ℕ) →
      δ ≤ (n : ℝ) / (N j : ℕ) → ∀ p ∈ S,
        0 < (n : ℤ) + p.2 ∧
        |t j p.1 * Real.log ((n : ℝ) + p.2) -
          taylorAngle D (N j : ℕ) (t j p.1) ((n : ℝ) / (N j : ℕ)) p.2| < ε

def uniformMonomialTaylorStatement : Prop :=
  ∀ {I : Type*} (N : ℕ → ℕ+) (t : ℕ → I → ℝ) (S : Finset (I × ℤ))
    (a : I × ℤ → ℤ) (D : ℕ) (C K δ : ℝ),
    1 ≤ C → C < D → 0 ≤ K → 0 < δ →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ᶠ j in atTop, ∀ p ∈ S, |t j p.1| ≤ K * (((N j : ℕ) : ℝ) ^ C)) →
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ (n : ℕ), n ≤ (N j : ℕ) →
      δ ≤ (n : ℝ) / (N j : ℕ) →
      let M : ℝ := (N j : ℕ)
      let x : ℝ := n / M
      let b := frequencyCoefficient S a M (t j)
      |(∑ p ∈ S, (a p : ℝ) * (t j p.1 * Real.log ((n : ℝ) + p.2))) -
        (b 0 * Real.log M + b 0 * Real.log x +
          ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k * b (k + 1) /
            (((k + 1 : ℕ) : ℝ) * x ^ (k + 1)))| < ε

def polynomialLimitStatement : Prop :=
  ∀ {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I) (D : I → ℕ) (C K : I → ℝ),
    (∀ i, 1 ≤ C i ∧ C i < D i ∧ 0 ≤ K i) →
    (∀ i, ∀ᶠ j in atTop, |t j i| ≤ K i * (((N j : ℕ) : ℝ) ^ (C i))) →
    ShiftLawSpec.IsPrefixLimitAlong N (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ →
    ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)),
      ∃ c : ∀ i, Fin (D i + 1) → Circle, ∀ (h : ℤ) (i : I),
        x.2.2 h i = polynomialPath (D i) (c i) h

def monomialDifferenceStatement : Prop :=
  ∀ {I : Type*} (S : Finset (I × ℤ)) (a : I × ℤ → ℤ) (D : ℕ)
    (T : ℤ → I → Circle),
    (∀ i, ∃ c : Fin (D + 1) → Circle, ∀ h, T h i = polynomialPath D c h) →
    ∀ h : ℤ, (multiplicativeDifference^[D + 1])
      (fun z => ∏ p ∈ S, T (z + p.2) p.1 ^ a p) h = 1

def allowedPolynomialLimitStatement : Prop :=
  ∀ {I : Type*} [Countable I] (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsAllowedBackground μ →
    ∃ D : I → ℕ, ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)),
      ∃ c : ∀ i, Fin (D i + 1) → Circle, ∀ (h : ℤ) (i : I),
        x.2.2 h i = polynomialPath (D i) (c i) h

def allowedMonomialDifferenceStatement : Prop :=
  ∀ {I : Type*} [Countable I] (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsAllowedBackground μ →
    ∃ D : I → ℕ, ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)),
      ∀ (S : Finset (I × ℤ)) (a : I × ℤ → ℤ) (m : ℕ),
        (∀ p ∈ S, D p.1 ≤ m) →
        ∀ h : ℤ, (multiplicativeDifference^[m + 1])
          (fun z => ∏ p ∈ S, x.2.2 (z + p.2) p.1 ^ a p) h = 1

def expandedStationaryStatement : Prop :=
  ∀ {I : Type*} [Countable I] (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsAllowedBackground μ →
    ShiftLawSpec.Stationary (BackgroundSpec.expandedBackgroundLaw μ)

abbrev taylorAngleType := type_of% @taylorAngle
abbrev frequencyCoefficientType := type_of% @frequencyCoefficient
abbrev polynomialPathType := type_of% @polynomialPath
abbrev multiplicativeDifferenceType := type_of% @multiplicativeDifference

end
end ArithmeticShiftLaws.TaylorPathsSpec
