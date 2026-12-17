import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountModel
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEstimates
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Probability.Distributions.Poisson.Basic

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.PoissonMomentsSpec

noncomputable section

/-- The moving band as an index set for the independent prime residues. -/
def bandPrimes (θ : ℝ) (N : ℕ) : Finset Nat.Primes :=
  (CountRowsSpec.poissonPrimeBand θ N).subtype Nat.Prime

/-- The proposed joint generating polynomial in the translated variables `w_s = z_s - 1`. -/
def shiftedBandPolynomial (θ : ℝ) (N : ℕ) (S : Finset ℚ) :
    MvPolynomial S ℂ := by
  classical
  exact ∏ p ∈ bandPrimes θ N,
    (1 + MvPolynomial.C ((1 : ℂ) / p.val) * ∑ s : S, MvPolynomial.X s)

abbrev bandPrimesType := type_of% @bandPrimes
abbrev shiftedBandPolynomialType := type_of% @shiftedBandPolynomial

def bandSumLimitsStatement : Prop :=
  ∀ θ : ℝ, 0 < θ →
    Tendsto (fun N => ∑ p ∈ bandPrimes θ N, (1 : ℝ) / p.val) atTop (𝓝 θ) ∧
    Tendsto (fun N => ∑ p ∈ bandPrimes θ N, ((1 : ℝ) / p.val) ^ 2) atTop (𝓝 0)

def bandIndependentStatement : Prop :=
  ∀ (θ : ℝ) (N : ℕ) (q : ℕ+) (S : Finset ℚ) (v : ℚ → ℝ),
    IndepFun (fun R (s : S) => CountModelSpec.modelPoissonPrimeCount θ N s.val R)
      (CountModelSpec.modelTruncatedCountSum N q S (some θ) v)
      CountModelSpec.independentPrimeResidues.toMeasure

def bandPgfStatement : Prop :=
  ∀ (θ : ℝ), 0 < θ → ∀ S : Finset ℚ, ∀ᶠ N in atTop, ∀ z : S → ℂ,
    (∫ R, ∏ s : S, z s ^ CountModelSpec.modelPoissonPrimeCount θ N s.val R
        ∂CountModelSpec.independentPrimeResidues.toMeasure) =
    ∏ p ∈ bandPrimes θ N, (1 + (∑ s : S, (z s - 1)) / p.val)

def bandPgfLimitStatement : Prop :=
  ∀ (θ : ℝ), 0 < θ → ∀ (S : Finset ℚ) (z : S → ℂ),
    Tendsto (fun N => ∏ p ∈ bandPrimes θ N, (1 + (∑ s : S, (z s - 1)) / p.val))
      atTop (𝓝 (∏ s : S, Complex.exp ((θ : ℂ) * (z s - 1))))

def bandCoefficientLimitStatement : Prop := by
  classical
  exact ∀ (θ : ℝ), 0 < θ → ∀ (S : Finset ℚ) (k : S →₀ ℕ),
    Tendsto (fun N => (shiftedBandPolynomial θ N S).coeff k) atTop
      (𝓝 (∏ s : S, (θ : ℂ) ^ k s / (k s).factorial))

def bandFactorialMomentsStatement : Prop :=
  ∀ (θ : ℝ) (hθ : 0 < θ) (S : Finset ℚ) (k : S → ℕ),
    Tendsto (fun N => ∫ R, ∏ s : S,
      ((CountModelSpec.modelPoissonPrimeCount θ N s.val R).descFactorial (k s) : ℝ)
      ∂CountModelSpec.independentPrimeResidues.toMeasure) atTop
      (𝓝 (∏ s : S, θ ^ k s))

def bandOrdinaryMomentsStatement : Prop :=
  ∀ (θ : ℝ) (hθ : 0 < θ) (S : Finset ℚ) (k : S → ℕ),
    Tendsto (fun N => ∫ R, ∏ s : S,
      (CountModelSpec.modelPoissonPrimeCount θ N s.val R : ℝ) ^ k s
      ∂CountModelSpec.independentPrimeResidues.toMeasure) atTop
      (𝓝 (∫ x : S → ℕ, ∏ s : S, (x s : ℝ) ^ k s
        ∂Measure.pi (fun _ : S => poissonMeasure ⟨θ, hθ.le⟩)))

end
end ArithmeticShiftLaws.PoissonMomentsSpec
