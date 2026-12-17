import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Constructions.Pi

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.ValuationLawSpec

open CoreSpec

def prefix_dvd_probabilityStatement : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (d : ℕ),
    (uniformPrefix N hN : Measure ℕ).real {n | d ∣ n} =
      ((N / d : ℕ) : ℝ) / (N : ℝ)

def prime_pow_dvd_probability_leStatement : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (p k : ℕ), p.Prime →
    (uniformPrefix N hN : Measure ℕ).real {n | p ^ k ∣ n} ≤
      ((p : ℝ) ^ k)⁻¹

def prime_powers_dvd_probability_leStatement : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (Q : Finset ℕ), IsPrimeSet Q → ∀ k : ℕ → ℕ,
    (uniformPrefix N hN : Measure ℕ).real {n | ∀ p ∈ Q, p ^ k p ∣ n} ≤
      ∏ p ∈ Q, ((p : ℝ) ^ k p)⁻¹

/-- On the countable discrete tuple space, the limiting point masses are the product
of the geometric marginal masses. -/
def prime_exponents_probability_tendstoStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (Q : Finset ℕ), IsPrimeSet Q →
    ∀ k : ℕ → ℕ,
      Tendsto (fun j => (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real
        {n | ∀ p ∈ Q, primeExponent p n = k p}) atTop
        (𝓝 (∏ p ∈ Q, (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k p)⁻¹))

/-- Joint hit probabilities on every subset characterize the independent Bernoulli limit. -/
def exact_one_probability_tendstoStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (Q : Finset ℕ), IsPrimeSet Q →
    Tendsto (fun j => (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real
      {n | ∀ p ∈ Q, primeExponent p n = 1}) atTop
      (𝓝 (∏ p ∈ Q, ((p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)))

def prime_part_tightStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (Q : Finset ℕ), IsPrimeSet Q →
    PhaseClassSpec.IsTight N hN (fun _ n => (primePart Q n : ℝ))

def prime_exponents_probability_leStatement : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (Q : Finset ℕ), IsPrimeSet Q → ∀ k : ℕ → ℕ,
    (uniformPrefix N hN : Measure ℕ).real {n | ∀ p ∈ Q, primeExponent p n = k p} ≤
      ∏ p ∈ Q, ((p : ℝ) ^ k p)⁻¹

/-- The geometric success parameter for the valuation at a prime. -/
noncomputable def valuationParameter {p : ℕ} (hp : p.Prime) : unitInterval :=
  ⟨1 - (p : ℝ)⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)),
    sub_le_self _ (by positivity)⟩

def prime_exponents_law_tendstoStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (Q : Finset ℕ) (hQ : IsPrimeSet Q),
    Tendsto (fun j =>
      (uniformPrefix (N j) (hN.1 j)).map (fun n (p : Q) => primeExponent p n)) atTop
      (𝓝 (⟨Measure.pi (fun p : Q => ProbabilityTheory.geometricMeasure
        (valuationParameter (hQ p p.property))), inferInstance⟩ :
        ProbabilityMeasure (Q → ℕ)))

end ArithmeticShiftLaws.ValuationLawSpec
