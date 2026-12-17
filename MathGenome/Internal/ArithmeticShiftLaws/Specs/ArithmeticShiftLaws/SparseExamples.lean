import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeConvolutions

open Filter MeasureTheory

namespace ArithmeticShiftLaws.SparseExamplesSpec

/-- The positive prime powers have ordinary natural density zero. -/
def primePowers_densityZeroStatement : Prop :=
  Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter IsPrimePow).card : ℝ) / N)
    atTop (nhds 0)

/-- On one common uniform sample, every fixed finite family of translates of the prime
indicator and von Mangoldt function converges jointly in probability to zero. -/
def sparse_translates_tendstoInProbabilityStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : CoreSpec.IsCutoffSequence N)
    (k : ℕ) (h : Fin k → ℤ) (default : Fin k → ℂ) (f : Fin k → ℕ → ℂ),
    (∀ i, CoreSpec.EqOnPositive (f i) PrimeConvolutionsSpec.primeIndicator ∨
      CoreSpec.EqOnPositive (f i) (fun n => (CountingFunctionsSpec.vonMangoldt n : ℂ))) →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j =>
        (CoreSpec.uniformPrefix (N j) (hN.1 j) : Measure ℕ).real
          {n | ∃ i, ε ≤ ‖CoreSpec.signedExtension (default i) (f i) ((n : ℤ) + h i)‖})
        atTop (nhds 0)

end ArithmeticShiftLaws.SparseExamplesSpec
