import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_06

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open scoped InnerProductSpace ENat
namespace FourVolumeAnalysis.AN09.RayleighSpec
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Mathlib places the linear argument second. -/
def quotient (A : Operator ℂ H H) (x : A.domain) : ℝ :=
  (⟪(x : H), A x⟫_ℂ).re / ‖(x : H)‖ ^ 2

def lowerRange (E : ProjectionValuedMeasure ℝ H) (c : ℝ) : Submodule ℂ H :=
  LinearMap.range (E (Set.Iio c)).toLinearMap

def trialDimensions (A : Operator ℂ H H) (c : ℝ) : Set ℕ∞ :=
  {n | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧ L ≤ A.domain ∧
    (∀ x : A.domain, (x : H) ∈ L → (x : H) ≠ 0 → quotient A x < c) ∧
    (Module.rank ℂ L).toENat = n}

def counting : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    ∀ m : ℝ, (∀ x : A.domain, m * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re) →
    (∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = A) ∧
    ∀ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = A →
      E (Set.Iio m) = 0 ∧ ∀ c : ℝ,
      lowerRange E c ≤ A.domain ∧
      (∀ x : A.domain, (x : H) ∈ lowerRange E c → (x : H) ≠ 0 → quotient A x < c) ∧
      (∀ x : A.domain, (x : H) ∈ (lowerRange E c)ᗮ → (x : H) ≠ 0 → c ≤ quotient A x) ∧
      (Module.rank ℂ (lowerRange E c)).toENat = sSup (trialDimensions A c)

end FourVolumeAnalysis.AN09.RayleighSpec
