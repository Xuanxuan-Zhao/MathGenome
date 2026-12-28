import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.OrderedDiscrete

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open scoped InnerProductSpace ENat
namespace FourVolumeAnalysis.AN09.MinMaxSpec
open OrderedSpec RayleighSpec
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def values (A : Operator ℂ H H) (L : Submodule ℂ H) : Set ℝ :=
  {r | ∃ x : A.domain, (x : H) ∈ L ∧ (x : H) ≠ 0 ∧ quotient A x = r}

def trialSuprema (A : Operator ℂ H H) (j : ℕ) : Set ℝ :=
  {r | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧ L ≤ A.domain ∧
    Module.finrank ℂ L = j ∧ sSup (values A L) = r}

/-- The open and closed spectral counts bracket the index, including ties. -/
def minMax : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    ∀ m : ℝ, (∀ x : A.domain, m * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re) →
    (∀ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = A →
      ∀ c : ℝ, (Module.rank ℂ (lowerRange E c)).toENat = sSup (trialDimensions A c)) ∧
    ∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = A ∧
      ∀ j : ℕ, 1 ≤ j → eligible A j →
        ∃ t : ℝ, (t : ℂ) ∈ operatorSpectrum A ∧ (t : EReal) < threshold A ∧
          discreteAt A t ∧
          (Module.rank ℂ (lowerRange E t)).toENat < j ∧
          (j : ℕ∞) ≤ (Module.rank ℂ (E (Set.Iic t)).range).toENat ∧
          t = sInf (trialSuprema A j)

end FourVolumeAnalysis.AN09.MinMaxSpec
