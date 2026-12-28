import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.RayleighCount

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open scoped InnerProductSpace ENat
namespace FourVolumeAnalysis.AN09.OrderedSpec
open GraphFredholm.Spec
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def threshold (A : Operator ℂ H H) : EReal :=
  sInf ((fun t : ℝ => (t : EReal)) '' (Complex.ofReal ⁻¹' essentialSpectrumValue A))

def discreteAt (A : Operator ℂ H H) (t : ℝ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∀ w ∈ operatorSpectrum A, dist w (t : ℂ) < r → w = t) ∧
  Nontrivial (shiftValue A (t : ℂ)).ker ∧ FiniteDimensional ℂ (shiftValue A (t : ℂ)).ker

def multiplicity (A : Operator ℂ H H) (t : ℝ) : ℕ :=
  Module.finrank ℂ (shiftValue A (t : ℂ)).ker

def eligible (A : Operator ℂ H H) (j : ℕ) : Prop :=
  ∃ s : Finset ℝ, (∀ t ∈ s, (t : ℂ) ∈ operatorSpectrum A ∧ (t : EReal) < threshold A) ∧
    j ≤ ∑ t ∈ s, multiplicity A t

def ordered : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    ∀ m : ℝ, (∀ x : A.domain, m * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re) →
    (∀ b c : ℝ, (c : EReal) < threshold A →
      (Set.Icc b c ∩ (Complex.ofReal ⁻¹' operatorSpectrum A)).Finite) ∧
    (∀ t : ℝ, (t : ℂ) ∈ operatorSpectrum A → (t : EReal) < threshold A → discreteAt A t) ∧
    ∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = A ∧
      ∀ j : ℕ, 1 ≤ j → eligible A j →
        ∃ t : ℝ, (t : ℂ) ∈ operatorSpectrum A ∧ (t : EReal) < threshold A ∧
          (Module.rank ℂ (RayleighSpec.lowerRange E t)).toENat < j ∧
          (j : ℕ∞) ≤ (Module.rank ℂ (E (Set.Iic t)).range).toENat

end FourVolumeAnalysis.AN09.OrderedSpec
