import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.StoneTheorem

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups
open ExpandedFA.Semigroups.Stone
namespace FourVolumeAnalysis.AN09.StoneSpec
open SymmetricSpec NormalSpectralSpec PVMSpec
universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every real resolution in the formula restricts the canonical measure of C05-05. -/
def realResolution : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Operator ℂ H H) (F : ProjectionValuedMeasure ℝ H),
    pvmIntegralValue F Complex.ofReal = Q →
    ∃ h : normal Q, ∀ B : Set ℂ, MeasurableSet B →
      F (Complex.ofReal ⁻¹' B) = measureValue Q h B

def formula (Q : Operator ℂ H H) (U : UnitaryGroup H) : Prop :=
  ∃ F : ProjectionValuedMeasure ℝ H, pvmIntegralValue F Complex.ofReal = Q ∧
    ∀ t : ℝ, (U.operators t).toLinearIsometry.toContinuousLinearMap =
      F.spectralIntegral (fun r : ℝ => Complex.exp (Complex.I * (t : ℂ) * (r : ℂ)))

def graphs (U : UnitaryGroup H) (Q : Operator ℂ H H) : Prop :=
  DerivativeGraph U Q ∧ C0SemigroupSpec.generatorValue U.positive = Complex.I • Q

def forward : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : UnitaryGroup H),
    ∃ Q : Operator ℂ H H, selfAdjoint Q ∧ formula Q U ∧ graphs U Q ∧
      ∀ B : Operator ℂ H H, selfAdjoint B → formula B U → B = Q

def converse : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Operator ℂ H H), selfAdjoint Q →
    ∃ U : UnitaryGroup H, formula Q U ∧ graphs U Q

end FourVolumeAnalysis.AN09.StoneSpec
