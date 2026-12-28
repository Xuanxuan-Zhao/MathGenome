import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.GagliardoNirenberg

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
open scoped ENNReal NNReal

namespace FourVolumeAnalysis.AN17.WholeSobolev

abbrev Space (d : ℕ) := H1 (⊤ : Opens (Domain d)) 1
abbrev scalar (d : ℕ) :=
  (coordinateLp (⊤ : Opens (Domain d)) Exponent.two (0 : Fin 1)).comp
    (value ⊤ 1 Exponent.two)
abbrev grad (d : ℕ) := gradient (⊤ : Opens (Domain d)) 1 Exponent.two

def critical (d : ℕ) : ℝ≥0∞ := P102.Sobolev.criticalExponent d 2
def admissible (d : ℕ) (b : ℝ≥0∞) : Prop :=
  2 ≤ b ∧ (d = 2 → b ≠ ⊤) ∧ (3 ≤ d → b ≤ critical d)
def theta (d : ℕ) (b : ℝ≥0∞) : ℝ := d * (1/2 - b.toReal⁻¹)

namespace Spec

def Interpolation : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ b, admissible d b →
    ∃ C : ℝ, 0 < C ∧ ∀ u : Space d, MemLp (scalar d u) b volume ∧
      (eLpNorm (scalar d u) b volume).toReal ≤
        C * ‖grad d u‖ ^ theta d b * ‖scalar d u‖ ^ (1 - theta d b)

def Embedding : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ b, admissible d b →
    ∃ C : ℝ, 0 < C ∧ ∀ u : Space d, MemLp (scalar d u) b volume ∧
      (eLpNorm (scalar d u) b volume).toReal ≤ C * ‖u‖

def Critical : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∃ S : ℝ, 0 < S ∧ ∀ u : Space d,
    MemLp (scalar d u) (critical d) volume ∧
    S * (eLpNorm (scalar d u) (critical d) volume).toReal ^ 2 ≤ ‖grad d u‖ ^ 2

end Spec
end FourVolumeAnalysis.AN17.WholeSobolev
