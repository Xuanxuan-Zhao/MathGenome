import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.TraceIdeals.WeylSumsProducts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

universe u
namespace NotesR057.D16.U1025.Spec
open ExpandedFA TraceIdeals CompactSpectral.SingularApproximation.Spec Finset

/-- D16 1025. The extended sum comparison also covers divergent series. -/
def SumBounds (a b : ℕ → ℝ) : Prop :=
  (∀ n, (∑ j ∈ range n, a j) ≤ ∑ j ∈ range n, b j) ∧
  ((∑' j, ENNReal.ofReal (a j)) ≤ ∑' j, ENNReal.ofReal (b j)) ∧
  (Summable b → Summable a ∧ (∑' j, a j) ≤ ∑' j, b j)

/-- D16 1025. No smoothness of the logarithmic transform is required. -/
def Comparisons (x y : ℕ → ℝ) : Prop :=
  (∀ g : ℝ → ℝ, g 0 = 0 → (∀ t, 0 ≤ t → 0 ≤ g t) →
    Monotone (fun t => g (Real.exp t)) →
    ConvexOn ℝ Set.univ (fun t => g (Real.exp t)) →
    SumBounds (fun j => g (x j)) (fun j => g (y j))) ∧
  (∀ p : ℝ, 0 < p → SumBounds (fun j => x j ^ p) (fun j => y j ^ p))

def ComplexWeyl : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H), Compactness.DefinitionsSpec.IsCompactLinearMapValue T.toLinearMap →
    ∀ ev : ℕ → ℂ, WeylSumsProducts.Spec.AdmissibleEigenvalueSequence T ev →
      Comparisons (fun j => ‖ev j‖) (fun j => SingularValueValue T (j+1))

def RealWeyl : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H), Compactness.DefinitionsSpec.IsCompactLinearMapValue T.toLinearMap →
    ∀ ev : ℕ → ℝ, WeylSumsProducts.Spec.Real.AdmissibleEigenvalueSequence T ev →
      Comparisons (fun j => ‖ev j‖) (fun j => SingularValueValue T (j+1))

end NotesR057.D16.U1025.Spec
