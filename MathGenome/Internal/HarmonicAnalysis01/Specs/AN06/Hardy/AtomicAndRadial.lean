import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.AtomicBanach
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.TwoAtoms
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.RadialMaximal

/-! AN06-C06-01 on complex Euclidean Lebesgue classes. -/

open MeasureTheory

namespace Specs.AN06.Hardy

/-- The atomic model, its two-atom version, and recovery by each fixed radial kernel. -/
def atomicAndRadialType : Prop :=
  ∀ (d : ℕ), 0 < d →
    CompleteSpace (H1 d) ∧
    Function.Injective (embedding d) ∧
    (∀ f : L1 d, (∃ h : H1 d, embedding d h = f) ↔
      ∃ (a : ℕ → Atom d) (c : ℕ → ℂ),
        Summable (fun j => ‖c j‖) ∧ HasSum (fun j => c j • (a j).val) f) ∧
    (∀ h : H1 d, ‖embedding d h‖ ≤ ‖h‖ ∧ (∫ x, embedding d h x) = 0 ∧
      ‖h‖ = sInf {r : ℝ | ∃ (a : ℕ → Atom d) (c : ℕ → ℂ),
        Summable (fun j => ‖c j‖) ∧
        HasSum (fun j => c j • (a j).val) (embedding d h) ∧ (∑' j, ‖c j‖) = r}) ∧
    Dense {h : H1 d | ∃ (n : ℕ) (a : Fin n → Atom d) (c : Fin n → ℂ),
      embedding d h = ∑ j, c j • (a j).val} ∧
    (∃ C : ℝ, 0 < C ∧ ∀ f : L1 d,
      ((∃ h : H1 d, embedding d h = f) ↔ HasTwoAtomicSeries f) ∧
      ∀ h : H1 d, embedding d h = f →
        twoAtomicNorm f ≤ ‖h‖ ∧ ‖h‖ ≤ C * twoAtomicNorm f) ∧
    ∀ Φ : Fourier.Euclidean d → ℂ, IsRadialKernel Φ →
      (∀ f : L1 d, Measurable (radial Φ (f : Fourier.Euclidean d → ℂ))) ∧
      KernelCharacterization Φ

end Specs.AN06.Hardy
