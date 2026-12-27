import MathGenome.Internal.RealAnalysis.Specs.D11.Ch07.LusinRealLine

open MeasureTheory Specs.D11.Ch07.LusinRealLine

namespace Specs.JointAnalysis.AN03.C02_08

def lusin_real : Prop :=
  ∀ (E : Set ℝ), MeasurableSet[realLebesgueSpace] E →
    ∀ (f : E → ℝ), @Measurable E ℝ (realLebesgueSpace.comap Subtype.val) (borel ℝ) f →
    ∀ ε : ℝ, 0 < ε →
      ∃ (F : Set ℝ) (hFE : F ⊆ E) (g : ℝ → ℝ),
        IsClosed F ∧ Continuous g ∧
        (volume : Measure ℝ).completion (E \ F) < ENNReal.ofReal ε ∧
        ∀ x : F, g x = f ⟨x, hFE x.property⟩

def lusin_complex : Prop :=
  ∀ (E : Set ℝ), MeasurableSet[realLebesgueSpace] E →
    ∀ (f : E → ℂ), @Measurable E ℂ (realLebesgueSpace.comap Subtype.val) (borel ℂ) f →
    ∀ ε : ℝ, 0 < ε →
      ∃ (F : Set ℝ) (hFE : F ⊆ E) (g : ℝ → ℂ),
        IsClosed F ∧ Continuous g ∧
        (volume : Measure ℝ).completion (E \ F) < ENNReal.ofReal ε ∧
        ∀ x : F, g x = f ⟨x, hFE x.property⟩

end Specs.JointAnalysis.AN03.C02_08
