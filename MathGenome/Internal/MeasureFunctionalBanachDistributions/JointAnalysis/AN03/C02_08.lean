import MathGenome.Internal.RealAnalysis.D11.Ch07.LusinRealLine

open MeasureTheory Specs.D11.Ch07.LusinRealLine

namespace JointAnalysis.AN03.C02_08

theorem lusin_real :
  ∀ (E : Set ℝ), MeasurableSet[realLebesgueSpace] E →
    ∀ (f : E → ℝ), @Measurable E ℝ (realLebesgueSpace.comap Subtype.val) (borel ℝ) f →
    ∀ ε : ℝ, 0 < ε →
      ∃ (F : Set ℝ) (hFE : F ⊆ E) (g : ℝ → ℝ),
        IsClosed F ∧ Continuous g ∧
        (volume : Measure ℝ).completion (E \ F) < ENNReal.ofReal ε ∧
        ∀ x : F, g x = f ⟨x, hFE x.property⟩ :=
  D11.Ch07.LusinRealLine.lusin_real

theorem lusin_complex :
  ∀ (E : Set ℝ), MeasurableSet[realLebesgueSpace] E →
    ∀ (f : E → ℂ), @Measurable E ℂ (realLebesgueSpace.comap Subtype.val) (borel ℂ) f →
    ∀ ε : ℝ, 0 < ε →
      ∃ (F : Set ℝ) (hFE : F ⊆ E) (g : ℝ → ℂ),
        IsClosed F ∧ Continuous g ∧
        (volume : Measure ℝ).completion (E \ F) < ENNReal.ofReal ε ∧
        ∀ x : F, g x = f ⟨x, hFE x.property⟩ :=
  D11.Ch07.LusinRealLine.lusin_complex

end JointAnalysis.AN03.C02_08
