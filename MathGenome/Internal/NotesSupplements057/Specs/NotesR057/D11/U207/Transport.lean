import MathGenome.Internal.RealAnalysis.Specs.D11.Ch03.LebesgueMeasures
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory D11.Ch03 Specs.D11.Ch03.LebesgueMeasures

namespace Specs.NotesR057.D11.U207

def integrable_completed_iff : Prop :=
  ∀ {d : ℕ} [NeZero d] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (u : Point d → F),
    (letI := lebesgueSpace_value d; Integrable u (lebesgue_value d)) ↔
      Integrable u (volume : Measure (Point d))

def integral_completed_eq : Prop :=
  ∀ {d : ℕ} [NeZero d] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (u : Point d → F),
    (letI := lebesgueSpace_value d; Integrable u (lebesgue_value d)) →
      (∫ x, u x ∂lebesgue_value d) = ∫ x, u x ∂volume

end Specs.NotesR057.D11.U207
