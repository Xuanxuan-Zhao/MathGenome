import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1038.Normal
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set TopologicalSpace MeasureTheory
open ExpandedFA.Distributions ExpandedFA.Sobolev

namespace Specs.NotesR057.D16.U1038

/-- R057-D16-1038. Absolute convergence and coordinate flux for real test functions. -/
def realFluxType : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
    C1Extension.IsC1Domain Ω →
    ∀ {ν : Fin d → Domain d → ℝ}, NormalValue Ω ν →
    ∀ {f : Domain d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∀ j : Fin d,
      IntegrableOn (fun x => fderiv ℝ f x (coordinateVector j)) (Ω : Set (Domain d)) ∧
      Integrable (fun x => f x * ν j x) (Trace.surfaceMeasure Ω) ∧
      (∫ x in (Ω : Set (Domain d)), fderiv ℝ f x (coordinateVector j)) =
        ∫ x, f x * ν j x ∂Trace.surfaceMeasure Ω

end Specs.NotesR057.D16.U1038
