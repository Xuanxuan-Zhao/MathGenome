import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Sobolev.SobolevTraceAndKernel

open Set TopologicalSpace MeasureTheory
open ExpandedFA.Distributions ExpandedFA.Sobolev.Trace

namespace Specs.NotesR057.D16.U1038

/-- R057-D16-1038. A normal is supplied in ambient coordinates. -/
def NormalType := {d : ℕ} → Opens (Domain d) → (Fin d → Domain d → ℝ) → Prop

/-- R057-D16-1038. The negative sublevel set is the interior side, so
the normalized gradient points outward at each boundary point. -/
def NormalValue {d : ℕ} (Ω : Opens (Domain d)) (ν : Fin d → Domain d → ℝ) : Prop :=
  (∀ j, AEStronglyMeasurable (ν j) (surfaceMeasure Ω)) ∧
  (∀ j, ∀ᵐ x ∂surfaceMeasure Ω, |ν j x| ≤ 1) ∧
  ∀ x ∈ frontier (Ω : Set (Domain d)),
    ∃ (U : Opens (Domain d)) (r : Domain d → ℝ),
      x ∈ U ∧ ContDiffOn ℝ 1 r U ∧ r x = 0 ∧
      (∀ y ∈ U, y ∈ Ω ↔ r y < 0) ∧
      0 < ∑ k : Fin d, (fderiv ℝ r x (coordinateVector k)) ^ 2 ∧
      ∀ j, ν j x = fderiv ℝ r x (coordinateVector j) /
        Real.sqrt (∑ k : Fin d, (fderiv ℝ r x (coordinateVector k)) ^ 2)

end Specs.NotesR057.D16.U1038
