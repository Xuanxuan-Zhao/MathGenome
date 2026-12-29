import MathGenome.Internal.RealAnalysis.D11.Ch09.PolarMeasure

open Set MeasureTheory D11.Ch03 D11.Ch03.LebesgueMeasures D11.Ch09.PolarMeasure

namespace Specs.NotesR057.D11.U111

/-- R057-D11-111. The coordinate is volume preserving, and the two
directions have the indicated cones and individual masses. -/
def polarOne : Prop :=
  (∀ s : Set ℝ, lebesgue 1 ((fun x : Point 1 => x 0) ⁻¹' s) = volume s) ∧
  (∃ p m : Sphere 1, p.val 0 = 1 ∧ m.val 0 = -1 ∧ p ≠ m ∧
    (∀ x : Sphere 1, x = p ∨ x = m) ∧
    closedCone {p} = (fun x : Point 1 => x 0) ⁻¹' Ioc 0 1 ∧
    closedCone {m} = (fun x : Point 1 => x 0) ⁻¹' Ico (-1) 0 ∧
    angularMeasure 1 {p} = 1 ∧ angularMeasure 1 {m} = 1) ∧
  angularMeasure 1 = Measure.count

end Specs.NotesR057.D11.U111
