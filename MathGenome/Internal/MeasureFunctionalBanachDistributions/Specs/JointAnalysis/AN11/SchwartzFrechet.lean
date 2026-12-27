import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Schwartz

namespace Specs.JointAnalysis.AN11.Schwartz
open TopologicalSpace

def frechetType : Prop :=
  ∀ d : ℕ, WithSeminorms (fun i : ℕ × ℕ => pValue (d := d) i.1 i.2) ∧
    LocallyConvexSpace ℝ (SpaceValue d) ∧ T2Space (SpaceValue d) ∧
    MetrizableSpace (SpaceValue d) ∧ CompleteSpace (SpaceValue d)

def diagonalType : Prop :=
  ∀ d : ℕ, Monotone (fun n => pValue (d := d) n n) ∧
    (∀ m N : ℕ, pValue (d := d) m N ≤ pValue (max m N) (max m N)) ∧
    WithSeminorms (fun n => pValue (d := d) n n)

end Specs.JointAnalysis.AN11.Schwartz
