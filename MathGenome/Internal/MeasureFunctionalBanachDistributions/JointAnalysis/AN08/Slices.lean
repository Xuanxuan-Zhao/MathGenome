import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Slices

namespace JointAnalysis.AN08

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The part of S strictly above the threshold for a real support functional. -/
abbrev sliceCut (S : Set X) (φ : X →L[ℝ] ℝ) (α : ℝ) : Set X :=
  Specs.JointAnalysis.AN08.sliceCut S φ α

/-- The data define a slice of a bounded nonempty set. -/
abbrev IsSliceData (S : Set X) (φ : X →L[ℝ] ℝ) (α : ℝ) : Prop :=
  Specs.JointAnalysis.AN08.IsSliceData S φ α

/-- A bounded nonempty set admitting slices of arbitrarily small norm diameter. -/
abbrev Dentable (S : Set X) : Prop :=
  Specs.JointAnalysis.AN08.Dentable S

end JointAnalysis.AN08
