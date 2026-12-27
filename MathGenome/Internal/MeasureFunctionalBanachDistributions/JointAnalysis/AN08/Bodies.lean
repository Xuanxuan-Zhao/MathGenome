import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies

noncomputable section
namespace JointAnalysis.AN08.John

abbrev Space := Specs.JointAnalysis.AN08.John.Space

abbrev ball (n : ℕ) [NeZero n] := Specs.JointAnalysis.AN08.John.ball n

variable {n : ℕ} [NeZero n]

abbrev IsSymmetricBody (K : Set (Space n)) :=
  Specs.JointAnalysis.AN08.John.IsSymmetricBody K

abbrev polar (K : Set (Space n)) := Specs.JointAnalysis.AN08.John.polar K

abbrev ellipsoid (a : Space n) (A : Space n ≃ₗ[ℝ] Space n) :=
  Specs.JointAnalysis.AN08.John.ellipsoid a A

abbrev IsEllipsoid (E : Set (Space n)) := Specs.JointAnalysis.AN08.John.IsEllipsoid E

/-- Maximality includes competitors with arbitrary centers.
Symmetry and convexity are separate hypotheses on the ambient body. -/
abbrev IsJohnPosition (K : Set (Space n)) := Specs.JointAnalysis.AN08.John.IsJohnPosition K

abbrev IsContactDecomposition (K : Set (Space n)) {m : ℕ}
    (u : Fin m → Space n) (c : Fin m → ℝ) :=
  Specs.JointAnalysis.AN08.John.IsContactDecomposition K u c

abbrev HasContactDecomposition (K : Set (Space n)) :=
  Specs.JointAnalysis.AN08.John.HasContactDecomposition K

end JointAnalysis.AN08.John
