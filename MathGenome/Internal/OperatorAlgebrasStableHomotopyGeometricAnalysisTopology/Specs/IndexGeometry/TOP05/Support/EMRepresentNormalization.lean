import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresentLetters

namespace IndexGeometry.TOP05.EMNormalizationSpec
open EMRepresentSpec OrthogonalSpec
universe u

def normalize : Prop :=
  ∀ ι : Family.{u}, Normalized ι → Represents ι →
    ∃ κ : Family.{u}, Normalized κ ∧ Represents κ ∧ Coefficients κ ∧
      ∀ (A : Type u) [AddCommGroup A] (h : IsSpectrum (LinearizeSpec.HB A)) (n : ℕ),
        Suspended (κ A n) (ev κ (sigma A h n))

end IndexGeometry.TOP05.EMNormalizationSpec
