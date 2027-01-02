import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Simplex
import Mathlib.Algebra.Ring.Parity

namespace Specs.PC2D1.TOP01

def sperner_odd : Prop :=
  ∀ {n : ℕ} (K : ComplexIn n), FaceCompatibleValue K →
    ∀ l : LabelingValue K, PositiveLabelsValue K l →
      Odd (fullyLabeledCellsValue K l).card

end Specs.PC2D1.TOP01
