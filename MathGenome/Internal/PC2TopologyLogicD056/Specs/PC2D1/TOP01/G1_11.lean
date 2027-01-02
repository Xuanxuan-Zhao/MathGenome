import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Simplex

namespace Specs.PC2D1.TOP01

def small_subdivision : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    ∃ K : ComplexIn n, FaceCompatibleValue K ∧ meshValue K < ε

def zero_mesh_subdivision : Prop :=
  ∃ K : ComplexIn 0, FaceCompatibleValue K ∧ meshValue K = 0

end Specs.PC2D1.TOP01
