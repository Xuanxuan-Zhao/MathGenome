import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Simplex

open D10Topology.Ch17
namespace Specs.PC2D1.TOP01

def pure_delta : Prop :=
  ∀ {n : ℕ} (K : ComplexIn n), IsTriangulationValue K →
    ∀ s ∈ maximalCells K, s.card = n + 1

def pure_face : Prop :=
  ∀ {n : ℕ} (K : ComplexIn n) (I : Finset (Fin (n + 1))),
    TriangulatesValue (restrictFaceValue K I) (originalFaceValue I) →
    ∀ s ∈ maximalCells (restrictFaceValue K I), s.card = I.card

def exists_compatible_triangulation : Prop :=
  ∀ {n : ℕ} (K : ComplexIn n), FaceCompatibleValue K →
    ∃ T : Triangulation (standardAffineSimplex n),
      T.complex = K ∧ Subdivision.FaceCompatible T ∧
      (∀ I, inducedComplex T I = restrictFaceValue K I) ∧
      mesh T.complex = meshValue K ∧ topCells T = topCellsValue K ∧
      (topCells T).card = (topCellsValue K).card

end Specs.PC2D1.TOP01
