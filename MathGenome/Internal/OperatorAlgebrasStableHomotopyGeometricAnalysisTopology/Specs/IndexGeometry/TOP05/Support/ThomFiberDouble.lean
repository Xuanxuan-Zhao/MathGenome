import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberVanishing

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Double
open BottSpaceSpec ThomFunctorSpec Filtration
set_option backward.isDefEq.respectTransparency false

def separateSpec : Prop :=
  ∀ {B : BU} (M : Realization B) (_ : M.Invariance) (E : Exhaustion B)
    [Preadditive H] (P : Base B) (i : Index),
    ∃ (Q : Base B) (u v : Over P Q),
      M.arrow (Filtration.push E u i) = M.arrow (Filtration.push E v i) ∧
      ∀ (j : Index) (h : i ≤ j) (Z : H) (w : M.T (part E P j) ⟶ Z),
        M.arrow (grow E P h) ≫ w = 0 →
        ∃ t : M.T (part E Q j) ⟶ Z,
          M.arrow (Filtration.push E u j) ≫ t = w ∧
          M.arrow (Filtration.push E v j) ≫ t = 0 ∧
          M.arrow (grow E Q h) ≫ t = 0

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Double
