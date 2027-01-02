import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftJointLifts

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Filtration UnitDescent FilteredTrace

def bounded_gap_stepsSpec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]
    (z : JointFamily M F w),
    let G := connectedFamily B
    let E := (construction F M w).exhaustion
    ∀ (i : ℕ → Filtration.Index) (hi : ∀ n, Reedy.Covered E (point B) (i n))
      (h : ∀ n, patches B n ⊆ E.sets (i n)),
      let x : ∀ n, Values M G n := fun n a =>
        Support.compare M E (i n) n (h n) (G a) ≫ z.d (i n) (hi n) (G a).base
      ∃ y : ∀ n, Values M G n, (∀ n, Null M G (y n)) ∧
        ∀ n a b (v : Arrow (G a) (G b)),
          gap M G (x n - y n) v =
            gap M G (restrict M G (Nat.le_succ n) (x (n+1) - y (n+1))) v

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
