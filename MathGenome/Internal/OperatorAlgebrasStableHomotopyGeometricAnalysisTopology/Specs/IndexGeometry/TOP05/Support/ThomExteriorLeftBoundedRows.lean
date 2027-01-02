import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftNormalizedLifts

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Filtration UnitDescent FilteredTrace
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs

def bounded_null_rowsSpec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    let E := (construction F M w).exhaustion
    ∃ (z : JointFamily M F w) (l : ℕ → Filtration.Index)
      (hl : ∀ n, Reedy.Covered E (point B) (l n)) (hp : ∀ n, patches B n ⊆ E.sets (l n)),
      let x : ∀ n, Values M G n := fun n a =>
        Support.compare M E (l n) n (hp n) (G a) ≫ z.d (l n) (hl n) (G a).base
      NormalizedFamily z ∧ Monotone l ∧ (∀ n, Lifts M F w G (x n)) ∧
      (∃ s : ∀ n a, (seq M (G a)).obj n ⟶ M.T (part E (G a).base (l (n+1))),
        ∀ n a, RelativeTower.inc (layerCone M (G a).base) ⟨n⟩ ≫ s n a = 0 ∧
          (x n - restrict M G (Nat.le_succ n) (x (n+1))) a =
            s n a ≫ M.arrow (Filtration.inc E (G a).base (l (n+1)))) ∧
      ∀ n a b (v : Arrow (G a) (G b)), ∃ r,
        gap M G (x n) v = bd (layerCone M (G a).base) ⟨n⟩ ≫
          (suspensionFunctor ⋙ L).map (M.map (Support.fromLayer E (l n) n (hp n) (G a))) ≫
          r ≫ M.arrow (Filtration.inc E (G b).base (l n))

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
