import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeTower

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec

def persistent_reduction_spec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ x : ∀ i : ℕ, Values M G i,
      (∀ i, Coherent M G (x i) ∧ Lifts M F w G (x i)) →
      ∀ (a : {U : Object B // PathConnectedSpace U.base.X})
        (p : ∀ i : ℕ, (seq M (G a)).obj i ⟶ M.T (G a).base),
        (∀ i, Realized M F w G a i (p i)) →
        ((∃ y : ∀ i : ℕ, (seq M (G a)).obj i ⟶ M.T (G a).base,
          (∀ i j (h : i ≤ j), y i ∈ projected M G a h) ∧
          ∀ i, y i - (seq M (G a)).map (homOfLE (Nat.le_succ i)) ≫ y (i+1) =
            p i - (seq M (G a)).map (homOfLE (Nat.le_succ i)) ≫ p (i+1)) ↔
        ∀ i, ∃ v : Values M G i, Coherent M G v ∧ Lifts M F w G v ∧ v a = 0)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
