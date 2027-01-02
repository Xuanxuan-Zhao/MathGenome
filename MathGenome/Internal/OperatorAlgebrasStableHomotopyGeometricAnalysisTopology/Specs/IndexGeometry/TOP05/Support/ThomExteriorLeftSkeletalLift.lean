import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeTower

open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec

open CellularFiltration JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs

def persistent_skeletal_lift_spec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ x : ∀ i : ℕ, Values M G i,
      (∀ i, Coherent M G (x i) ∧ Lifts M F w G (x i)) →
      ∀ (a : {U : Object B // PathConnectedSpace U.base.X})
        (p : ∀ i : ℕ, (seq M (G a)).obj i ⟶ M.T (G a).base),
        (∀ i, Realized M F w G a i (p i)) →
        ∀ (Y : H) (b : ∀ i : Filtration.Index, M.T ((layers a.val.base).stage i) ⟶ Y)
          (π : Y ⟶ M.T a.val.base),
          Nonempty (IsColimit (Cofan.mk Y b)) →
          (∀ i, b i ≫ π = M.arrow ((layers a.val.base).incl i)) →
          ∃ z : M.T a.val.base ⟶ Y, z ≫ π = defect M F w a.val.base ∧
            ∀ i : Filtration.Index, M.arrow ((layers a.val.base).incl i) ≫ z = 0

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
