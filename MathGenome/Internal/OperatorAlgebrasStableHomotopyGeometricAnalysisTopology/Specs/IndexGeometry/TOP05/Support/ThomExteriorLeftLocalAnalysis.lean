import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeTower

open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec

open CellularFiltration JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs

def LocalExtension.skeletal_alternative_spec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ x : ∀ i : ℕ, Values M G i,
      (∀ i, Coherent M G (x i) ∧ Lifts M F w G (x i)) →
      ∀ (a : {U : Object B // PathConnectedSpace U.base.X})
        (p : ∀ i : ℕ, (seq M (G a)).obj i ⟶ M.T (G a).base),
        (∀ i, Realized M F w G a i (p i)) →
        defect M F w a.val.base ≠ 0 →
        ∃ (Y Z : H)
          (b : ∀ i : Filtration.Index, M.T ((layers a.val.base).stage i) ⟶ Y)
          (π : Y ⟶ M.T a.val.base) (δ : M.T a.val.base ⟶ Z),
          Nonempty (IsColimit (Cofan.mk Y b)) ∧
          (∀ i, b i ≫ π = M.arrow ((layers a.val.base).incl i)) ∧
          (∀ S : H, ∀ v : S ⟶ M.T a.val.base, v ≫ δ = 0 ↔ ∃ l, l ≫ π = v) ∧
          (∀ S : H, CompactSpec.Compact S → ∀ v : S ⟶ M.T a.val.base, v ≫ δ = 0) ∧
          ((∃ r : Z ⟶ Y, δ ≫ r ≫ π = defect M F w a.val.base) ∨
            ∃ (i : ℕ) (y : (suspLayers M a.val.base).obj ⟨i⟩ ⟶ M.T a.val.base),
              bd (layerCone M a.val.base) ⟨i⟩ ≫ y =
                p i - (seq M (G a)).map (homOfLE (Nat.le_succ i)) ≫ p (i+1) ∧
              y ≫ δ ≠ 0)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
