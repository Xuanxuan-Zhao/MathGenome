import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftWindows

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open P202.Cellular P202.Topology

def deep_center_iff_invisible_spec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]
    (x : ∀ n : ℕ, Values M (connectedFamily B) n)
    (_hx : ∀ n, Coherent M (connectedFamily B) (x n) ∧ Lifts M F w (connectedFamily B) (x n))
    (a : Vertex B) (i : ℕ) (z : ℕ → Entry M a i),
    (∀ n, (∃ y : Values M (connectedFamily B) (i+1+n), Coherent M (connectedFamily B) y ∧
      Lifts M F w (connectedFamily B) y ∧
      restrict M (connectedFamily B) (show i ≤ i+1+n by omega) y a = z n) ∧
      ∀ l (e : i ≤ l), ∃ t : (seq M a.val).obj l ⟶ M.T a.val.base,
        z n = (seq M a.val).map (homOfLE e) ≫ t) →
    ∀ c : ℕ → (sl M a i ⟶ M.T a.val.base),
    (∀ n, bd (layerCone M a.val.base) ⟨i⟩ ≫ c n = z n - z 0) →
    (∀ n l (e : i < l), ∃ v : sl M a l ⟶ M.T a.val.base,
      (suspensionFunctor ⋙ L).map (((layers a.val.base).diagram M).map
        (homOfLE (show (⟨i⟩ : Filtration.Index) ≤ ⟨l⟩ from e.le))) ≫ v = c n) →
    ((∃ t : sl M a i ⟶ M.T a.val.base, ∀ n, ∃ v : sl M a (i+1+n) ⟶ M.T a.val.base,
      (∃ y : Values M (connectedFamily B) (i+1+n), Coherent M (connectedFamily B) y ∧
        Null M (connectedFamily B) y ∧ y a = bd (layerCone M a.val.base) ⟨i+1+n⟩ ≫ v) ∧
      (suspensionFunctor ⋙ L).map (((layers a.val.base).diagram M).map
        (homOfLE (show (⟨i⟩ : Filtration.Index) ≤ ⟨i+1+n⟩ from
          (show i ≤ i+1+n by omega)))) ≫ v = c n - t) ↔
    ∃ d : Summation.increments M, d ∈ Summation.invisible M a i ∧
      Summation.total M d = Summation.prescribed F M w)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
