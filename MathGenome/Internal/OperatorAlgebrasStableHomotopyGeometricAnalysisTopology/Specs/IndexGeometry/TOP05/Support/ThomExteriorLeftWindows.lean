import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeTower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftStageAnalysis

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open P202.Cellular P202.Topology

def deep_incoming_spec : Prop :=
  ∀ {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B) {i : ℕ}
    {Z : H} (q : (seq M a.val).obj i ⟶ Z),
    (∀ l (e : i ≤ l), ∃ t : (seq M a.val).obj l ⟶ Z,
      q = (seq M a.val).map (homOfLE e) ≫ t) ↔
    ∀ (b : Vertex B) (u : Arrow b.val a.val) (n : ℕ),
      (∀ y, y ∈ skeleton b.val.base.X n) → coneMap M u i ≫ q = 0

def deep_null_iff_spec : Prop :=
  ∀ {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B) {i : ℕ}
    {Z : H} (q : (seq M a.val).obj i ⟶ Z),
    inc (layerCone M a.val.base) ⟨i⟩ ≫ q = 0 →
    ((∀ l (e : i ≤ l), ∃ t : (seq M a.val).obj l ⟶ Z,
      q = (seq M a.val).map (homOfLE e) ≫ t) ↔
    ∃ t : sl M a i ⟶ Z, bd (layerCone M a.val.base) ⟨i⟩ ≫ t = q ∧
      ∀ j (h : i < j), ∃ v : sl M a j ⟶ Z,
        (suspensionFunctor ⋙ L).map (((layers a.val.base).diagram M).map
          (homOfLE (show (⟨i⟩ : Filtration.Index) ≤ ⟨j⟩ from h.le))) ≫ v = t)

def unbounded_match_iff_spec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]
    (x : ∀ n : ℕ, Values M (connectedFamily B) n)
    (_hx : ∀ n, Coherent M (connectedFamily B) (x n) ∧ Lifts M F w (connectedFamily B) (x n))
    (a : Vertex B) {i j : ℕ} (h : i ≤ j),
    (∃ u : Values M (connectedFamily B) j,
      Coherent M (connectedFamily B) u ∧ Null M (connectedFamily B) u ∧
      ∀ (n : ℕ) (b : Vertex B) (v : Arrow b.val a.val),
        (∀ y, y ∈ skeleton b.val.base.X n) →
        restrict M (connectedFamily B) h u b ≫ M.arrow v.mor =
        restrict M (connectedFamily B) h (x j) b ≫ M.arrow v.mor) ↔
    ∃ p : Entry M a i,
      (∃ y : Values M (connectedFamily B) j, Coherent M (connectedFamily B) y ∧
        Lifts M F w (connectedFamily B) y ∧ restrict M (connectedFamily B) h y a = p) ∧
      ∀ l (e : i ≤ l), ∃ t : (seq M a.val).obj l ⟶ M.T a.val.base,
        p = (seq M a.val).map (homOfLE e) ≫ t

def projected_iff_spec : Prop :=
  ∀ {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B) {i j : ℕ}
    (h : i < j) (t : sl M a i ⟶ M.T a.val.base),
    bd (layerCone M a.val.base) ⟨i⟩ ≫ t ∈ images M a i j ↔
    ∃ v : sl M a j ⟶ M.T a.val.base,
      (∃ z : Values M (connectedFamily B) j, Coherent M (connectedFamily B) z ∧
        Null M (connectedFamily B) z ∧ z a = bd (layerCone M a.val.base) ⟨j⟩ ≫ v) ∧
      (suspensionFunctor ⋙ L).map (((layers a.val.base).diagram M).map
        (homOfLE (show (⟨i⟩ : Filtration.Index) ≤ ⟨j⟩ from h.le))) ≫ v = t

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
