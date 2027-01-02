import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeTower

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs

def projected_layer_spec : Prop :=
  ∀ {B : BU} (M : Realization B) [Preadditive H] {i j : ℕ} {a : {U : Object B // PathConnectedSpace U.base.X}}
    (w : M.Invariance) {q : ((seq M a.val).obj i ⟶ M.T a.val.base)} (h : i ≤ j)
    (hq : q ∈ projected M (connectedFamily B) a h),
    ∃ t : (seq M a.val).obj i ⟶ M.T ((layers a.val.base).stage ⟨i⟩),
      t ≫ M.arrow ((layers a.val.base).incl ⟨i⟩) = q

def compact_dies_spec : Prop :=
  ∀ {B : BU} (M : Realization B) [Preadditive H]
    (a : {U : Object B // PathConnectedSpace U.base.X}) (i : ℕ)
    (A : H) (ha : CompactSpec.Compact A) (f : A ⟶ (seq M a.val).obj i),
    ∃ j, ∃ h : i ≤ j, f ≫ (seq M a.val).map (homOfLE h) = 0

def square_zero_spec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]
    (x : ∀ i : ℕ, Values M (connectedFamily B) i)
    (_hx : ∀ i, Coherent M (connectedFamily B) (x i) ∧ Lifts M F w (connectedFamily B) (x i))
    (a : {U : Object B // PathConnectedSpace U.base.X}),
    defect M F w a.val.base ≫ defect M F w a.val.base = 0

def finite_probe_approximation_spec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H]
    (x : ∀ i : ℕ, Values M (connectedFamily B) i)
    (_hx : ∀ i, Coherent M (connectedFamily B) (x i) ∧ Lifts M F w (connectedFamily B) (x i))
    (j : ℕ) {ι : Type*} [Finite ι]
    (a : ι → {U : Object B // PathConnectedSpace U.base.X}) (n : ι → ℕ) (h : ∀ t, n t ≤ j)
    (A : ι → H) (ha : ∀ t, CompactSpec.Compact (A t))
    (f : ∀ t, A t ⟶ (seq M (connectedFamily B (a t))).obj (n t)),
    ∃ z : Values M (connectedFamily B) j, Coherent M (connectedFamily B) z ∧
      Null M (connectedFamily B) z ∧ ∀ t,
        f t ≫ restrict M (connectedFamily B) (h t) z (a t) =
        f t ≫ restrict M (connectedFamily B) (h t) (x j) (a t)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
