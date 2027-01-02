import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftStageNaturality

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TelescopeSpec (next)
local notation "I₀" => Filtration.Index
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe v
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
  [p : Preadditive H] {J : Type v} (G : J → Object B)
namespace Support
section
open Filtration UnitDescent
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs
variable (E : Exhaustion B) (j : I₀) (n : ℕ)
variable (h : patches B n ⊆ E.sets j)
variable {X Y : Object B}

abbrev partCone (P : Base B) := (tower E P).cone M

def fromLayer (X : Object B) :
    ThomFunctorSpec.Over ((layers X.base).stage ⟨n⟩) (part E X.base j) :=
  ⟨⟨fun x => ⟨x.val,h (skeleton_support B n (X.cell n x.property))⟩,
    continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩

omit p in
theorem layer_part_square (X : Object B) :
    (layerCone M X.base).ι.app ⟨n⟩ ≫ 𝟙 _ =
      M.map (fromLayer E j n h X) ≫ (partCone M E X.base).ι.app j := by
  rw [Category.comp_id]
  change M.map ((layers X.base).incl ⟨n⟩) =
    M.map (fromLayer E j n h X) ≫ M.map (Filtration.inc E X.base j)
  rw [← M.compose]
  rfl

def compare (X : Object B) : (seq M X).obj n ⟶ rel (partCone M E X.base) j :=
  L.map (onCone _ _ (layer_part_square M E j n h X))

omit p in
theorem part_square (v : Arrow X Y) :
    (partCone M E X.base).ι.app j ≫ M.map v.mor =
      M.map (Filtration.push E v.mor j) ≫ (partCone M E Y.base).ι.app j := by
  change M.map (Filtration.inc E X.base j) ≫ M.map v.mor =
    M.map (Filtration.push E v.mor j) ≫ M.map (Filtration.inc E Y.base j)
  rw [← M.compose,← M.compose]
  rfl

def partMap (v : Arrow X Y) : rel (partCone M E X.base) j ⟶ rel (partCone M E Y.base) j :=
  L.map (onCone _ _ (part_square M E j v))


def overMap {P Q : Base B} (u : ThomFunctorSpec.Over P Q) :
    rel (partCone M E P) j ⟶ rel (partCone M E Q) j :=
  L.map (onCone (M.map (Filtration.push E u j)) (M.map u)
    (f := M.map (Filtration.inc E P j)) (g := M.map (Filtration.inc E Q j))
    (by rw [← M.compose,← M.compose]; rfl))

end
end Support

open Filtration UnitDescent FilteredTrace

structure JointFamily where
  d (i : I₀) (hi : Reedy.Covered (construction F M w).exhaustion (point B) i) (P : Base B) :
    rel (Support.partCone M (construction F M w).exhaustion P) i ⟶ M.T P
  lift (i : I₀) (hi : Reedy.Covered (construction F M w).exhaustion (point B) i) (P : Base B) :
    RelativeTower.inc (Support.partCone M (construction F M w).exhaustion P) i ≫ d i hi P = defect M F w P
  natural (i : I₀) (hi : Reedy.Covered (construction F M w).exhaustion (point B) i) {P Q : Base B}
      (u : ThomFunctorSpec.Over P Q) :
    d i hi P ≫ RelativeTower.inc (Support.partCone M (construction F M w).exhaustion P) i ≫ Support.overMap M (construction F M w).exhaustion i u =
      Support.overMap M (construction F M w).exhaustion i u ≫ d i hi Q ≫ RelativeTower.inc (Support.partCone M (construction F M w).exhaustion Q) i

def joint_liftsSpec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    Nonempty (JointFamily M F w)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
