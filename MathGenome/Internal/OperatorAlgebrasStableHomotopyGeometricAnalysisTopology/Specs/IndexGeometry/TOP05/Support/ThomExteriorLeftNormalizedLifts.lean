import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftJointLifts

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
open Filtration UnitDescent FilteredTrace
variable {B : BU} {M : Realization B} {F : BottSystem B} {w : M.Invariance}
  [p : Preadditive H]

def NormalizedFamily (z : JointFamily M F w) : Prop :=
  let E := (construction F M w).exhaustion
  (∀ i hi hj (P : Base B), ∃ t,
    z.d i hi P - advance (Support.partCone M E P) i ≫ z.d (next i) hj P =
      bd (Support.partCone M E P) i ≫ t ≫ M.arrow (Filtration.inc E P (next i))) ∧
  (∀ i hi {P Q : Base B} (u : ThomFunctorSpec.Over P Q), ∃ s,
    z.d i hi P ≫ M.arrow u - Support.overMap M E i u ≫ z.d i hi Q =
      bd (Support.partCone M E P) i ≫ s ≫ M.arrow (Filtration.inc E Q i))

def normalized_joint_liftsSpec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    ∃ z : JointFamily M F w, NormalizedFamily z

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
