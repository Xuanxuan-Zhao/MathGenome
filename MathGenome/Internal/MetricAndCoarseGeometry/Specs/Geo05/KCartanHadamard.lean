import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KUniversal
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLiftLength
import Mathlib.Topology.Homotopy.Contractible

/-! The metric Cartan–Hadamard theorem, C04.05. -/

set_option autoImplicit false

namespace Geo05.CartanHadamardSpec

open P202Specs.Topology
open Specs.Geo05

/-- The covering topology is induced by a complete CAT(0) length metric whose
distance is the infimum of lengths of projected curves. -/
def HasCompleteCATZeroLift.{u, v} {E : Type v} {Y : Type u} (τ : TopologicalSpace E)
    [MetricSpace Y] (p : E → Y) : Prop :=
  ∃ m : MetricSpace E,
    @KLiftLength.IsLiftedMetric E Y τ m _ p ∧
    @CompleteSpace E m.toPseudoMetricSpace.toUniformSpace ∧
    @Intrinsic.lengthSpaceValue E m ∧
    @ComparisonSpec.cat 0 E m

/-- The conclusion for any universal cover, represented as a surjective
covering projection from a simply connected total space. -/
def liftedMetricCATZero.{u, v} : Prop :=
  ∀ {Y : Type u} [MetricSpace Y] [ConnectedSpace Y] [CompleteSpace Y],
    Intrinsic.lengthSpaceValue Y → LocalUpperSpec.locallyCATZero Y →
    ∀ {E : Type v} [τ : TopologicalSpace E] [SimplyConnectedSpace E] (p : E → Y),
      IsCoveringMap p → Function.Surjective p → HasCompleteCATZeroLift τ p

/-- The canonical universal cover at each basepoint carries the lifted metric. -/
def universalCoverCATZero.{u} : Prop :=
  ∀ {Y : Type u} [MetricSpace Y] [ConnectedSpace Y] [CompleteSpace Y],
    Intrinsic.lengthSpaceValue Y → LocalUpperSpec.locallyCATZero Y →
    ∀ y : Y,
      let H : Subgroup (Pi1 Y y) := ⊥
      let p : SubgroupCover y H → Y := SubgroupCover.endpoint H
      IsCoveringMap p ∧ Function.Surjective p ∧ p (SubgroupCover.basepoint H) = y ∧
        SimplyConnectedSpace (SubgroupCover y H) ∧ HasCompleteCATZeroLift inferInstance p

/-- On a simply connected base, the original metric is CAT(0). -/
def simplyConnectedCATZero.{u} : Prop :=
  ∀ {Y : Type u} [MetricSpace Y] [CompleteSpace Y] [SimplyConnectedSpace Y],
    Intrinsic.lengthSpaceValue Y → LocalUpperSpec.locallyCATZero Y →
    ComparisonSpec.cat 0 Y

/-- A nonempty CAT(0) metric space is contractible. -/
def catZeroContractible.{u} : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X],
    ComparisonSpec.cat 0 X → ContractibleSpace X

end Geo05.CartanHadamardSpec
