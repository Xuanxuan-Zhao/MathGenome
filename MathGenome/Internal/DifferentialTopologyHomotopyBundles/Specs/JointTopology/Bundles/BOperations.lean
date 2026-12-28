import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal

namespace JointTopology.Bundles
open Specs.Geo0702.Core.Principal
universe u
variable {X Y E D : Type u}

/-- Subspace of the product of total spaces over a common base. -/
abbrev FiberProductTotal (π : E → X) (σ : D → X) :=
  {z : E × D // π z.1 = σ z.2}

def fiberProductProj (π : E → X) (σ : D → X) (z : FiberProductTotal π σ) : X :=
  π z.val.1

/-- Taking the base change map first in the fiber product gives pairs (y, e). -/
abbrev BundlePullbackTotal (π : E → X) (f : Y → X) := FiberProductTotal f π

def bundlePullbackProj (π : E → X) (f : Y → X) (z : BundlePullbackTotal π f) : Y :=
  z.val.1

def bundlePullbackMap (π : E → X) (f : Y → X) (z : BundlePullbackTotal π f) : E :=
  z.val.2

namespace Expected
abbrev FiberProductTotalType := type_of% @FiberProductTotal
abbrev FiberProductTotalValue : FiberProductTotalType := @FiberProductTotal
abbrev fiberProductProjType := type_of% @fiberProductProj
abbrev fiberProductProjValue : fiberProductProjType := @fiberProductProj
abbrev BundlePullbackTotalType := type_of% @BundlePullbackTotal
abbrev BundlePullbackTotalValue : BundlePullbackTotalType := @BundlePullbackTotal
abbrev bundlePullbackProjType := type_of% @bundlePullbackProj
abbrev bundlePullbackProjValue : bundlePullbackProjType := @bundlePullbackProj
abbrev bundlePullbackMapType := type_of% @bundlePullbackMap
abbrev bundlePullbackMapValue : bundlePullbackMapType := @bundlePullbackMap
abbrev PullbackTotalType := type_of% @PullbackTotal
abbrev PullbackTotalValue : PullbackTotalType := @PullbackTotal
abbrev pullbackType := type_of% @pullback
abbrev pullbackValue : pullbackType := @pullback
abbrev associatedSetoidType := type_of% @associatedSetoid
abbrev associatedSetoidValue : associatedSetoidType := @associatedSetoid
abbrev AssociatedTotalType := type_of% @AssociatedTotal
abbrev AssociatedTotalValue : AssociatedTotalType := @AssociatedTotal
abbrev associatedMkType := type_of% @associatedMk
abbrev associatedMkValue : associatedMkType := @associatedMk
abbrev associatedProjType := type_of% @associatedProj
abbrev associatedProjValue : associatedProjType := @associatedProj
def associatedRelationType : Prop := Specs.Geo0702.Core.Principal.associatedRelationType.{u}
end Expected
end JointTopology.Bundles
