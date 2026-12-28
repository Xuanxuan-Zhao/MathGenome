import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SProduct
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularDomains
import Mathlib.Topology.Connected.Clopen

namespace JointTopology.Surgery.C8_18
open SmoothManifolds ModelData JointTopology.Whitney Set
noncomputable section

abbrev PlaneStar := {v : Euclidean 2 // v ≠ 0}
abbrev X : Set PlaneStar := univ
def projection (x : X) : ℝ := x.val.val 0

/-- Global ordinary coordinates fix the standard smooth structures. -/
def exampleType : Prop :=
  (∃ (S : Manifold 2 .euclidean PlaneStar) (T : Manifold 1 .euclidean ℝ)
      (D : Stratification S X Unit),
    (∃ c ∈ S.smoothStructure.val, c.source = univ ∧ ∀ v, (c v).val = v.val) ∧
    RegularDomainData.HasStandardRealChart T ∧
    (D.piece ()).carrier = X ∧ (D.piece ()).dim = 2 ∧ IsWhitney D ∧
    SubmersiveFamily D T projection) ∧
  ¬ IsCompact (projection ⁻¹' {0}) ∧
  ¬ IsProper projection ∧
  Nontrivial (ConnectedComponents (FiberAt projection 0)) ∧
  (∀ t : ℝ, t ≠ 0 → ConnectedSpace (FiberAt projection t) ∧
    Subsingleton (ConnectedComponents (FiberAt projection t))) ∧
  ¬ ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧
    ∃ e : ProductHomeo projection 0 U, ∀ z, projection (e z).val = z.2.val
end
end JointTopology.Surgery.C8_18
