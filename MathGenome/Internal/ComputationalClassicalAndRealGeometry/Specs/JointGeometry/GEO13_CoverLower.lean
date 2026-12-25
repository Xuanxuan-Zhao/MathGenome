import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CoverDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas

namespace Specs.JointGeometry.CoverLower

open Set TopologicalSpace Specs.JointGeometry.CoverDimension

universe u

def closedSubspaceType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    (s : Set X) (hs : IsClosed s) [Nonempty s],
    letI : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
    dimensionValue s ≤ dimensionValue X

instance cubeCompact (n : ℕ) :
    CompactSpace (Icc (0 : Fin n → ℝ) 1) :=
  isCompact_iff_compactSpace.mp (show IsCompact (Icc (0 : Fin n → ℝ) 1) from by
    rw [← pi_univ_Icc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc)

instance cubeNonempty (n : ℕ) :
    Nonempty (Icc (0 : Fin n → ℝ) 1) :=
  ⟨⟨0, le_rfl, fun _ ↦ zero_le_one⟩⟩

def cubeLowerType : Prop :=
  ∀ n : ℕ, (n : ℕ∞) ≤ dimensionValue (Icc (0 : Fin n → ℝ) 1)

end Specs.JointGeometry.CoverLower
