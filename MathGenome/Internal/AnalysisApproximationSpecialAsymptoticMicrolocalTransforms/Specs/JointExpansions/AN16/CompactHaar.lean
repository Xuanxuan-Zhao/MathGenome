import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.GroupProbability
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic

open MeasureTheory AN06.Groups.Haar

namespace Specs.JointExpansions.AN16

universe u

/-- The left coset projection carries normalized Haar to an invariant probability.
The same normalization applies on the closed subgroup with its induced topology. -/
def compactCosetProbability : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (L : Subgroup G) (hL : IsClosed (L : Set G))
    [MeasurableSpace (G ⧸ L)] [BorelSpace (G ⧸ L)],
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
    let π : G → G ⧸ L := QuotientGroup.mk
    let ν := (compactHaar G).map π
    CompactSpace L ∧ CompactSpace (G ⧸ L) ∧ T2Space (G ⧸ L) ∧
    IsProbabilityMeasure (compactHaar L) ∧
    (∀ l : L, MeasurePreserving (fun x => l * x) (compactHaar L) (compactHaar L)) ∧
    MeasurePreserving π (compactHaar G) ν ∧ IsProbabilityMeasure ν ∧
    ∀ a : G, MeasurePreserving (fun x : G ⧸ L => a • x) ν ν

end Specs.JointExpansions.AN16
