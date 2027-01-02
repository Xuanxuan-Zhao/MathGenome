import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantExcision
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open ExpandedFA.Fredholm Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}


/-- Index of a continuous seam via a homogeneous representative on the same summands. -/
def ClosedValue (p : Seam a b) (k : G → ℂ → ℤ) : Prop :=
  ∃ r : Seam a b, Path p r ∧ Psi.HomogeneousSymbol 0 (extendSym (r.s 1)) ∧ Computes r k

namespace ClosedSpec

def closedValueUnique : Prop :=
  cutoffSpec → unitarizeSpec → strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    (hu : Closed U) (p : Seam a b), ∃! k, ClosedValue p k

def closedValueComputes : Prop :=
  cutoffSpec → unitarizeSpec → strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    (hu : Closed U) (p : Seam a b), Psi.HomogeneousSymbol 0 (extendSym (p.s 1)) →
    ∀ k, ClosedValue p k ↔ Computes p k

def closedValuePath : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}
    {p q : Seam a b}, Path p q → ∀ k, ClosedValue p k ↔ ClosedValue q k

def closedIndex : Prop :=
  unitarizeSpec → strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    (hu : Closed U) (p : Seam a b), Psi.HomogeneousSymbol 0 (extendSym (p.s 1)) →
    ∃! k, Computes p k

end ClosedSpec
end IndexGeometry.GEO12.Equivariant.Relative
