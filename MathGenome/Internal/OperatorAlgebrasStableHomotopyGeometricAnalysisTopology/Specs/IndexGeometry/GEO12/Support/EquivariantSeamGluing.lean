import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantExcision

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open Relative
def Spec.seamGluing : Prop :=
  cutoffSpec → splittingSpec →
  ∀ {L H G ι : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [Fintype ι] (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∀ {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
      {D T : Psi.Summand U} {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
      (p : Seam a b),
    ∀ {M : Manifold} [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
      (i : D01_02.Inclusion U M), Closed M → (∀ (g : G) x, i.f (g • x) = g • i.f x) →
    (∃ (p' : Seam a b) (S R : Psi.Summand M)
      (c : SummandAction (G := G) I S) (e : SummandAction (G := G) I R) (q : Seam c e),
      Path p p' ∧ Flat p' ∧ Nonempty (Extension i p' q) ∧ Flat q ∧
      Psi.HomogeneousSymbol 0 (extendSym (q.s 1)))
end IndexGeometry.GEO12.Equivariant
