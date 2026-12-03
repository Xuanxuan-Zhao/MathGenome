import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization

/-! The based inverse upgrade for geometric realization. -/

open CategoryTheory
open scoped Simplicial Topology

universe u

namespace KTheoryFoundations.PointedRealizationWhiteheadSpec

open TopologyModelSpec

/-- The actual realized simplicial map has a based homotopy inverse at the
specified vertices. -/
def realizedPointedWhitehead : Prop :=
  ∀ {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌),
    f.app _ x = y →
    IsWeakEquivalence (realization.map f).hom →
    ∃ e : BasedHomotopyEquiv (vertex x) (vertex y), e.forward.map = (realization.map f).hom

/-- A specified based right homotopy inverse of the actual realized map is
also a left homotopy inverse relative to the marked source vertex. -/
def realizedBasedRightInverse : Prop :=
  ∀ {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌),
    f.app _ x = y →
    IsWeakEquivalence (realization.map f).hom →
    ∀ s : BasedMap (vertex y) (vertex x),
      ((realization.map f).hom.comp s.map).HomotopicRel (ContinuousMap.id _) {vertex y} →
      (s.map.comp (realization.map f).hom).HomotopicRel (ContinuousMap.id _) {vertex x}

end KTheoryFoundations.PointedRealizationWhiteheadSpec
