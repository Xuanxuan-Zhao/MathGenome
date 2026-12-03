import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

/-! CW homotopy type and the Whitehead criterion for actual based loop spaces. -/

open CategoryTheory P202.Cellular
open scoped Simplicial Topology

universe u v

namespace KTheoryFoundations.TopologyLoopSpaceCWSpec

open TopologyModelSpec

/-- The entire endpoint-fixed compact-open loop space has a CW model with a
chosen zero-cell, with maps and homotopies preserving the chosen points. -/
def loopSpaceCW : Prop :=
  ∀ (X : SSet.{u}) (a : X _⦋0⦌),
    ∃ (Y : Type u) (t : TopologicalSpace Y) (c : @CWStructure Y t) (y : Y),
      letI : TopologicalSpace Y := t
      letI : CWStructure Y := c
      (∃ b : Cell Y 0, y ∈ openCell Y 0 b) ∧
        Nonempty (BasedHomotopyEquiv (Path.refl (vertex a)) y)

/-- A weak equivalence from any CW space to this loop space has an actual
homotopy inverse. The weak-equivalence hypothesis ranges over all components. -/
def loopSpaceWhitehead : Prop :=
  ∀ (X : SSet.{u}) (a : X _⦋0⦌)
    {W : Type v} [TopologicalSpace W] [CWStructure W]
    (f : C(W, Loops (vertex a))),
    IsWeakEquivalence f → P202Specs.Topology.HasHomotopyInverse f

end KTheoryFoundations.TopologyLoopSpaceCWSpec
