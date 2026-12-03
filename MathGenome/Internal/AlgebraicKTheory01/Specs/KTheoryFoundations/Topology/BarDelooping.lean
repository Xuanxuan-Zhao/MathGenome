import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar

/-! The canonical delooping of group-like reduced Segal bars. -/

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace KTheoryFoundations.BarDeloopingSpec

open ReducedBarSpec TopologyModelSpec

local instance firstRowCompactlyGenerated (X : ReducedSimplicialBar.{u}) :
    CompactlyGeneratedSpace ((realizedRows X).space.obj (op ⦋1⦌)) :=
  kification_cg (SSet.toTop.obj (X.rows.obj (op ⦋1⦌)))

/-- The class of every edge has a two-sided inverse in the component monoid.
The three faces of a triangle represent its first edge, last edge, and
their composite. Thus the triangles below express the two inverse equations
on path components, using the multiplication determined by the Segal map. -/
def IsGrouplike (X : ReducedSimplicialBar.{u}) : Prop :=
  let B := (realizedRows X).space
  let e := monoidalUnit (realizedRows X)
  ∀ a : B.obj (op ⦋1⦌), ∃ b : B.obj (op ⦋1⦌),
    ∃ p q : B.obj (op ⦋2⦌),
      Joined (B.map (SimplexCategory.δ 2).op p) a ∧
      Joined (B.map (SimplexCategory.δ 0).op p) b ∧
      Joined (B.map (SimplexCategory.δ 1).op p) e ∧
      Joined (B.map (SimplexCategory.δ 2).op q) b ∧
      Joined (B.map (SimplexCategory.δ 0).op q) a ∧
      Joined (B.map (SimplexCategory.δ 1).op q) e

/-- The actual edge-loop map of the reduced bar is a weak equivalence. -/
def barDelooping : Prop :=
  ∀ X : ReducedSimplicialBar.{u}, IsSegal X → IsGrouplike X →
    IsWeakEquivalence (completionUnit (realizedRows X))

/-- The edge-loop maps commute with coherent monoidal maps. -/
def barDeloopingNaturality : Prop :=
  ∀ {X Y : ReducedSimplicialBar.{u}} (f : X.rows ⟶ Y.rows)
    (x : (realizedRows X).space.obj (op ⦋1⦌)),
    (completionMap (realizedRowsMap f)).map (completionUnit (realizedRows X) x) =
      completionUnit (realizedRows Y) ((realizedRowsMap f).app (op ⦋1⦌) x)

end KTheoryFoundations.BarDeloopingSpec
