import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace KTheoryFoundations.AnodyneBaseChangeSpec

/-- Base change of a simplicial anodyne extension along a Kan fibration
induces a weak homotopy equivalence on geometric realizations. -/
def pullbackWeakEquivalence : Prop :=
  ∀ {P X E Y : SSet.{u}} {j : P ⟶ X} {k : P ⟶ E} {i : X ⟶ Y} {p : E ⟶ Y}
    [Fibration p], SSet.anodyneExtensions i → IsPullback j k i p →
      TopologyModelSpec.IsWeakEquivalence (SSet.toTop.map k).hom

end KTheoryFoundations.AnodyneBaseChangeSpec
