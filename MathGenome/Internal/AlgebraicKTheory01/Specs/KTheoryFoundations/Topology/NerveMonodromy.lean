import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import Mathlib.Topology.Homotopy.Contractible

namespace KTheoryFoundations.NerveMonodromySpec

open CategoryTheory

universe u

/-- A category with contractible classifying space has a unique morphism
between every pair of objects in its ordinary groupoid completion. -/
def freeGroupoidUnique : Prop :=
  ∀ (D : Type u) [Category.{u} D],
    ContractibleSpace (TopologyModelSpec.realization.obj (nerve D)) →
      ∀ x y : FreeGroupoid D, Nonempty (Unique (x ⟶ y))

end KTheoryFoundations.NerveMonodromySpec
