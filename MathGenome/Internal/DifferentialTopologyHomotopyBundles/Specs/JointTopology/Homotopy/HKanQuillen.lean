import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimTests
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

open CategoryTheory HomotopicalAlgebra
universe u

namespace JointTopology.Homotopy.Equivariant.Simplicial.Spec

abbrev isKanQuillenType := ModelCategory SSet.{u} → Prop

/-- Ordinary simplicial model structure assumed in TOP04 5.27.
All three tests refer to the same supplied model structure. -/
def IsKanQuillen (M : ModelCategory SSet.{u}) : Prop :=
  letI := M
  (∀ {X Y : SSet.{u}} (f : X ⟶ Y), weakEquivalences SSet.{u} f ↔ realizationWeak f) ∧
  (∀ {X Y : SSet.{u}} (f : X ⟶ Y), fibrations SSet.{u} f ↔
    SSet.modelCategoryQuillen.J.rlp f) ∧
  (∀ {X Y : SSet.{u}} (f : X ⟶ Y), trivialFibrations SSet.{u} f ↔
    SSet.modelCategoryQuillen.I.rlp f)

end JointTopology.Homotopy.Equivariant.Simplicial.Spec
