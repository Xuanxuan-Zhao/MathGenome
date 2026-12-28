import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial

/-! Public names for the shared simplicial conventions of FND-08. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Simplicial
namespace JointFoundations.FND08
universe u

abbrev SimplexOrder := @Specs.JointFoundations.FND08.SimplexOrder
abbrev SimplicialSets := @Specs.JointFoundations.FND08.SimplicialSets.{u}
abbrev StandardSimplex := @Specs.JointFoundations.FND08.StandardSimplex.{u}
abbrev BoundaryInclusion := @Specs.JointFoundations.FND08.BoundaryInclusion.{u}
abbrev HornInclusion := @Specs.JointFoundations.FND08.HornInclusion.{u}
abbrev IsQuasicategory := @Specs.JointFoundations.FND08.IsQuasicategory.{u}
abbrev IsKanComplex := @Specs.JointFoundations.FND08.IsKanComplex.{u}
abbrev LiftsAgainst := @Specs.JointFoundations.FND08.LiftsAgainst.{u}
abbrev IsInnerFibration := @Specs.JointFoundations.FND08.IsInnerFibration.{u}
abbrev IsRightFibration := @Specs.JointFoundations.FND08.IsRightFibration.{u}
abbrev IsLeftFibration := @Specs.JointFoundations.FND08.IsLeftFibration.{u}
abbrev IsKanFibration := @Specs.JointFoundations.FND08.IsKanFibration.{u}
abbrev IsTrivialKanFibration := @Specs.JointFoundations.FND08.IsTrivialKanFibration.{u}
abbrev SimplicialExponential := @Specs.JointFoundations.FND08.SimplicialExponential.{u}
abbrev VertexComponents := @Specs.JointFoundations.FND08.VertexComponents.{u}
abbrev SameComponent := @Specs.JointFoundations.FND08.SameComponent.{u}
abbrev SimpliciallyHomotopic := @Specs.JointFoundations.FND08.SimpliciallyHomotopic.{u}
abbrev ElementaryHomotopyRel := @Specs.JointFoundations.FND08.ElementaryHomotopyRel.{u}
abbrev SimpliciallyHomotopicRel := @Specs.JointFoundations.FND08.SimpliciallyHomotopicRel.{u}
abbrev SimplicialHomotopyEquivalence := @Specs.JointFoundations.FND08.SimplicialHomotopyEquivalence.{u}
abbrev Realization := @Specs.JointFoundations.FND08.Realization.{u}
abbrev Singular := @Specs.JointFoundations.FND08.Singular.{u}
abbrev MapBasedCube := @Specs.JointFoundations.FND08.MapBasedCube.{u}
abbrev TopologicalWeakEquivalence := @Specs.JointFoundations.FND08.TopologicalWeakEquivalence.{u}
abbrev WeakHomotopyEquivalence := @Specs.JointFoundations.FND08.WeakHomotopyEquivalence.{u}

/-- Evaluation of the restricted Yoneda construction in degree n. -/
theorem exponential_degree (A Y : SSet.{u}) (n : ℕ) :
    (SimplicialExponential A Y) _⦋n⦌ = (A ⊗ Δ[n] ⟶ Y) := rfl

theorem component_eq_iff {X : SSet.{u}} (x y : X _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ SameComponent x y :=
  SSet.π₀.mk_eq_mk_iff x y

end JointFoundations.FND08
