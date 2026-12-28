import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitWFS
import Mathlib.CategoryTheory.Action.Limits

open CategoryTheory MorphismProperty HomotopicalAlgebra Limits
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.OrbitModels
open OrbitWFS

variable {G : Type u} [Group G] {C : Type (u+1)} [Category.{u} C]

def testedModel (E : Orbit G → C ⥤ SSet.{u}) : Prop :=
  ∃ N : ModelCategory C,
    letI := N
    weakEquivalences C = weak E ∧ fibrations C = fib E ∧ cofibrations C = cof E ∧
    HasFunctorialFactorization (cofibrations C) (trivialFibrations C) ∧
    HasFunctorialFactorization (trivialCofibrations C) (fibrations C)

def degreewise (U : C ⥤ SSet.{u}) : Prop :=
  ∀ n : SimplexCategoryᵒᵖ,
    let V := U ⋙ (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj n
    PreservesLimitsOfSize.{u,u} V ∧ PreservesColimitsOfSize.{u,u} V

def statement : Prop :=
  ∀ (M : ModelCategory SSet.{u}), Spec.IsKanQuillen M →
  ∀ (G : Type u) [Group G] [Finite G],
    testedModel (evaluation (G := G)) ∧
    testedModel (fun A => Spec.Phi G ⋙ evaluation A) ∧
    HasLimitsOfSize.{u,u} (Diagram G) ∧ HasColimitsOfSize.{u,u} (Diagram G) ∧
    HasLimitsOfSize.{u,u} (GSSet G) ∧ HasColimitsOfSize.{u,u} (GSSet G) ∧
    (∀ A : Orbit G, degreewise (evaluation A)) ∧ degreewise (Action.forget SSet.{u} G)

end JointTopology.Homotopy.Equivariant.Simplicial.OrbitModels
