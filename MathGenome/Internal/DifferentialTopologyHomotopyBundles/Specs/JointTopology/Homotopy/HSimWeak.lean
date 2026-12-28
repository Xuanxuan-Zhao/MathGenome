import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimTests
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

open CategoryTheory
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.Spec

def boundarySection : Prop :=
  ∀ {X Y : SSet.{u}} (p : X ⟶ Y),
    (∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p) →
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y ∧ Nonempty (SSet.Homotopy (p ≫ s) (𝟙 X))

def realizationWeakOfBoundary : Prop :=
  ∀ {X Y : SSet.{u}} (p : X ⟶ Y),
    (∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p) → realizationWeak p

def objectwiseWeakOfBoundary : Prop :=
  ∀ {G : Type u} [Group G] {F D : Diagram G} (η : F ⟶ D),
    (∀ (A : (Orbit G)ᵒᵖ) (n : ℕ), HasLiftingProperty (SSet.boundary n).ι (η.app A)) →
    objectwiseWeak η

end JointTopology.Homotopy.Equivariant.Simplicial.Spec
