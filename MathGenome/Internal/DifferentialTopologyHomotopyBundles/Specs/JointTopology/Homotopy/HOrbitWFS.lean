import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HKanQuillen
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitFactor

open CategoryTheory MorphismProperty HomotopicalAlgebra
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.OrbitWFS
open Factor
variable {G : Type u} [Group G] {C : Type (u+1)} [Category.{u} C]
  (E : Orbit G → C ⥤ SSet.{u})

def weak : MorphismProperty C := fun _ _ p => ∀ A, Spec.realizationWeak ((E A).map p)

def fib : MorphismProperty C :=
  fun _ _ p => ∀ A, SSet.modelCategoryQuillen.J.rlp ((E A).map p)

def cof : MorphismProperty C := (fib E ⊓ weak E).llp

def systems (T : Orbit G → SSet.{u} ⥤ C) : Prop :=
  IsWeakFactorizationSystem (cof E) (fib E ⊓ weak E) ∧
  IsWeakFactorizationSystem (cof E ⊓ weak E) (fib E) ∧
  (coproducts.{u} (generators horns T)).pushouts.transfiniteCompositionsOfShape ℕ ≤
    cof E ⊓ weak E ∧
  cof E ⊓ weak E ≤ (fib E).llp

def statement : Prop :=
  ∀ (M : ModelCategory SSet.{u}), Spec.IsKanQuillen M →
  ∀ (G : Type u) [Group G] [Finite G],
    systems evaluation (diagramTensor (G := G)) ∧
    systems (fun A => Spec.Phi G ⋙ evaluation A) orbitTensor

end JointTopology.Homotopy.Equivariant.Simplicial.OrbitWFS
