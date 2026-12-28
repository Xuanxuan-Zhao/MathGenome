import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HReplacements
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_5

open scoped unitInterval
universe u v
namespace JointTopology.Homotopy.HCylinder.Spec
open HCG HCG.Spec HReplacements.Spec

def retracts {M Y : Type u} [TopologicalSpace M] [TopologicalSpace Y]
    (j : Y → M) (p : M → Y) : Prop :=
  Continuous j ∧ Continuous p ∧ (∀ b, p (j b) = b) ∧
  ∃ H : C(kProd M I, M), (∀ z, H (forgetK.symm (z, 0)) = z) ∧
    (∀ z, H (forgetK.symm (z, 1)) = j (p z)) ∧
    ∀ b t, H (forgetK.symm (j b, t)) = j b

def factorType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Generated X] [Generated Y] (f : C(X,Y)),
    (∃ (_g : Generated (cylinder f)) (hi : Continuous (cylinderIn f)),
      @C1_5.Spec.IsCofibration.{u,u,v} X (cylinder f) _ _ _ _g ⟨_, hi⟩) ∧
    (∀ a, cylinderProj f (cylinderIn f a) = f a) ∧
    retracts (cylinderTarget f) (cylinderProj f)

def reducedType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Generated X] [Generated Y] {x : X} {y : Y} (f : basedMap x y),
    Generated (reducedCylinder f) ∧ Continuous (reducedIn f) ∧
    reducedIn f x = reducedTarget f y ∧
    (∀ a, reducedProj f (reducedIn f a) = f.val a) ∧
    retracts (reducedTarget f) (reducedProj f)

end JointTopology.Homotopy.HCylinder.Spec
