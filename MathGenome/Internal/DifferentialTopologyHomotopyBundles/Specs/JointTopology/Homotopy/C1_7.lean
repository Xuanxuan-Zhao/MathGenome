import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPathFib

universe u v
namespace JointTopology.Homotopy.C1_7.Spec
open HCG HCG.Spec HReplacements.Spec C1_5.Spec
open scoped unitInterval

/-- TOP04-1.7. The homotopy on the mapping path space contracts as
the parameter decreases from one to zero. -/
def replacementsType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Generated X] [Generated Y] (f : C(X,Y)),
    (∃ (g : Generated (cylinder f)) (hi : Continuous (cylinderIn f)),
      @IsCofibration.{u,u,v} X (cylinder f) _ _ _ g ⟨_, hi⟩) ∧
    (∀ x, cylinderProj f (cylinderIn f x) = f x) ∧
    HCylinder.Spec.retracts (cylinderTarget f) (cylinderProj f) ∧
    (∃ (g : Generated (mappingPath f)) (hp : Continuous (pathProj f)),
      @IsHurewiczFibration.{u,u,u} (mappingPath f) Y _ _ g _ ⟨_, hp⟩) ∧
    (∀ x, pathProj f (constantPath f x) = f x) ∧
    Continuous (constantPath f) ∧ Continuous (pathSource f) ∧
    (∀ x, pathSource f (constantPath f x) = x) ∧
    (∃ H : C(kProd (mappingPath f) I, mappingPath f),
      (∀ z, H (forgetK.symm (z,0)) = constantPath f (pathSource f z)) ∧
      (∀ z, H (forgetK.symm (z,1)) = z) ∧
      ∀ x t, H (forgetK.symm (constantPath f x,t)) = constantPath f x) ∧
    ∀ y : Y, ∃ e : kSubspace (pathProj f ⁻¹' {y}) ≃ₜ hofib f y,
      ∀ z, (forgetK (e z)).val = (forgetK z).val

end JointTopology.Homotopy.C1_7.Spec
