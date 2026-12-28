import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FreeModules
import MathGenome.Internal.AlgebraCore.P103.Ch01.BalancedTensor

noncomputable section
namespace Specs.JointFoundations.FND08.Tensor
open FreeModules P103.BalancedTensor
universe u v w p v' w'

variable (R : Type u) [CommRing R] (M : Type v) (N : Type w)
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

def relationsType :=
  ∀ (R : Type u) [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N], Submodule R (M × N →₀ R)

def relations : Submodule R (M × N →₀ R) :=
  Submodule.span R {z |
    (∃ (x y : M) (b : N), z = generator R (x+y,b) - (generator R (x,b) + generator R (y,b))) ∨
    (∃ (a : M) (x y : N), z = generator R (a,x+y) - (generator R (a,x) + generator R (a,y))) ∨
    (∃ (r : R) (a : M) (b : N), z = generator R (r • a,b) - r • generator R (a,b)) ∨
    (∃ (r : R) (a : M) (b : N), z = generator R (a,r • b) - r • generator R (a,b))}

def ProductModuleType :=
  ∀ (R : Type u) [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N], Type (max u v w)

abbrev ProductModule := (M × N →₀ R) ⧸ relations R M N

def elementaryType :=
  ∀ (R : Type u) [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N], M → N → ProductModule R M N

def elementary (a : M) (b : N) : ProductModule R M N :=
  (relations R M N).mkQ (generator R (a,b))

def generationType : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N],
  Submodule.span R (Set.range (Function.uncurry (elementary R M N))) = ⊤

def universalType : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (P : Type p) [AddCommGroup P] [Module R P],
  ∃ e : (ProductModule R M N →ₗ[R] P) ≃ₗ[R] (M →ₗ[R] N →ₗ[R] P),
    (∀ h a b, e h a b = h (elementary R M N a b)) ∧
    (∀ f a b, e.symm f (elementary R M N a b) = f a b)

def comparisonType : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N],
  letI := commRightModule R M
  letI : Module R (Tensor R M N) := rightModule
  ∃ (e : ProductModule R M N ≃ₗ[R] TensorProduct R M N)
    (d : Tensor R M N ≃ₗ[R] TensorProduct R M N),
    (∀ a b, e (elementary R M N a b) = TensorProduct.tmul R a b) ∧
    (∀ a b, e.symm (TensorProduct.tmul R a b) = elementary R M N a b) ∧
    (∀ a b, d (tmul R a b) = TensorProduct.tmul R a b) ∧
    (∀ a b, d.symm (TensorProduct.tmul R a b) = tmul R a b) ∧
    ∀ (X : Type v') (Y : Type w') [AddCommGroup X] [AddCommGroup Y]
      [Module R X] [Module R Y] (f : M →ₗ[R] X) (g : N →ₗ[R] Y),
    letI := commRightModule R X
    letI : Module R (Tensor R X Y) := rightModule
    let fo : M →ₗ[Rᵐᵒᵖ] X := { f.toAddMonoidHom with
      map_smul' := fun r a => f.map_smul r.unop a }
    let k := mapRightLinear fo g (fun (r : R) b => g.map_smul r b)
    ∃ (e' : ProductModule R X Y ≃ₗ[R] TensorProduct R X Y)
      (d' : Tensor R X Y ≃ₗ[R] TensorProduct R X Y)
      (h : ProductModule R M N →ₗ[R] ProductModule R X Y),
      (∀ x y, e' (elementary R X Y x y) = TensorProduct.tmul R x y) ∧
      (∀ x y, d' (tmul R x y) = TensorProduct.tmul R x y) ∧
      (∀ a b, h (elementary R M N a b) = elementary R X Y (f a) (g b)) ∧
      (∀ z, e' (h z) = TensorProduct.map f g (e z)) ∧
      (∀ z, d' (k z) = TensorProduct.map f g (d z)) ∧
      (∀ z, h (e.symm z) = e'.symm (TensorProduct.map f g z)) ∧
      (∀ z, k (d.symm z) = d'.symm (TensorProduct.map f g z))

end Specs.JointFoundations.FND08.Tensor
