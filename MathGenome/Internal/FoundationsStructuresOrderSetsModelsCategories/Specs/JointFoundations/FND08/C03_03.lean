import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Tensor
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Adjunctions

noncomputable section
open CategoryTheory
namespace Specs.JointFoundations.FND08.FreeObjects
universe u v w p a b c

def words : Prop :=
  ∀ (X : Type u),
    (∀ l r : List (X × Bool), FreeGroup.mk l = FreeGroup.mk r ↔
      Relation.EqvGen FreeGroup.Red.Step l r) ∧
    (∀ (l r : List (X × Bool)) (x : X) (s : Bool),
      FreeGroup.mk (l ++ (x,s) :: (x,!s) :: r) = FreeGroup.mk (l ++ r)) ∧
    (∀ l r : List (X × Bool), FreeGroup.mk (l ++ r) = FreeGroup.mk l * FreeGroup.mk r) ∧
    (∀ x : X, FreeGroup.of x = FreeGroup.mk [(x,true)]) ∧
    Subgroup.closure (Set.range (FreeGroup.of : X → FreeGroup X)) = ⊤ ∧
    (IsEmpty X → ∀ z : FreeGroup X, z = 1)

def groupRestriction : Prop :=
  ∀ (X : Type u) (G : Type v) [Group G],
    ∃ e : (FreeGroup X →* G) ≃ (X → G),
      (∀ h x, e h x = h (FreeGroup.of x)) ∧
      (∀ f l, e.symm f (FreeGroup.mk l) =
        (l.map fun i => cond i.2 (f i.1) (f i.1)⁻¹).prod) ∧
      ∀ (Y : Type w) (H : Type p) [Group H] (f : Y → X) (k : G →* H) (h : FreeGroup X →* G),
        FreeGroup.lift.symm (k.comp (h.comp (FreeGroup.map f))) = k ∘ e h ∘ f

def groupAdjunction : Prop :=
  ∃ d : GrpCat.free ⊣ forget GrpCat.{u},
    (∀ (X : Type u) (G : GrpCat.{u}) (h : GrpCat.free.obj X ⟶ G) (x : X),
      d.homEquiv X G h x = h (FreeGroup.of x)) ∧
    (∀ (X Y : Type u) (f : X ⟶ Y) (x : X),
      GrpCat.free.map f (FreeGroup.of x) = FreeGroup.of (f x))

def moduleAdjunction : Prop :=
  ∀ (R : Type u) [Ring R], ∃ d : ModuleCat.free R ⊣ forget (ModuleCat.{u} R),
    (∀ (X : Type u) (M : ModuleCat.{u} R) (h : (ModuleCat.free R).obj X ⟶ M) (x : X),
      d.homEquiv X M h x = FreeModules.homEquiv R X M h.hom x) ∧
    (∀ (X Y : Type u) (f : X ⟶ Y) (x : X),
      (ModuleCat.free R).map f (FreeModules.generator R x) = FreeModules.generator R (f x))

variable (R : Type u) [CommRing R] (M : Type v) (N : Type w) (P : Type p)
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]

def Bil := {f : M × N → P //
  (∀ x y n, f (x+y,n) = f (x,n) + f (y,n)) ∧
  (∀ (r : R) x n, f (r • x,n) = r • f (x,n)) ∧
  (∀ m x y, f (m,x+y) = f (m,x) + f (m,y)) ∧
  (∀ (r : R) m y, f (m,r • y) = r • f (m,y))}

def tensorBijections : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) (N : Type w) (P : Type p)
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P],
  ∃ (e : (TensorProduct R M N →ₗ[R] P) ≃ Bil R M N P)
    (curry : Bil R M N P ≃ (M →ₗ[R] N →ₗ[R] P)),
    (∀ h m n, (e h).val (m,n) = h (TensorProduct.tmul R m n)) ∧
    (∀ f m n, curry f m n = f.val (m,n)) ∧
    (∀ h m n, curry (e h) m n = h (TensorProduct.tmul R m n))

def tensorNaturality : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) (N : Type w) (P : Type p)
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (X : Type a) (Y : Type b) (Z : Type c)
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
    (f : X →ₗ[R] M) (g : Y →ₗ[R] N) (k : P →ₗ[R] Z)
    (h : TensorProduct R M N →ₗ[R] P) (x : X) (y : Y),
    TensorProduct.map f g (TensorProduct.tmul R x y) = TensorProduct.tmul R (f x) (g y) ∧
    TensorProduct.curry (k.comp (h.comp (TensorProduct.map f g))) x y =
      k (TensorProduct.curry h (f x) (g y))

def tensorWith (B : ModuleCat.{u} R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj A := ModuleCat.of R (TensorProduct R A B)
  map f := ModuleCat.ofHom (TensorProduct.map f.hom LinearMap.id)
  map_id _ := ModuleCat.hom_ext TensorProduct.map_id
  map_comp f g := ModuleCat.hom_ext (TensorProduct.map_comp g.hom LinearMap.id f.hom LinearMap.id)

def homFrom (B : ModuleCat.{u} R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj C := ModuleCat.of R (B →ₗ[R] C)
  map {C D} f := ModuleCat.ofHom (LinearMap.llcomp R B C D f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

def tensorAdjunction : Prop :=
  ∀ (R : Type u) [CommRing R] (B : ModuleCat.{u} R),
    ∃ d : tensorWith R B ⊣ homFrom R B,
      ∀ (A C : ModuleCat.{u} R) (h : (tensorWith R B).obj A ⟶ C) (x : A) (y : B),
        let t : B →ₗ[R] C := d.homEquiv A C h x
        t y = h (TensorProduct.tmul R x y)

end Specs.JointFoundations.FND08.FreeObjects
