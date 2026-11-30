import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LawvereTheory
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FreeMonadAlgebra
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Monad.Kleisli

/-! Independent specifications for the finite Kleisli Lawvere theory. -/

universe u

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.FiniteKleisliLawvereTheory

/-- The chosen finite set of arity `n`, in the universe of the base category. -/
abbrev Arity (n : Nat) : Type u := ULift.{u} (Fin n)

/-- A map of finite sets in the base category of the monad. -/
def liftMap {m n : Nat} (f : Fin m → Fin n) : Arity.{u} m ⟶ Arity.{u} n :=
  ↾fun i => ULift.up (f i.down)

/-- Bundle a tuple as a map out of the chosen finite set. -/
def componentsEquiv {m : Nat} {X : Type u} : (Fin m → X) ≃ (Arity.{u} m ⟶ X) where
  toFun f := ↾fun i => f i.down
  invFun f i := f (ULift.up i)
  left_inv _ := rfl
  right_inv f := by
    apply ConcreteCategory.hom_ext
    intro i
    cases i
    rfl

abbrev kleisliObj (T : Monad (Type u)) (n : Nat) : Kleisli T :=
  (Kleisli.Adjunction.toKleisli T).obj (Arity n)

/-- The full category of Kleisli maps between the chosen finite sets, indexed by arity. -/
abbrev FiniteKleisli (T : Monad (Type u)) :=
  InducedCategory (Kleisli T) (kleisliObj T)

end UniversalAlgebra.FiniteKleisliLawvereTheory

namespace Specs.UniversalAlgebra.FiniteKleisliLawvereTheory

open _root_.UniversalAlgebra
open _root_.UniversalAlgebra.FiniteKleisliLawvereTheory

variable (T : Monad (Type u))

def kleisliHomEquiv {n m : Nat} :
    (Fin m → T.obj (Arity n)) ≃ (kleisliObj T m ⟶ kleisliObj T n) where
  toFun f := ⟨componentsEquiv f⟩
  invFun f := componentsEquiv.symm f.of
  left_inv f := componentsEquiv.symm_apply_apply f
  right_inv f := Kleisli.hom_ext (componentsEquiv.apply_symm_apply f.of)

private def categoryData : ArityCategory.{u} where
  Hom n m := Fin m → T.obj (Arity n)
  id n := (kleisliHomEquiv T).symm (𝟙 (kleisliObj T n))
  comp f g := (kleisliHomEquiv T).symm (kleisliHomEquiv T g ≫ kleisliHomEquiv T f)
  id_comp f := by simp
  comp_id f := by simp
  assoc f g h := by simp [Category.assoc]

private def theoryData : LawvereTheoryData.{u} where
  toArityCategory := categoryData T
  pure f := (kleisliHomEquiv T).symm ((Kleisli.Adjunction.toKleisli T).map (liftMap f))
  pure_id n := congrArg (kleisliHomEquiv T).symm
    ((Kleisli.Adjunction.toKleisli T).map_id (Arity n))
  pure_comp f g := by
    change (kleisliHomEquiv T).symm ((Kleisli.Adjunction.toKleisli T).map
      (liftMap g ≫ liftMap f)) = _
    simp [categoryData]

private theorem restrict_pure {n m k : Nat} (f : Fin m → T.obj (Arity n))
    (g : Fin k → Fin m) : (theoryData T).comp f ((theoryData T).pure g) = f ∘ g := by
  change (kleisliHomEquiv T).symm
    (kleisliHomEquiv T ((kleisliHomEquiv T).symm
      ((Kleisli.Adjunction.toKleisli T).map (liftMap g))) ≫ kleisliHomEquiv T f) = _
  rw [Equiv.apply_symm_apply]
  change componentsEquiv.symm
    ((liftMap g ≫ T.η.app (Arity m)) ≫ T.map (componentsEquiv f) ≫ T.μ.app (Arity n)) = _
  rw [Category.assoc, ← T.η.naturality_assoc (componentsEquiv f), T.left_unit,
    Category.comp_id]
  rfl

def OfMonadType := Monad (Type u) → LawvereTheory.{u}

/-- The arity category obtained by reversing finite Kleisli composition. -/
def ofMonad : OfMonadType.{u} := fun T =>
  { toLawvereTheoryData := theoryData T
    power_bijective := by
      intro n m
      constructor
      · intro f g h
        funext i
        have hi := congrFun (congrFun h i) (0 : Fin 1)
        change ((theoryData T).comp f ((theoryData T).pure (fun _ : Fin 1 => i))) 0 =
          ((theoryData T).comp g ((theoryData T).pure (fun _ : Fin 1 => i))) 0 at hi
        rw [restrict_pure T f (fun _ : Fin 1 => i),
          restrict_pure T g (fun _ : Fin 1 => i)] at hi
        exact hi
      · intro a
        refine ⟨fun i => a i 0, ?_⟩
        funext i j
        change ((theoryData T).comp (fun i => a i 0)
          ((theoryData T).pure (fun _ : Fin 1 => i))) j = a i j
        rw [restrict_pure]
        have hj : j = 0 := Subsingleton.elim _ _
        rw [hj]
        rfl }

def KleisliHomEquivType :=
  ∀ (T : Monad (Type u)) {n m : Nat},
    (ofMonad T).Hom n m ≃ (kleisliObj T m ⟶ kleisliObj T n)

def HomEquivType :=
  ∀ (T : Monad (Type u)) (n m : Nat), (ofMonad T).Hom n m ≃ (Fin m → T.obj (Arity n))

def homEquiv : HomEquivType.{u} := fun _ _ _ => Equiv.refl _

def OperationEquivType :=
  ∀ (T : Monad (Type u)) (n : Nat), (ofMonad T).Hom n 1 ≃ T.obj (Arity n)

def operationEquiv : OperationEquivType.{u} := fun _ _ => Equiv.funUnique _ _

def IdentityApply : Prop :=
  ∀ (T : Monad (Type u)) (n : Nat) (i : Fin n),
    (ofMonad T).id n i = T.η.app (Arity n) (ULift.up i)

def CompositionApply : Prop :=
  ∀ (T : Monad (Type u)) {n m k : Nat}
    (f : (ofMonad T).Hom n m) (g : (ofMonad T).Hom m k) (i : Fin k),
    (ofMonad T).comp f g i = T.μ.app (Arity n) (T.map (componentsEquiv f) (g i))

def PureApply : Prop :=
  ∀ (T : Monad (Type u)) {n m : Nat} (f : Fin m → Fin n) (i : Fin m),
    (ofMonad T).pure f i = T.η.app (Arity n) (ULift.up (f i))

def CompositionPure : Prop :=
  ∀ (T : Monad (Type u)) {n m k : Nat} (f : (ofMonad T).Hom n m) (g : Fin k → Fin m),
    (ofMonad T).comp f ((ofMonad T).pure g) = f ∘ g

theorem comp_pure : CompositionPure.{u} :=
  fun T _ _ _ f g => restrict_pure T f g

def KleisliComparison : Prop :=
  ∀ T : Monad (Type u), ∃ e : IsoCat (ofMonad T).Obj (FiniteKleisli T)ᵒᵖ,
    (∀ X : (ofMonad T).Obj, e.functor.obj X = Opposite.op X.arity) ∧
    (∀ {n m : Nat} (f : (ofMonad T).Hom n m),
      HEq (e.functor.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj m) f).unop.hom
        (kleisliHomEquiv T f))

def PureComparison : Prop :=
  ∀ (T : Monad (Type u)) {n m : Nat} (f : Fin m → Fin n),
    kleisliHomEquiv T ((ofMonad T).pure f) =
      (Kleisli.Adjunction.toKleisli T).map (liftMap f)

def JPreservesFiniteProducts : Prop :=
  ∀ T : Monad (Type u), PreservesFiniteProducts (ofMonad T).J

def HasFiniteProducts : Prop :=
  ∀ T : Monad (Type u), Limits.HasFiniteProducts (ofMonad T).Obj

def ChosenSumIsProduct : Prop :=
  ∀ (T : Monad (Type u)) {I : Type u} (a : I → (ofMonad T).Obj) {p : Nat}
    (e : (Σ i, Fin (a i).arity) ≃ Fin p),
    Nonempty (IsLimit ((ofMonad T).toLawvereTheoryData.sumFan a e))

def ZerothPowerIsTerminal : Prop :=
  ∀ T : Monad (Type u), Nonempty (IsTerminal ((ofMonad T).obj 0))

def FreeAlgebraHomEquivType :=
  ∀ (T : Monad (Type u)) (n m : Nat),
    (ofMonad T).Hom n m ≃ (T.free.obj (Arity m) ⟶ T.free.obj (Arity n))

def freeAlgebraHomEquiv : FreeAlgebraHomEquivType.{u} := fun T n m =>
  componentsEquiv.trans (Specs.UniversalAlgebra.FreeMonadAlgebra.homEquivValue T (Arity m)
    (T.free.obj (Arity n))).symm

def FreeAlgebraExtension : Prop :=
  ∀ (T : Monad (Type u)) (n m : Nat) (f : (ofMonad T).Hom n m),
    (freeAlgebraHomEquiv T n m f).f = T.map (componentsEquiv f) ≫ T.μ.app (Arity n)

def FreeAlgebraRestriction : Prop :=
  ∀ (T : Monad (Type u)) (n m : Nat)
    (h : T.free.obj (Arity m) ⟶ T.free.obj (Arity n)),
    componentsEquiv ((freeAlgebraHomEquiv T n m).symm h) = T.η.app (Arity m) ≫ h.f

def FreeAlgebraIdentity : Prop :=
  ∀ (T : Monad (Type u)) (n : Nat),
    freeAlgebraHomEquiv T n n ((ofMonad T).id n) = 𝟙 (T.free.obj (Arity n))

def FreeAlgebraComposition : Prop :=
  ∀ (T : Monad (Type u)) {n m k : Nat} (f : (ofMonad T).Hom n m) (g : (ofMonad T).Hom m k),
    freeAlgebraHomEquiv T n k ((ofMonad T).comp f g) =
      freeAlgebraHomEquiv T m k g ≫ freeAlgebraHomEquiv T n m f

end Specs.UniversalAlgebra.FiniteKleisliLawvereTheory
