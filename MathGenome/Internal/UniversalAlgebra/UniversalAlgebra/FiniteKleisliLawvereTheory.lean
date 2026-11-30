import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FiniteKleisliLawvereTheory
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FreeMonadAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LawvereTheory

/-! The finite Kleisli Lawvere theory and its comparison with finite free algebras. -/

universe u

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra

/-- The Lawvere theory of finite operations of a set monad.
The construction uses only the monad laws, so it applies in particular to finitary monads. -/
abbrev LawvereTheory.ofMonad (T : Monad (Type u)) : LawvereTheory.{u} :=
  Specs.UniversalAlgebra.FiniteKleisliLawvereTheory.ofMonad T

namespace FiniteKleisliLawvereTheory

variable (T : Monad (Type u))

/-- An arrow `n ⟶ m` is a tuple of `m` elements of `T n`. -/
def homEquiv (n m : Nat) : (LawvereTheory.ofMonad T).Hom n m ≃ (Fin m → T.obj (Arity n)) :=
  Equiv.refl _

/-- A one-component tuple is identified with its component. -/
def operationEquiv (n : Nat) : (LawvereTheory.ofMonad T).Operation n ≃ T.obj (Arity n) :=
  Equiv.funUnique _ _

/-- Reverse the direction of an arrow by bundling its tuple as a Kleisli map. -/
abbrev kleisliHomEquiv {n m : Nat} :
    (LawvereTheory.ofMonad T).Hom n m ≃ (kleisliObj T m ⟶ kleisliObj T n) :=
  Specs.UniversalAlgebra.FiniteKleisliLawvereTheory.kleisliHomEquiv T

@[simp] theorem id_apply (n : Nat) (i : Fin n) :
    (LawvereTheory.ofMonad T).id n i = T.η.app (Arity n) (ULift.up i) :=
  rfl

theorem comp_apply {n m k : Nat} (f : (LawvereTheory.ofMonad T).Hom n m)
    (g : (LawvereTheory.ofMonad T).Hom m k) (i : Fin k) :
    (LawvereTheory.ofMonad T).comp f g i = T.μ.app (Arity n) (T.map (componentsEquiv f) (g i)) :=
  rfl

@[simp] theorem pure_apply {n m : Nat} (f : Fin m → Fin n) (i : Fin m) :
    (LawvereTheory.ofMonad T).pure f i = T.η.app (Arity n) (ULift.up (f i)) :=
  rfl

/-- Precomposition by a pure map in Kleisli coordinates is restriction of the tuple. -/
@[simp] theorem comp_pure {n m k : Nat} (f : (LawvereTheory.ofMonad T).Hom n m)
    (g : Fin k → Fin m) :
    (LawvereTheory.ofMonad T).comp f ((LawvereTheory.ofMonad T).pure g) = f ∘ g :=
  Specs.UniversalAlgebra.FiniteKleisliLawvereTheory.comp_pure T f g

@[simp] theorem kleisliHomEquiv_pure {n m : Nat} (f : Fin m → Fin n) :
    kleisliHomEquiv T ((LawvereTheory.ofMonad T).pure f) =
      (Kleisli.Adjunction.toKleisli T).map (liftMap f) :=
  (kleisliHomEquiv T).apply_symm_apply _

/-- The arity-preserving functor to the opposite of the finite Kleisli category. -/
def kleisliFunctor : (LawvereTheory.ofMonad T).Obj ⥤ (FiniteKleisli T)ᵒᵖ where
  obj X := Opposite.op X.arity
  map f := Quiver.Hom.op (InducedCategory.homMk (kleisliHomEquiv T f))
  map_id X := by
    apply Quiver.Hom.unop_inj
    apply InducedCategory.hom_ext
    exact (kleisliHomEquiv T).apply_symm_apply (𝟙 (kleisliObj T X.arity))
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply InducedCategory.hom_ext
    exact (kleisliHomEquiv T).apply_symm_apply (kleisliHomEquiv T g ≫ kleisliHomEquiv T f)

def fullyFaithfulKleisliFunctor : (kleisliFunctor T).FullyFaithful where
  preimage f := (kleisliHomEquiv T).symm f.unop.hom
  map_preimage f := by
    apply Quiver.Hom.unop_inj
    apply InducedCategory.hom_ext
    exact (kleisliHomEquiv T).apply_symm_apply f.unop.hom
  preimage_map f := (kleisliHomEquiv T).symm_apply_apply f

instance : (kleisliFunctor T).IsIso where
  full := (fullyFaithfulKleisliFunctor T).full
  faithful := (fullyFaithfulKleisliFunctor T).faithful
  bijective_obj :=
    ⟨fun _ _ h => congrArg (LawvereTheory.ofMonad T).obj (congrArg Opposite.unop h),
      fun Y => ⟨(LawvereTheory.ofMonad T).obj Y.unop, rfl⟩⟩

theorem exists_kleisliIso :
    Specs.UniversalAlgebra.FiniteKleisliLawvereTheory.KleisliComparison.{u} :=
  fun T => ⟨(kleisliFunctor T).asIsomorphism, fun _ => rfl, fun _ => HEq.rfl⟩

theorem preservesFiniteProductsJ : PreservesFiniteProducts (LawvereTheory.ofMonad T).J :=
  inferInstance

theorem hasFiniteProducts : HasFiniteProducts (LawvereTheory.ofMonad T).Obj :=
  inferInstance

theorem sumFan_isLimit {I : Type u} (a : I → (LawvereTheory.ofMonad T).Obj) {p : Nat}
    (e : (Σ i, Fin (a i).arity) ≃ Fin p) :
    Nonempty (IsLimit ((LawvereTheory.ofMonad T).toLawvereTheoryData.sumFan a e)) :=
  LawvereTheory.sumFan_isLimit _ a e

theorem zero_isTerminal : Nonempty (IsTerminal ((LawvereTheory.ofMonad T).obj 0)) :=
  LawvereTheory.zero_isTerminal _

/-- Extend the tuple of images of the generators to a map of free algebras. -/
def freeAlgebraHomEquiv (n m : Nat) :
    (LawvereTheory.ofMonad T).Hom n m ≃ (T.free.obj (Arity m) ⟶ T.free.obj (Arity n)) :=
  componentsEquiv.trans (FreeMonadAlgebra.homEquiv T (Arity m) (T.free.obj (Arity n))).symm

@[simp] theorem freeAlgebraHomEquiv_apply_f (n m : Nat) (f : (LawvereTheory.ofMonad T).Hom n m) :
    (freeAlgebraHomEquiv T n m f).f = T.map (componentsEquiv f) ≫ T.μ.app (Arity n) :=
  FreeMonadAlgebra.homEquiv_symm_apply T (P := Arity m) (A := T.free.obj (Arity n))
    (componentsEquiv f)

@[simp] theorem freeAlgebraHomEquiv_symm_apply (n m : Nat)
    (h : T.free.obj (Arity m) ⟶ T.free.obj (Arity n)) :
    componentsEquiv ((freeAlgebraHomEquiv T n m).symm h) = T.η.app (Arity m) ≫ h.f := by
  change componentsEquiv (componentsEquiv.symm
    (FreeMonadAlgebra.homEquiv T (Arity m) (T.free.obj (Arity n)) h)) = _
  rw [Equiv.apply_symm_apply, FreeMonadAlgebra.homEquiv_apply]

@[simp] theorem freeAlgebraHomEquiv_id (n : Nat) :
    freeAlgebraHomEquiv T n n ((LawvereTheory.ofMonad T).id n) = 𝟙 (T.free.obj (Arity n)) := by
  apply Monad.Algebra.Hom.ext
  rw [freeAlgebraHomEquiv_apply_f, Monad.Algebra.id_f]
  exact T.right_unit (Arity n)

/-- Extension turns substitution into composition of free algebra maps in the opposite order. -/
theorem freeAlgebraHomEquiv_comp {n m k : Nat} (f : (LawvereTheory.ofMonad T).Hom n m)
    (g : (LawvereTheory.ofMonad T).Hom m k) :
    freeAlgebraHomEquiv T n k ((LawvereTheory.ofMonad T).comp f g) =
      freeAlgebraHomEquiv T m k g ≫ freeAlgebraHomEquiv T n m f := by
  have h : componentsEquiv ((LawvereTheory.ofMonad T).comp f g) =
      componentsEquiv g ≫ (freeAlgebraHomEquiv T n m f).f :=
    congrArg (fun a => componentsEquiv g ≫ a) (freeAlgebraHomEquiv_apply_f T n m f).symm
  change (FreeMonadAlgebra.homEquiv T (Arity k) (T.free.obj (Arity n))).symm
    (componentsEquiv ((LawvereTheory.ofMonad T).comp f g)) = _
  exact (congrArg (FreeMonadAlgebra.homEquiv T (Arity k) (T.free.obj (Arity n))).symm h).trans
    (FreeMonadAlgebra.homEquiv_naturality_right_symm T
      (P := Arity k) (A := T.free.obj (Arity m))
      (componentsEquiv g) (freeAlgebraHomEquiv T n m f))

end FiniteKleisliLawvereTheory
end UniversalAlgebra
