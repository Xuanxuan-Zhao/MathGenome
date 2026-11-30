import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.ListMonad
import Mathlib.Algebra.BigOperators.Group.List.Basic

open CategoryTheory

universe u

namespace UniversalAlgebra.ListMonad

/-- The list monad on the category of types in the chosen universe. -/
abbrev listMonad : CategoryTheory.Monad (Type u) := ListMonadSpec.listMonad

def tupleEquiv (X : Type u) : List X ≃ (Σ n, Fin n → X) :=
  List.equivSigmaTuple

theorem tupleEquiv_natural : ListMonadSpec.tupleNaturality.{u} := by
  intro X Y f s
  exact List.map_ofFn

theorem free_words : ListMonadSpec.freeWords.{u} := by
  refine ⟨fun _ => FreeMonoid.toList_one, @FreeMonoid.toList_mul, @FreeMonoid.toList_of,
    ?_, ?_⟩
  · intros
    rfl
  · intro X M g w
    simp only [MonCat.adj, Adjunction.mkOfHomEquiv_homEquiv]
    exact FreeMonoid.lift_apply g w

@[simp]
theorem map_apply {X Y : Type u} (f : X ⟶ Y) (w : List X) :
    listMonad.map f w = w.map f := rfl

@[simp]
theorem unit_apply {X : Type u} (x : X) : listMonad.η.app X x = [x] := rfl

@[simp]
theorem mul_apply {X : Type u} (L : List (List X)) : listMonad.μ.app X L = L.flatten := by
  change L.flatMap id = L.flatten
  exact List.flatten_eq_flatMap.symm

theorem list_monad_formulas : ListMonadSpec.listMonadFormulas.{u} :=
  ⟨fun f => map_apply (↾f), @unit_apply, @mul_apply⟩

private def wordCoordinates :
    (MonCat.adj.toMonad : Type u ⥤ Type u) ≅ (listMonad : Type u ⥤ Type u) :=
  NatIso.ofComponents (fun X => (FreeMonoid.toList (α := X)).toIso) (by
    intro X Y f
    ext w
    exact FreeMonoid.toList_map f w)

private theorem counit_apply {M : MonCat.{u}} (w : FreeMonoid M) :
    MonCat.adj.counit.app M w = (FreeMonoid.toList w).prod := by
  change FreeMonoid.lift (fun x : M => x) w = _
  simpa using (FreeMonoid.lift_apply (fun x : M => x) w)

/-- The monad isomorphism whose components read free monoid elements as words. -/
def inducedMonadIso : MonCat.adj.toMonad ≅ listMonad.{u} :=
  MonadIso.mk wordCoordinates (by
    intro X
    ext x
    exact FreeMonoid.toList_of x) (by
    intro X
    ext w
    change FreeMonoid.toList (MonCat.adj.counit.app (MonCat.free.obj X) w) =
      listMonad.μ.app X (FreeMonoid.toList (FreeMonoid.map FreeMonoid.toList w))
    have h := congrArg (fun a : FreeMonoid X => FreeMonoid.toList a)
      (counit_apply (M := MonCat.free.obj X) w)
    refine h.trans ((FreeMonoid.toList_prod (FreeMonoid.toList w)).trans ?_)
    exact (mul_apply (FreeMonoid.toList (FreeMonoid.map FreeMonoid.toList w))).symm)

theorem induced_monad : ListMonadSpec.inducedMonad.{u} :=
  ⟨inducedMonadIso, fun _ _ => rfl⟩

theorem empty_words : ListMonadSpec.emptyWords.{u} := by
  intro X _ w
  apply FreeMonoid.toList.injective
  change FreeMonoid.toList w = []
  cases FreeMonoid.toList w with
  | nil => rfl
  | cons x _ => exact isEmptyElim x

private theorem action_singleton (A : listMonad.{u}.Algebra) (x : A.A) : A.a [x] = x := by
  have h := types_congr_hom A.unit x
  change A.a (listMonad.η.app A.A x) = x at h
  exact h

private theorem action_flatten (A : listMonad.{u}.Algebra) (L : List (List A.A)) :
    A.a L.flatten = A.a (L.map A.a) := by
  have h := types_congr_hom A.assoc L
  change A.a (listMonad.μ.app A.A L) = A.a (listMonad.map A.a L) at h
  exact (congrArg (fun w => A.a w) (mul_apply L)).symm.trans h

/-- Recover the monoid structure on the algebra's carrier. -/
@[instance_reducible]
def monoidOfAlgebra (A : listMonad.{u}.Algebra) : Monoid A.A where
  one := A.a []
  mul x y := A.a [x, y]
  one_mul x := by
    have h := action_flatten A [[], [x]]
    change A.a [x] = A.a [A.a [], A.a [x]] at h
    rw [action_singleton] at h
    exact h.symm
  mul_one x := by
    have h := action_flatten A [[x], []]
    change A.a [x] = A.a [A.a [x], A.a []] at h
    rw [action_singleton] at h
    exact h.symm
  mul_assoc x y z := by
    have h₁ := action_flatten A [[x, y], [z]]
    have h₂ := action_flatten A [[x], [y, z]]
    change A.a [x, y, z] = A.a [A.a [x, y], A.a [z]] at h₁
    change A.a [x, y, z] = A.a [A.a [x], A.a [y, z]] at h₂
    rw [action_singleton] at h₁ h₂
    exact h₁.symm.trans h₂

theorem action_eq_prod (A : listMonad.{u}.Algebra) (w : List A.A) :
    letI := monoidOfAlgebra A
    A.a w = w.prod := by
  let m := monoidOfAlgebra A
  change A.a w = w.prod
  induction w with
  | nil => rfl
  | cons x w ih =>
    change A.a (x :: w) = A.a [x, w.prod]
    have h := action_flatten A [[x], w]
    change A.a (x :: (w ++ [])) = A.a [A.a [x], A.a w] at h
    rw [List.append_nil, action_singleton] at h
    exact h.trans (congrArg (fun y => A.a [x, y]) ih)

theorem recover_monoid : ListMonadSpec.recoverMonoid.{u} :=
  fun A => ⟨monoidOfAlgebra A, rfl, fun _ _ => rfl, action_eq_prod A⟩

/-- Evaluating a word by its ordered product defines a list algebra. -/
def algebraOfMonoid (M : MonCat.{u}) : listMonad.{u}.Algebra where
  A := (forget MonCat).obj M
  a := ↾(List.prod : List M → M)
  unit := by
    ext x
    change ([x] : List M).prod = x
    exact List.prod_singleton
  assoc := by
    ext L
    change (listMonad.μ.app (↑M : Type u) (L : List (List M))).prod = (L.map List.prod).prod
    exact (congrArg (fun w : List M => w.prod) (mul_apply L)).trans List.prod_flatten

theorem product_algebra : ListMonadSpec.productAlgebra.{u} :=
  fun M => ⟨algebraOfMonoid M, rfl, HEq.rfl⟩

theorem algebra_morphism : ListMonadSpec.algebraMorphism.{u} := by
  intro A B f
  constructor
  · intro h
    exact ⟨h [], fun x y => h [x, y]⟩
  · rintro ⟨h₁, h₂⟩ w
    let := monoidOfAlgebra A
    let := monoidOfAlgebra B
    let g : A.A →* B.A := ⟨⟨f, h₁⟩, h₂⟩
    rw [action_eq_prod, action_eq_prod]
    exact (w.prod_hom g).symm

private theorem prod_map_hom {M N : MonCat.{u}} (f : M ⟶ N) (w : List M) :
    (w.map (f : M → N)).prod = f w.prod :=
  List.prod_hom w f.hom

/-- The product-evaluation functor acts on maps by their underlying functions. -/
def toListAlgebras : MonCat.{u} ⥤ listMonad.{u}.Algebra where
  obj := algebraOfMonoid
  map {M N} f :=
    { f := (forget MonCat).map f
      h := by
        ext w
        change ((w : List M).map (f : M → N)).prod = f (List.prod (w : List M))
        exact prod_map_hom f w }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A list-algebra morphism preserves the recovered unit and multiplication. -/
def toMonoids : listMonad.{u}.Algebra ⥤ MonCat.{u} where
  obj A := @MonCat.of A.A (monoidOfAlgebra A)
  map {A B} f := by
    have h : ∀ w : List A.A, f.f (A.a w) = B.a (w.map f.f) := by
      intro w
      exact (types_congr_hom f.h w).symm
    obtain ⟨hone, hmul⟩ := (ListMonad.algebra_morphism A B f.f).mp h
    let mA := monoidOfAlgebra A
    let mB := monoidOfAlgebra B
    exact MonCat.ofHom
      { toFun := f.f
        map_one' := hone
        map_mul' := hmul }
  map_id _ := rfl
  map_comp _ _ := rfl

private def monoidRoundTrip (M : MonCat.{u}) :
    M ≅ (toListAlgebras ⋙ toMonoids).obj M := by
  change M ≅ @MonCat.of M (monoidOfAlgebra (algebraOfMonoid M))
  refine @MulEquiv.toMonCatIso M M M.str (monoidOfAlgebra (algebraOfMonoid M)) ?_
  refine @MulEquiv.mk M M M.str.toMulOneClass.toMulOne.toMul
    (monoidOfAlgebra (algebraOfMonoid M)).toMulOneClass.toMulOne.toMul (Equiv.refl M) ?_
  intro x y
  change x * y = ([x, y] : List M).prod
  simp

private def algebraRoundTrip (A : listMonad.{u}.Algebra) :
    (toMonoids ⋙ toListAlgebras).obj A ≅ A := by
  change algebraOfMonoid (@MonCat.of A.A (monoidOfAlgebra A)) ≅ A
  refine CategoryTheory.Monad.Algebra.isoMk (Iso.refl A.A) ?_
  ext w
  change A.a ((w : List A.A).map id) = _
  exact (congrArg (fun v : List A.A => A.a v) (List.map_id (w : List A.A))).trans
    (action_eq_prod A w)

/-- The equivalence between monoids and algebras of the list monad. -/
def equivalence : MonCat.{u} ≌ listMonad.{u}.Algebra where
  functor := toListAlgebras
  inverse := toMonoids
  unitIso := NatIso.ofComponents monoidRoundTrip (fun _ => rfl)
  counitIso := NatIso.ofComponents algebraRoundTrip (fun _ => rfl)
  functor_unitIso_comp _ := rfl

theorem algebra_equivalence : ListMonadSpec.algebraEquivalence.{u} :=
  ⟨equivalence, rfl, rfl, fun _ => HEq.rfl,
    fun A => ⟨monoidOfAlgebra A, rfl, rfl, fun _ _ => rfl⟩⟩

end UniversalAlgebra.ListMonad
