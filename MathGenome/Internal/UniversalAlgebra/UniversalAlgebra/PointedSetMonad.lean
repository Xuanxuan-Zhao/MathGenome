import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PointedSetMonad

/-! The pointed-set monad and its Eilenberg–Moore algebras (F10). -/

namespace UniversalAlgebra.PointedSetMonad

open CategoryTheory

universe u

private abbrev pointedMonad : CategoryTheory.Monad (Type u) :=
  typeToPointedForgetAdjunction.toMonad

variable {X : Type u}

theorem freeCarrier : Specs.UniversalAlgebra.PointedSetMonad.FreeCarrier.{u} := by
  refine ⟨fun X => Equiv.optionEquivSumPUnit X, ?_, ?_, ?_⟩
  · intro X
    rfl
  · intro X x
    rfl
  · intro X Y f z
    change Equiv.optionEquivSumPUnit Y (Option.map f z) =
      Sum.map f id (Equiv.optionEquivSumPUnit X z)
    cases z <;> rfl

theorem freeHomEquiv : Specs.UniversalAlgebra.PointedSetMonad.FreeHomEquiv.{u} := by
  constructor
  · intro X Y g
    rfl
  · intro X Y f
    funext z
    cases z <;> rfl

theorem monadFormulas : Specs.UniversalAlgebra.PointedSetMonad.MonadFormulas.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intros
    rfl
  · intros
    rfl
  · intro X
    funext z
    cases z <;> rfl

theorem optionMonad : Specs.UniversalAlgebra.PointedSetMonad.OptionMonad.{u} := by
  let i : pointedMonad.toFunctor ≅ (ofTypeMonad (Option : Type u → Type u)).toFunctor :=
    NatIso.ofComponents (fun X => Iso.refl (Option X)) (by intros; rfl)
  refine ⟨MonadIso.mk i ?_ ?_, ?_⟩
  · intro X
    rfl
  · intro X
    apply TypeCat.homEquiv.injective
    funext z
    cases z <;> rfl
  · intros
    rfl

private theorem action_some (a : pointedMonad.obj X ⟶ X) (h : pointedMonad.η.app X ≫ a = 𝟙 X)
    (x : X) : a (some x) = x :=
  types_congr_hom h x

theorem algebraAction : Specs.UniversalAlgebra.PointedSetMonad.AlgebraAction.{u} := by
  intro X a
  constructor
  · rintro ⟨hunit, _⟩
    refine ⟨a none, ?_, ?_⟩
    · funext z
      cases z with
      | none => rfl
      | some x => exact action_some a hunit x
    · intro p hp
      exact (congrFun hp none).symm
  · rintro ⟨p, hp, _⟩
    have hsome (x : X) : a (some x) = x := congrFun hp (some x)
    constructor
    · apply TypeCat.homEquiv.injective
      funext x
      exact hsome x
    · apply TypeCat.homEquiv.injective
      funext z
      cases z with
      | none => rfl
      | some z => exact (hsome (a z)).symm

theorem algebraOfPoint : Specs.UniversalAlgebra.PointedSetMonad.AlgebraOfPoint.{u} := by
  intro X p z
  cases z <;> rfl

theorem algebraHom : Specs.UniversalAlgebra.PointedSetMonad.AlgebraHom.{u} := by
  intro A B f
  constructor
  · intro h
    exact (types_congr_hom h none).symm
  · intro hp
    apply TypeCat.homEquiv.injective
    funext z
    cases z with
    | none => exact hp.symm
    | some x =>
      change B.a (some (f x)) = f (A.a (some x))
      rw [action_some B.a B.unit, action_some A.a A.unit]

theorem emptyFreeCarrier : Specs.UniversalAlgebra.PointedSetMonad.EmptyFreeCarrier.{u} := by
  intro X hX z
  change (z : Option X) = none
  cases z with
  | none => rfl
  | some x => exact isEmptyElim x

end UniversalAlgebra.PointedSetMonad
