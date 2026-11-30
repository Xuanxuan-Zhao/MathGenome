import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LawvereTheory

/-! Independent specifications for the set-valued model coordinates of F01. -/

universe u v

open CategoryTheory
open _root_.UniversalAlgebra

namespace Specs.UniversalAlgebra.LawvereModelCoordinates

abbrev Model (L : LawvereTheory.{u}) := (L.modelProperty.{u, v}).FullSubcategory

abbrev Carrier {L : LawvereTheory.{u}} (M : Model.{u, v} L) :=
  M.obj.obj (L.obj 1)

abbrev Operations {L : LawvereTheory.{u}} (M : Model.{u, v} L) :=
  ∀ n, L.Hom n 1 → (Fin n → Carrier M) → Carrier M

set_option linter.checkUnivs false in
/-- The comparison with the ordinary tuple power uses the specified projections. -/
def CoordinatesType :=
  ∀ {L : LawvereTheory.{u}} (M : Model.{u, v} L) (n : Nat),
    M.obj.obj (L.obj n) → (Fin n → Carrier M)

def coordinates : CoordinatesType.{u, v} :=
  fun {L} M _ x i => (M.obj.map (show _ ⟶ L.obj 1 from L.π i)) x

/-- The chosen first power is the carrier itself. -/
def ChosenPowerType := Type v → Nat → Type v

def chosenPower : ChosenPowerType.{v}
  | A, 0 => Fin 0 → A
  | A, 1 => A
  | A, n + 2 => Fin (n + 2) → A

def ChosenPowerEquivType :=
  ∀ (A : Type v) (n : Nat), (Fin n → A) ≃ chosenPower A n

def chosenPowerEquiv : ChosenPowerEquivType.{v}
  | A, 0 => Equiv.refl (Fin 0 → A)
  | A, 1 => Equiv.funUnique (Fin 1) A
  | A, n + 2 => Equiv.refl (Fin (n + 2) → A)

def CoordinatesBijective : Prop :=
  ∀ {L : LawvereTheory.{u}} (M : Model.{u, v} L) (n : Nat),
    Function.Bijective (coordinates M n)

def FirstAndZerothCoordinates : Prop :=
  ∀ {L : LawvereTheory.{u}} (M : Model.{u, v} L),
    (∀ x : Carrier M, chosenPowerEquiv (Carrier M) 1 (coordinates M 1 x) = x) ∧
    (∀ x : M.obj.obj (L.obj 0), coordinates M 0 x = Fin.elim0) ∧
    (∃! _x : M.obj.obj (L.obj 0), True)

/-- Normalize each model to the chosen powers, naturally in the model.
The component at each arity is the canonical comparison with that power. -/
def PowerModelNormalization : Prop :=
  ∀ L : LawvereTheory.{u},
    ∃ (P : Model.{u, v} L ⥤ Model.{u, v} L) (e : 𝟭 _ ≅ P)
      (h : ∀ (M : Model.{u, v} L) (X : L.Obj),
        (P.obj M).obj.obj X = chosenPower (Carrier M) X.arity),
      ∀ (M : Model.{u, v} L) (X : L.Obj) (x : M.obj.obj X),
        ((e.hom.app M).hom.app X) x =
          (eqToHom (h M X).symm)
            (chosenPowerEquiv (Carrier M) X.arity (coordinates M X.arity x))

/-- The interpretation of an operation agrees with the model's action on the arrow. -/
def Interprets {L : LawvereTheory.{u}} (M : Model.{u, v} L) (op : Operations M) : Prop :=
  ∀ n (s : L.Hom n 1) (x : M.obj.obj (L.obj n)),
    op n s (coordinates M n x) = (M.obj.map (show L.obj n ⟶ L.obj 1 from s)) x

/-- Arrows act coordinatewise, and composition with an operation substitutes that tuple. -/
def OperationLaws : Prop :=
  ∀ {L : LawvereTheory.{u}} (M : Model.{u, v} L),
    ∃ op : Operations M, Interprets M op ∧
      (∀ n (i : Fin n) (a : Fin n → Carrier M), op n (L.π i) a = a i) ∧
      (∀ n m (f : L.Hom n m) (x : M.obj.obj (L.obj n)) (i : Fin m),
        coordinates M m ((M.obj.map (show L.obj n ⟶ L.obj m from f)) x) i =
          op n (L.comp f (L.π i)) (coordinates M n x)) ∧
      (∀ n m (f : L.Hom n m) (s : L.Hom m 1) (a : Fin n → Carrier M),
        op n (L.comp f s) a = op m s (fun i => op n (L.comp f (L.π i)) a)) ∧
      (∀ n m (r : Fin m → L.Hom n 1) (s : L.Hom m 1) (a : Fin n → Carrier M),
        op n (L.comp ((LawvereTheory.tupleEquiv L n m).symm r) s) a =
          op m s (fun i => op n (r i) a))

/-- The components of a natural transformation apply the carrier map at every coordinate. -/
def MorphismCoordinates : Prop :=
  ∀ {L : LawvereTheory.{u}} {M N : Model.{u, v} L} (f : M ⟶ N) (n : Nat)
    (x : M.obj.obj (L.obj n)) (i : Fin n),
    coordinates N n ((f.hom.app (L.obj n)) x) i =
      (f.hom.app (L.obj 1)) (coordinates M n x i)

/-- A carrier map extends uniquely exactly when it preserves all operations at all tuples. -/
def ModelMorphismCriterion : Prop :=
  ∀ {L : LawvereTheory.{u}} {M N : Model.{u, v} L}
    (opM : Operations M) (opN : Operations N),
    Interprets M opM → Interprets N opN →
    ∀ h : Carrier M → Carrier N,
      (∃! f : M ⟶ N, (f.hom.app (L.obj 1)).hom = h) ↔
        ∀ n (s : L.Hom n 1) (a : Fin n → Carrier M),
          h (opM n s a) = opN n s (fun i => h (a i))

end Specs.UniversalAlgebra.LawvereModelCoordinates
