import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
universe u

namespace IndexGeometry.TOP05.Cohomology

/-- Membership is a proposition so the functor does not depend on a choice of cells. -/
def IsObject (X : BasedSpace.{u}) : Prop :=
  IsCGWH X ∧ Nonempty (Spaces.basedCells X)

abbrev CW := {X : BasedSpace.{u} // IsObject X}

abbrev Susp (X : CW) (s : IsObject (suspension X.val)) : CW :=
  ⟨suspension X.val, s⟩

/-- Collapse the target of f and keep the increasing cone coordinate. -/
def collapse {A X : BasedSpace.{u}} (f : BasedMap A X) :
    BasedMap (mappingCone f) (suspension A) :=
  let p : X ⊕ (I × A) → suspension A :=
    Sum.elim (fun _ => (suspension A).point) (fun tx => suspMk A tx.1 tx.2)
  let hp : ∀ a b, coneRel f a b → p a = p b := by
    intro a b h
    cases h with
    | bottom x => exact suspMk_eq_point (Or.inl rfl)
    | top x => exact suspMk_eq_point (Or.inr (Or.inl rfl))
    | base t => exact suspMk_eq_point (Or.inr (Or.inr rfl))
  ⟨⟨Quot.lift p hp, continuous_quot_lift hp
    (continuous_const.sumElim (continuous_suspMk A))⟩, rfl⟩

/-- A CW model of the reduced cone, including the cone itself when CW.
This allows the maps of the theory to stay on CW objects throughout. -/
structure ConeModel {A X : CW} (f : BasedMap A.val X.val) (C : CW) where
  toCone : BasedMap C.val (mappingCone f)
  fromCone : BasedMap (mappingCone f) C.val
  left : (fromCone.comp toCone).hom.HomotopicRel (BasedMap.id C.val).hom {C.val.point}
  right : (toCone.comp fromCone).hom.HomotopicRel (BasedMap.id (mappingCone f)).hom
    {(mappingCone f).point}

structure GradedFunctor where
  H : ℤ → CW.{u} → AddCommGrpCat.{u}
  pull : ∀ (j : ℤ) {X Y : CW.{u}}, BasedMap X.val Y.val → (H j Y →+ H j X)
  identity : ∀ j X, pull j (BasedMap.id X.val) = AddMonoidHom.id (H j X)
  composition : ∀ j {X Y Z : CW.{u}} (f : BasedMap X.val Y.val) (g : BasedMap Y.val Z.val),
    pull j (g.comp f) = (pull j f).comp (pull j g)
  homotopy : ∀ j {X Y : CW.{u}} (f g : BasedMap X.val Y.val),
    f.hom.HomotopicRel g.hom {X.val.point} → pull j f = pull j g
  reduced : ∀ j (X : CW.{u}), Subsingleton X.val → Subsingleton (H j X)
  shift : ∀ j X s, H j X ≃+ H (j+1) (Susp X s)
  natural : ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) s t (a : H j Y),
    shift j X s (pull j f a) =
      pull (j+1) (X := Susp X s) (Y := Susp Y t) (suspMap f) (shift j Y t a)

variable (T : GradedFunctor.{u})

def boundary (j : ℤ) {A X C : CW.{u}} {f : BasedMap A.val X.val}
    (D : ConeModel f C) (s : IsObject (suspension A.val)) :
    T.H j A →+ T.H (j+1) C :=
  (T.pull (j+1) (X := C) (Y := Susp A s) ((collapse f).comp D.toCone)).comp
    (T.shift j A s).toAddMonoidHom

def restrictions (j : ℤ) {J : Type u} (X : J → CW.{u})
    (w : IsObject (Spaces.bouquet (fun i => (X i).val))) :
    T.H j ⟨_, w⟩ →+ ∀ i, T.H j (X i) :=
  AddMonoidHom.pi fun i => T.pull j (X := X i) (Y := ⟨_, w⟩)
    (wedgeInclusion (fun k => (X k).val) i)

def ExactAt {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (a : U →+ V) (b : V →+ W) : Prop :=
  ∀ v, b v = 0 ↔ ∃ x, a x = v

structure Theory extends GradedFunctor.{u} where
  cofiber : ∀ (j : ℤ) {A X C : CW.{u}} (f : BasedMap A.val X.val)
      (D : ConeModel f C) (s : IsObject (suspension A.val)),
    let i := D.fromCone.comp (coneInclusion f)
    ExactAt (pull j (X := X) (Y := C) i) (pull j f) ∧
    ExactAt (pull j f) (boundary toGradedFunctor j D s) ∧
    ExactAt (boundary toGradedFunctor j D s) (pull (j+1) (X := X) (Y := C) i)
  wedge : ∀ j {J : Type u} (X : J → CW.{u}) w,
    Function.Bijective (restrictions toGradedFunctor j X w)

structure Comparison (E F : Theory.{u}) where
  app : ∀ j X, E.H j X →+ F.H j X
  natural : ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) (a : E.H j Y),
    app j X (E.pull j f a) = F.pull j f (app j Y a)
  suspension_comm : ∀ j X s (a : E.H j X),
    app (j+1) (Susp X s) (E.shift j X s a) = F.shift j X s (app j X a)

abbrev TheoryType := Type (u+1)
abbrev ComparisonType := Theory.{u} → Theory.{u} → Type (u+1)
abbrev TheoryValue : TheoryType := Theory
abbrev ComparisonValue : ComparisonType := Comparison
abbrev boundaryType := ∀ (T : GradedFunctor.{u}) (j : ℤ) {A X C : CW.{u}}
  {f : BasedMap A.val X.val}, ConeModel f C → IsObject (suspension A.val) →
    (T.H j A →+ T.H (j+1) C)

end IndexGeometry.TOP05.Cohomology
