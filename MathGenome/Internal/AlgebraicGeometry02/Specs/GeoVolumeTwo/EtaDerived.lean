import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open DerivedCategory.Plus
universe u v w
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.Etale.Derived
open Pretriangulated

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]

abbrev derive (F : C ⥤ D) [F.Additive] := F.rightDerivedFunctorPlus
abbrev higher (F : C ⥤ D) [F.Additive] (n : ℕ) :=
  singleFunctor C 0 ⋙ derive F ⋙ homologyFunctor D n

def comparison {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    [F.Additive] [G.Additive] [H.Additive] (e : F ⋙ G ≅ H) :
    derive H ⟶ derive F ⋙ derive G :=
  Functor.natTransOfIsRightDerivedFunctorComp
    (show F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ H.mapCochainComplexPlus from
      ⟨e.hom.mapCochainComplexPlus, e.inv.mapCochainComplexPlus,
        by rw [← NatTrans.mapCochainComplexPlus_comp, e.hom_inv_id,
          NatTrans.mapCochainComplexPlus_id]; rfl,
        by rw [← NatTrans.mapCochainComplexPlus_comp, e.inv_hom_id,
          NatTrans.mapCochainComplexPlus_id]⟩)
    Q Q Q (CochainComplex.Plus.quasiIso C)
    F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit H.rightDerivedFunctorPlusUnit

def compatible {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
    (a : L ⊣ R) (b : derive L ⊣ derive R) : Prop :=
  IsIso L.rightDerivedFunctorPlusUnit ∧
  NatTrans.CommShift b.unit ℤ ∧ NatTrans.CommShift b.counit ℤ ∧
  ∀ K : CochainComplex.Plus D,
    L.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj K) ≫
    (derive L).map (R.rightDerivedFunctorPlusUnit.app K) ≫ b.counit.app (Q.obj K) =
      Q.map (a.counit.mapCochainComplexPlus.app K)

def triangle {S : ShortComplex C} (s : S.ShortExact) : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk ((singleFunctor C 0).map S.f) ((singleFunctor C 0).map S.g)
    (ι.preimage (s.singleδ ≫ (ι.commShiftIso (1 : ℤ)).inv.app ((singleFunctor C 0).obj S.X₁)))

def sequence (T : Triangle (DerivedCategory.Plus C)) (n : ℤ) : Prop :=
  let H := homologyFunctor C 0
  let f := (H.shift n).map T.mor₁
  let g := (H.shift n).map T.mor₂
  let d := H.homologySequenceδ T n (n+1) rfl
  let f' := (H.shift (n+1)).map T.mor₁
  (∃ h, (ShortComplex.mk f g h).Exact) ∧ (∃ h, (ShortComplex.mk g d h).Exact) ∧
    (∃ h, (ShortComplex.mk d f' h).Exact)
end

variable (A : Type (u+1)) [Category.{u} A] [Abelian A]
  [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]

abbrev sections (X : Scheme.{u}) : Sh X A ⥤ A :=
  sheafToPresheaf X.smallEtaleTopology A ⋙
    (evaluation _ A).obj (Opposite.op (show X.Etale from
      MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)))

instance sectionsAdditive (X : Scheme.{u}) : (sections A X).Additive where
  map_add := by intros; rfl

variable [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)]
abbrev RGamma (X : Scheme.{u}) := derive (sections A X)
abbrev H (X : Scheme.{u}) := higher (sections A X)

variable {A} {X Y Z : Scheme.{u}} {c : continuousChange.{u}}
instance directAdditive (c : continuousChange.{u}) (f : X ⟶ Y) :
    (direct A c f).Additive where
  map_add := by intros; rfl

abbrev push (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    (c : continuousChange.{u}) (f : X ⟶ Y) := derive (direct A c f)

abbrev Rq (c : continuousChange.{u}) (f : X ⟶ Y) := higher (direct A c f)


structure System (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)] (c : continuousChange.{u}) where
  adj : Adjoints A c
  exactLeft : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), PreservesFiniteLimits (inverseImage A f)
  inj : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), (direct A c f).PreservesInjectiveObjects
  add : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), (inverseImage A f).Additive
  derivedAdj : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    letI := add f
    derive (inverseImage A f) ⊣ push A c f
  law : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    letI := add f
    compatible (adj f) (derivedAdj f)
  compIso : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (w : k = f ≫ g), IsIso (comparison (directComp A c f g k w))
  global : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    Nonempty (direct A c f ⋙ sections A Y ≅ sections A X)

namespace System
variable (s : System A c)
abbrev pull (f : X ⟶ Y) := letI := s.add f; derive (inverseImage A f)
include s in
def comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (w : k = f ≫ g) :
    push A c f ⋙ push A c g ≅ push A c k :=
  letI := s.compIso f g k w
  (asIso (comparison (directComp A c f g k w))).symm

def pullComp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (w : k = f ≫ g) :
    s.pull k ≅ s.pull g ⋙ s.pull f :=
  (conjugateIsoEquiv ((s.derivedAdj g).comp (s.derivedAdj f)) (s.derivedAdj k)).symm
    (s.comp f g k w)

def bc {W : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) :
    push A c f ⋙ s.pull g ⟶ s.pull p ⋙ push A c q :=
  (mateEquiv (s.derivedAdj p) (s.derivedAdj g)).symm
    ((s.comp p f _ rfl).hom ≫ (s.comp q g _ w).inv)

open TwoSquare
def rectangles : Prop := ∀
    {U V W X Y Z : Scheme.{u}}
    {p : U ⟶ V} {f : V ⟶ X} {q : U ⟶ W} {g : W ⟶ X}
    {h : X ⟶ Z} {k : W ⟶ Y} {m : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) (v : g ≫ h = k ≫ m)
    (r : p ≫ f ≫ h = (q ≫ k) ≫ m),
    (s.bc w ≫ₕ s.bc v) =
    TwoSquare.whiskerTop (TwoSquare.whiskerBottom (s.bc r)
      (s.comp q k _ rfl).inv) (s.comp f h _ rfl).hom ∧
    (s.bc v.symm ≫ᵥ s.bc w.symm) =
    TwoSquare.whiskerLeft (TwoSquare.whiskerRight (s.bc r.symm)
      (s.pullComp f h _ rfl).inv) (s.pullComp q k _ rfl).hom
end System
end GeoVolumeTwo.Etale.Derived

namespace Specs.GeoVolumeTwo.EtaDerived
open _root_.GeoVolumeTwo.Etale.Derived Pretriangulated
def systems : Prop := continuousChange.{u} ∧
  (∀ X : Scheme.{u}, EnoughInjectives (AbSheaf X)) ∧
  (∀ (R : Type u) [CommRing R] (X : Scheme.{u}), EnoughInjectives (ModSheaf X R)) ∧
  ∀ c : continuousChange.{u}, Nonempty (System AddCommGrpCat.{u} c) ∧
    ∀ (R : Type u) [CommRing R], Nonempty (System (ModuleCat.{u} R) c)

section
variable (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
def squares : Prop := ∀ (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)] (c : continuousChange.{u}) (s : System A c),
  s.rectangles ∧ ∀ {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : p ≫ f = q ≫ g), NatTrans.CommShift (s.bc w) ℤ
end

def composite : Prop := ∀ {C D E : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
    [Category.{v} E] [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
    {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]
    [F.PreservesInjectiveObjects] (e : F ⋙ G ≅ J),
    IsIso (comparison e) ∧ NatTrans.CommShift (comparison e) ℤ

def exactness : Prop := ∀ (C : Type (u+1)) [Category.{u+1} C] [Abelian C],
  (∀ {S : ShortComplex C} (s : S.ShortExact), triangle s ∈ distTriang _) ∧
  (∀ {S T : ShortComplex C} (s : S.ShortExact) (t : T.ShortExact) (f : S ⟶ T),
    ∃ φ : triangle s ⟶ triangle t, φ.hom₁ = (singleFunctor C 0).map f.τ₁ ∧
      φ.hom₂ = (singleFunctor C 0).map f.τ₂ ∧ φ.hom₃ = (singleFunctor C 0).map f.τ₃) ∧
  ∀ (D : Type (u+1)) [Category.{v} D] [Abelian D]
    (F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D) [F.CommShift ℤ] [F.IsTriangulated]
    (T : Triangle (DerivedCategory.Plus C)), T ∈ distTriang _ →
      ∀ n : ℤ, sequence (F.mapTriangle.obj T) n

def boundaries : Prop := ∀ (C D : Type (u+1)) [Category.{u+1} C] [Category.{v} D]
    [Abelian C] [Abelian D]
    {F G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D} [F.CommShift ℤ] [G.CommShift ℤ]
    (a : F ⟶ G) [NatTrans.CommShift a ℤ] {T T' : Triangle (DerivedCategory.Plus C)}
    (φ : T ⟶ T') (n : ℤ),
    let H := homologyFunctor D 0
    (H.shift n).map (F.map φ.hom₃ ≫ a.app T'.obj₃) ≫
      H.homologySequenceδ (G.mapTriangle.obj T') n (n+1) rfl =
    H.homologySequenceδ (F.mapTriangle.obj T) n (n+1) rfl ≫
      (H.shift (n+1)).map (F.map φ.hom₁ ≫ a.app T'.obj₁)

def detection : Prop := ∀ (C : Type (u+1)) [Category.{v} C] [Abelian C]
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y),
    IsIso f ↔ ∀ n : ℤ, IsIso ((homologyFunctor C n).map f)

def declarationType {T : Sort*} (_ : T) := T
def sectionsType := declarationType (@_root_.GeoVolumeTwo.Etale.Derived.sections.{u})
def RGammaType := declarationType (@_root_.GeoVolumeTwo.Etale.Derived.RGamma.{u})
def HType := declarationType (@_root_.GeoVolumeTwo.Etale.Derived.H.{u})
def pushType := declarationType (@_root_.GeoVolumeTwo.Etale.Derived.push.{u})
def RqType := declarationType (@_root_.GeoVolumeTwo.Etale.Derived.Rq.{u})
def bcType := declarationType (@_root_.GeoVolumeTwo.Etale.Derived.System.bc.{u})
end Specs.GeoVolumeTwo.EtaDerived
