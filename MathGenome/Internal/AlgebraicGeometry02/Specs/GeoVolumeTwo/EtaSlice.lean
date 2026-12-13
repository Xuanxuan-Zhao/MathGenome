import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLowEdge
import Mathlib.CategoryTheory.Sites.LocallyBijective

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus Opposite
universe u
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.Etale.Slice
variable (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    {X Y : Scheme.{u}}

abbrev inclusion (X : Scheme.{u}) := sheafToPresheaf X.smallEtaleTopology A
abbrev classes (X : Scheme.{u}) (n : ℕ) := higher (inclusion A X) n
abbrev relative (f : X ⟶ Y) (n : ℕ) :=
  classes A X n ⋙ (Functor.whiskeringLeft _ _ A).obj (change f).op
abbrev atObject (U : X.Etale) := (evaluation _ A).obj (op U)

variable [HasColimitsOfSize.{u,u} A]

section
variable {A} {W Z : Scheme.{u}} {c : continuousChange.{u}} (s : Derived.System A c)

abbrev identityObject (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

def overIdentity (f : X ⟶ Y) : (change f).obj (identityObject Y) ≅ identityObject X :=
  MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 Y) f)) (by simp [change, identityObject])

/-- Global sections of the direct image, using the projection from the pullback of the
identity. This fixes the map used in derived composition. -/
def sectionsIso (A : Type (u+1)) [Category.{u} A] (c : continuousChange.{u}) (f : X ⟶ Y) :
    direct A c f ⋙ sections A Y ≅ sections A X :=
  NatIso.ofComponents (fun F => F.obj.mapIso (overIdentity f).symm.op)
    (fun {_ _} t => (t.hom.naturality (overIdentity f).symm.op.hom).symm)

/-- Pullback on cohomology along f with a map of coefficients, via derived adjunction. -/
def pullCohomology (f : X ⟶ Y) (hf : IsIso (comparison (sectionsIso A c f)))
    {M : Sh Y A} {N : Sh X A} (a : (inverseImage A f).obj M ⟶ N) (n : ℕ) :
    (H A Y n).obj M ⟶ (H A X n).obj N :=
  (homologyFunctor A n).map ((RGamma A Y).map ((s.derivedAdj f).homEquiv _ _
    ((Low.pullOne s f M).hom ≫ (singleFunctor _ 0).map a)) ≫
    inv ((comparison (sectionsIso A c f)).app (Low.one N)))

/-- For an étale object V over Z, the map (V ×_Z Y) ×_Y W ⟶ V ×_Z X induced by p. -/
def mapOverObject {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) (V : Z.Etale) :
    ((change q).obj ((change g).obj V)).left ⟶ ((change f).obj V).left :=
  pullback.lift (pullback.fst ((change g).obj V).hom q ≫ pullback.fst V.hom g)
    (pullback.snd ((change g).obj V).hom q ≫ p)
    (by simp only [Category.assoc, w, pullback.condition]
        exact pullback.condition_assoc _)

lemma mapOverObject_w {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) (V : Z.Etale) :
    mapOverObject w V ≫ ((change f).obj V).hom = ((change q).obj ((change g).obj V)).hom ≫ p :=
  pullback.lift_snd _ _ _

/-- The map from classes to sections of the higher direct image. -/
def toHigher (f : X ⟶ Z) (n : ℕ)
    (e : relative A f n ⋙ presheafToSheaf Z.smallEtaleTopology A ≅ Rq (A := A) c f n)
    (F : Sh X A) (V : Z.Etale) :
    ((relative A f n).obj F).obj (op V) ⟶ ((Rq (A := A) c f n).obj F).obj.obj (op V) :=
  (toSheafify Z.smallEtaleTopology ((relative A f n).obj F)).app (op V) ≫
    (e.hom.app F).hom.app (op V)

/-- Transpose of the degree n map of the derived base-change mate. The isomorphism
χ moves the exact inverse image through cohomology. -/
def adjointBaseChange {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) (n : ℕ)
    (χ : s.pull g ⋙ homologyFunctor (Sh Y A) n ≅ homologyFunctor (Sh Z A) n ⋙ inverseImage A g)
    (F : Sh X A) :
    (Rq (A := A) c f n).obj F ⟶
      (direct A c g).obj ((Rq (A := A) c q n).obj ((inverseImage A p).obj F)) :=
  (s.adj g).homEquiv _ _ (χ.inv.app ((push A c f).obj (Low.one F)) ≫
    (homologyFunctor (Sh Y A) n).map ((s.bc w).app (Low.one F) ≫
      (push A c q).map (Low.pullOne s p F).hom))

/-- Simultaneous identifications in degree n. The first equation normalizes pullIso on
complexes. Applying the restriction square to (change f).map t gives the restriction
square for relative along t. The last equation compares the two maps into the direct
image along g after precomposition with the sheafification unit, on every V. -/
def comparisons (s : Derived.System A c) (n : ℕ) : Prop :=
  ∃ (globalComp : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso (comparison (sectionsIso A c f)))
    (evalIso : ∀ {X : Scheme.{u}} (U : X.Etale),
      classes A X n ⋙ atObject A U ≅ inverseImage A U.hom ⋙ H A U.left n)
    (sheafIso : ∀ {X Z : Scheme.{u}} (f : X ⟶ Z),
      relative A f n ⋙ presheafToSheaf Z.smallEtaleTopology A ≅ Rq (A := A) c f n)
    (pullIso : ∀ {Y Z : Scheme.{u}} (g : Y ⟶ Z),
      s.pull g ⋙ homologyFunctor (Sh Y A) n ≅ homologyFunctor (Sh Z A) n ⋙ inverseImage A g),
  (∀ {Y Z : Scheme.{u}} (g : Y ⟶ Z) (K : CochainComplex.Plus (Sh Z A)),
    letI := s.add g
    letI := s.exactLeft g
    letI := (s.adj g).isLeftAdjoint
    (homologyFunctor (Sh Y A) n).map ((inverseImage A g).rightDerivedFunctorPlusUnit.app K) ≫
      (pullIso g).hom.app (Q.obj K) =
      (DerivedCategory.homologyFunctorFactors (Sh Y A) n).hom.app
        ((inverseImage A g).mapCochainComplexPlus.obj K).obj ≫
      ((K.obj.sc n).mapHomologyIso (inverseImage A g)).hom ≫
      (inverseImage A g).map ((DerivedCategory.homologyFunctorFactors (Sh Z A) n).inv.app K.obj)) ∧
  (∀ {X : Scheme.{u}} {U' U : X.Etale} (t : U' ⟶ U) (F : Sh X A),
    ((classes A X n).obj F).map t.op ≫ (evalIso U').hom.app F =
      (evalIso U).hom.app F ≫ pullCohomology s t.left (globalComp t.left)
        ((inverseComp (c := c) s.adj t.left U.hom U'.hom t.w.symm).inv.app F) n) ∧
  ∀ {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
      (h : IsPullback p q f g) (F : Sh X A) (V : Z.Etale),
    let U := (change f).obj V
    let V' := (change g).obj V
    let U' := (change q).obj V'
    let F' := (inverseImage A p).obj F
    let r := mapOverObject h.w V
    let a := (inverseComp (c := c) s.adj r U.hom _ rfl).inv.app F ≫
      (inverseComp (c := c) s.adj U'.hom p _ (mapOverObject_w h.w V)).hom.app F
    toHigher (c := c) f n (sheafIso f) F V ≫
        (adjointBaseChange s h.w n (pullIso g) F).hom.app (op V) =
      (evalIso U).hom.app F ≫ pullCohomology s r (globalComp r) a n ≫
        (evalIso U').inv.app F' ≫ toHigher (c := c) q n (sheafIso q) F' V'
end

def laws (c : continuousChange.{u}) (s : Derived.System A c) : Prop :=
  (∀ {X Y : Scheme.{u}} (g : X ⟶ Y) [Etale g],
    Nonempty (shriek A g ⊣ inverseImage A g) ∧ PreservesFiniteLimits (shriek A g) ∧
    PreservesFiniteColimits (shriek A g) ∧ (inverseImage A g).PreservesInjectiveObjects) ∧
  (∀ n : ℕ, comparisons s n) ∧
  (∀ {X : Scheme.{u}} (n : ℕ), 0 < n → ∀ F : Sh X A,
    IsZero ((presheafToSheaf X.smallEtaleTopology A).obj ((classes A X n).obj F))) ∧
  ∀ {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [Etale g] (h : IsPullback p q f g), IsIso (s.bc h.w)

end GeoVolumeTwo.Etale.Slice

namespace Specs.GeoVolumeTwo.EtaSlice
open _root_.GeoVolumeTwo.Etale.Slice
def groups : Prop := ∀ (c : continuousChange.{u}) (s : Derived.System AddCommGrpCat.{u} c),
  laws AddCommGrpCat.{u} c s

def modules : Prop := ∀ (R : Type u) [CommRing R] (c : continuousChange.{u})
    (s : Derived.System (ModuleCat.{u} R) c), laws (ModuleCat.{u} R) c s

def vanishing : Prop := ∀ (X : Scheme.{u}) (n : ℕ), 0 < n → ∀ (F : AbSheaf X)
    (U : X.Etale) (x : ((classes AddCommGrpCat.{u} X n).obj F).obj (op U)),
    Presheaf.equalizerSieve x 0 ∈ X.smallEtaleTopology U

def vanishingMod : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u}) (n : ℕ), 0 < n →
    ∀ (F : ModSheaf X R) (U : X.Etale)
    (x : ((classes (ModuleCat.{u} R) X n).obj F).obj (op U)),
    Presheaf.equalizerSieve x 0 ∈ X.smallEtaleTopology U
end Specs.GeoVolumeTwo.EtaSlice

namespace Specs.GeoVolumeTwo.EtaSlice
universe v w
/-- Normalization for the exact postcomposition isomorphisms used for evaluation,
precomposition on presheaves, and sheafification. -/
def exactPost : Prop := ∀ {C D E : Type (u+1)} [Category.{u+1} C] [Category.{v} D]
    [Category.{w} E] [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (i : ℤ),
    ∃ e : derive (F ⋙ G) ⋙ homologyFunctor E i ≅ derive F ⋙ homologyFunctor D i ⋙ G,
      ∀ K : CochainComplex.Plus C,
        let L := (F.mapCochainComplexPlus.obj K).obj
        (homologyFunctor E i).map ((F ⋙ G).rightDerivedFunctorPlusUnit.app K) ≫
          e.hom.app (Q.obj K) =
        (DerivedCategory.homologyFunctorFactors E i).hom.app
          ((G.mapHomologicalComplex _).obj L) ≫
          ((L.sc i).mapHomologyIso G).hom ≫
          G.map ((DerivedCategory.homologyFunctorFactors D i).inv.app L) ≫
          G.map ((homologyFunctor D i).map (F.rightDerivedFunctorPlusUnit.app K))
end Specs.GeoVolumeTwo.EtaSlice
