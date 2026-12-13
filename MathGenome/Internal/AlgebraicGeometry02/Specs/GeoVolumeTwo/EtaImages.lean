import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaStalk
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
namespace GeoVolumeTwo.Etale
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y Z : Scheme.{u}}

abbrev change (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale.{u}) ⊤ f

abbrev post (f : X ⟶ Y) [h : Etale f] : X.Etale ⥤ Y.Etale :=
  MorphismProperty.Over.map (P := @AlgebraicGeometry.Etale.{u}) ⊤ h

abbrev Sh (X : Scheme.{u}) (A : Type (u+1)) [Category.{u} A] :=
  Sheaf X.smallEtaleTopology A

variable (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
variable [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]

local instance lanExists (G : X.AffineEtaleᵒᵖ ⥤ Y.Etaleᵒᵖ) (F : X.AffineEtaleᵒᵖ ⥤ A) : G.HasLeftKanExtension F := by
  have : G.HasPointwiseLeftKanExtension F := fun T => by
    have := hasColimitsOfShape_of_essentiallySmall.{u} (CostructuredArrow G T) A
    unfold Functor.HasPointwiseLeftKanExtensionAt
    infer_instance
  infer_instance

def extend (G : X.Etale ⥤ Y.Etale) : Sh X A ⥤ Sh Y A :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ A).obj (Scheme.AffineEtale.Spec X).op ⋙
    (Scheme.AffineEtale.Spec X ⋙ G).op.lan ⋙ presheafToSheaf _ _

abbrev inverseImage (f : X ⟶ Y) := extend A (change f)
abbrev shriek (f : X ⟶ Y) [Etale f] := extend A (post f)

def continuousChange : Prop := ∀ {S T : Scheme.{u}} (f : S ⟶ T),
  (change f).IsContinuous T.smallEtaleTopology S.smallEtaleTopology

def continuousPost : Prop := ∀ {S T : Scheme.{u}} (f : S ⟶ T) [Etale f],
  (post f).IsContinuous S.smallEtaleTopology T.smallEtaleTopology

abbrev direct (c : continuousChange.{u}) (f : X ⟶ Y) : Sh X A ⥤ Sh Y A :=
  letI := c f
  (change f).sheafPushforwardContinuous A _ _

abbrev restrict (c : continuousPost.{u}) (f : X ⟶ Y) [Etale f] : Sh Y A ⥤ Sh X A :=
  letI := c f
  (post f).sheafPushforwardContinuous A _ _

def directComp (c : continuousChange.{u}) (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : X ⟶ Z) (w : k = f ≫ g) :
    direct A c f ⋙ direct A c g ≅ direct A c k := by
  letI := c f
  letI := c g
  letI := c k
  exact Functor.sheafPushforwardContinuousComp'
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g k w).symm A _ _ _

def Adjoints (c : continuousChange.{u}) :=
  ∀ {S T : Scheme.{u}} (f : S ⟶ T), inverseImage A f ⊣ direct A c f

variable {A}
def inverseComp {c : continuousChange.{u}} (a : Adjoints A c) (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : X ⟶ Z) (w : k = f ≫ g) :
    inverseImage A k ≅ inverseImage A g ⋙ inverseImage A f :=
  (conjugateIsoEquiv ((a g).comp (a f)) (a k)).symm (directComp A c f g k w)

def baseChange {c : continuousChange.{u}} (a : Adjoints A c) {W : Scheme.{u}}
    {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (w : p ≫ f = q ≫ g) :
    direct A c f ⋙ inverseImage A g ⟶ inverseImage A p ⋙ direct A c q :=
  (mateEquiv (a p) (a g)).symm
    ((directComp A c p f _ rfl).hom ≫ (directComp A c q g _ w).inv)

def constructible
    (P : ∀ T : Scheme.{u}, Sh T A → Prop) (F : Sh X A) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (i : ∀ j, T j ⟶ X),
    (∀ j, IsImmersion (i j)) ∧ Pairwise (fun j k => Disjoint (Set.range (i j)) (Set.range (i k))) ∧
    (⋃ j, Set.range (i j)) = Set.univ ∧ ∀ j, P _ ((inverseImage A (i j)).obj F)

abbrev constructibleSet (F : SetSheaf X) := constructible (fun _ => finiteLocallyConstantSet) F
abbrev constructibleAb (F : AbSheaf X) := constructible (fun _ => finiteLocallyConstantAb) F
abbrev constructibleMod {R : Type u} [CommRing R] (F : ModSheaf X R) :=
  constructible (fun _ => finiteLocallyConstantMod) F

abbrev Lifts (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point Y Ω) :=
  {t : Point X Ω // t ≫ f = s}

variable (A)
def imageLaws : Prop :=
  (∀ c : continuousChange.{u}, Nonempty (Adjoints A c)) ∧
  (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), PreservesFiniteLimits (inverseImage A f) ∧
    PreservesFiniteColimits (inverseImage A f) ∧
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
      Nonempty (inverseImage A f ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
        (Scheme.pointSmallEtale (s ≫ f)).sheafFiber)) ∧
  (∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f], (∀ c : continuousPost.{u},
      Nonempty (inverseImage A f ≅ restrict A c f)) ∧
    Nonempty (shriek A f ⊣ inverseImage A f) ∧
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point Y Ω),
      Nonempty (shriek A f ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
        ∐ fun t : Lifts f s => ((Scheme.pointSmallEtale t.val).sheafFiber : Sh X A ⥤ A)))

def exactShriek : Prop := ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f],
  PreservesFiniteLimits (shriek A f) ∧ PreservesFiniteColimits (shriek A f) ∧
    (inverseImage A f).PreservesInjectiveObjects

end GeoVolumeTwo.Etale
namespace Specs.GeoVolumeTwo.EtaImages
open _root_.GeoVolumeTwo.Etale
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def continuity : Prop := continuousChange.{u} ∧ continuousPost.{u}
def sets : Prop := imageLaws (Type u)
def groups : Prop := imageLaws AddCommGrpCat.{u} ∧ exactShriek AddCommGrpCat.{u}
def modules : Prop := ∀ (R : Type u) [CommRing R],
  imageLaws (ModuleCat.{u} R) ∧ exactShriek (ModuleCat.{u} R)

def coherence : Prop := ∀ (A : Type (u+1)) [Category.{u} A] (c : continuousChange.{u})
    {W X Y Z : Scheme.{u}} (p : W ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z),
    Functor.whiskerRight (directComp A c p f _ rfl).hom (direct A c g) ≫
      (directComp A c (p ≫ f) g (p ≫ f ≫ g) (Category.assoc ..).symm).hom =
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (direct A c p) (directComp A c f g _ rfl).hom ≫
      (directComp A c p (f ≫ g) _ rfl).hom

open TwoSquare
def pasting : Prop := ∀ {A B C D E F : Type (u+1)}
    [Category.{u+1} A] [Category.{u+1} B] [Category.{u+1} C] [Category.{u+1} D]
    [Category.{u+1} E] [Category.{u+1} F]
    {L : A ⥤ B} {R : B ⥤ A} {M : C ⥤ D} {S : D ⥤ C}
    (a : L ⊣ R) (b : M ⊣ S) {G : A ⥤ C} {H : B ⥤ D} (α : TwoSquare R H G S),
    (∀ {N : E ⥤ F} {T : F ⥤ E} (d : N ⊣ T) {I : C ⥤ E} {J : D ⥤ F}
      (β : TwoSquare S J I T),
      (mateEquiv a d).symm (α ≫ᵥ β) =
        ((mateEquiv a b).symm α) ≫ₕ ((mateEquiv b d).symm β)) ∧
    (∀ {N : B ⥤ E} {T : E ⥤ B} {P : D ⥤ F} {U : F ⥤ D}
      (d : N ⊣ T) (e : P ⊣ U) {I : E ⥤ F} (β : TwoSquare T I H U),
      (mateEquiv (a.comp d) (b.comp e)).symm (β ≫ₕ α) =
        ((mateEquiv a b).symm α) ≫ᵥ ((mateEquiv d e).symm β))


def rectangles : Prop := ∀ (A : Type (u+1)) [Category.{u} A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    {c : continuousChange.{u}} (a : Adjoints A c)
    {U V W X Y Z : Scheme.{u}}
    {p : U ⟶ V} {f : V ⟶ X} {q : U ⟶ W} {g : W ⟶ X}
    {h : X ⟶ Z} {k : W ⟶ Y} {m : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) (v : g ≫ h = k ≫ m)
    (r : p ≫ f ≫ h = (q ≫ k) ≫ m),
    (baseChange (c := c) a w ≫ₕ baseChange (c := c) a v) =
    TwoSquare.whiskerTop (TwoSquare.whiskerBottom (baseChange (c := c) a r)
      (directComp A c q k _ rfl).inv) (directComp A c f h _ rfl).hom ∧
    (baseChange (c := c) a v.symm ≫ᵥ baseChange (c := c) a w.symm) =
    TwoSquare.whiskerLeft (TwoSquare.whiskerRight (baseChange (c := c) a r.symm)
      (inverseComp (c := c) a f h _ rfl).inv) (inverseComp (c := c) a q k _ rfl).hom
def inverseCoherence : Prop := ∀ (A : Type (u+1)) [Category.{u} A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    {c : continuousChange.{u}} (a : Adjoints A c)
    {W X Y Z : Scheme.{u}} (p : W ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z),
    (inverseComp (c := c) a (p ≫ f) g (p ≫ f ≫ g) (Category.assoc ..).symm).hom ≫
      Functor.whiskerLeft (inverseImage A g) (inverseComp (c := c) a p f _ rfl).hom =
    (inverseComp (c := c) a p (f ≫ g) _ rfl).hom ≫
      Functor.whiskerRight (inverseComp (c := c) a f g _ rfl).hom (inverseImage A p) ≫
      (Functor.associator _ _ _).hom

def declarationType {T : Sort*} (_ : T) := T
def directType := declarationType (@_root_.GeoVolumeTwo.Etale.direct.{u})
def inverseImageType := declarationType (@_root_.GeoVolumeTwo.Etale.inverseImage.{u})
def shriekType := declarationType (@_root_.GeoVolumeTwo.Etale.shriek.{u})
def restrictType := declarationType (@_root_.GeoVolumeTwo.Etale.restrict.{u})
def directCompType := declarationType (@_root_.GeoVolumeTwo.Etale.directComp.{u})
def inverseCompType := declarationType (@_root_.GeoVolumeTwo.Etale.inverseComp.{u})
def baseChangeType := declarationType (@_root_.GeoVolumeTwo.Etale.baseChange.{u})
def constructibleSetType := declarationType (@_root_.GeoVolumeTwo.Etale.constructibleSet.{u})
def constructibleAbType := declarationType (@_root_.GeoVolumeTwo.Etale.constructibleAb.{u})
def constructibleModType := declarationType (@_root_.GeoVolumeTwo.Etale.constructibleMod.{u})
end Specs.GeoVolumeTwo.EtaImages
