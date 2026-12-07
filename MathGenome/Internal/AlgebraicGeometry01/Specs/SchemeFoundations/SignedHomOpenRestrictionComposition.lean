import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineRegularImmersionKoszulModel

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs (internalHom homToSheaf HomOn AdditiveHomOn)
open Specs.SchemeFoundations.DerivedSheafHom
open CochainComplex.HomComplex (Triplet)

universe u

namespace Specs.SchemeFoundations.SignedHomOpenRestrictionComposition

abbrev moduleRestriction {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :=
  Scheme.Modules.restrictFunctor f

theorem moduleRestrictionAdditive {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (moduleRestriction f).Additive where
  map_add := by intros; ext U x; rfl

attribute [local instance] moduleRestrictionAdditive

abbrev complexRestriction {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :=
  (moduleRestriction f).mapHomologicalComplex (.up ℤ)

abbrev projection {H : InternalMaps.{u}} (S : SignedModel H)
    {Y : Scheme.{u}} (A B : Complex Y) (r : ℤ) (t : Triplet r) :
    (totalObj S A B).X r ⟶ internalHom (A.X t.p) (B.X t.q) :=
  (S.degreeIso A B r).hom ≫ Pi.π _ t

abbrev compositionIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    complexRestriction (f ≫ g) ≅ complexRestriction g ⋙ complexRestriction f :=
  NatIso.mapHomologicalComplex (Scheme.Modules.restrictFunctorComp f g) (.up ℤ)

/-- The actual action of the restricted signed complex on local linear maps.
Each output component is evaluated on all subopens of the section domain. -/
def SectionFormula {H : InternalMaps.{u}} (S : SignedModel H)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y)
    (e : (complexRestriction f).obj (totalObj S A B) ⟶
      totalObj S ((complexRestriction f).obj A) ((complexRestriction f).obj B)) : Prop :=
  ∀ (r : ℤ) (t : Triplet r) (U : X.Opens)
    (x : Γ(((complexRestriction f).obj (totalObj S A B)).X r, U))
    (v : HomOn (A.X t.p) (B.X t.q) (f ''ᵁ U)),
    (projection S A B r t).app (f ''ᵁ U) (((totalObj S A B).X r).restrictAppIso f U |>.hom x) =
      (homToSheaf _ _).app (op (f ''ᵁ U)) v →
    ∃ w : HomOn ((A.X t.p).restrict f) ((B.X t.q).restrict f) U,
      (e.f r ≫ projection S ((complexRestriction f).obj A)
          ((complexRestriction f).obj B) r t).app U x =
        (homToSheaf _ _).app (op U) w ∧
      ∀ (V : Over U) (y : Γ((A.X t.p).restrict f, V.left)),
        w.val.apply V y =
          ((B.X t.q).restrictAppIso f V.left).inv
            (v.val.apply ((Over.post (X := U) f.opensFunctor).obj V)
              (((A.X t.p).restrictAppIso f V.left).hom y))

/-- Coherent open restriction for the shared signed internal Hom model. -/
structure Comparison {H : InternalMaps.{u}} (S : SignedModel H) where
  iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y) :
    (complexRestriction f).obj (totalObj S A B) ≅
      totalObj S ((complexRestriction f).obj A) ((complexRestriction f).obj B)
  sectionFormula {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A B : Complex Y) :
    SectionFormula S f A B (iso f A B).hom
  naturality {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
      {A A' B B' : Complex Y} (a : A' ⟶ A) (b : B ⟶ B') :
    (complexRestriction f).map (totalMap S a b) ≫ (iso f A' B').hom =
      (iso f A B).hom ≫ totalMap S ((complexRestriction f).map a) ((complexRestriction f).map b)
  composition {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
      [IsOpenImmersion f] [IsOpenImmersion g] (A B : Complex Z) :
    (iso (f ≫ g) A B).hom ≫
      totalMap S ((compositionIso f g).inv.app A) ((compositionIso f g).hom.app B) =
      (compositionIso f g).hom.app (totalObj S A B) ≫
        (complexRestriction f).map (iso g A B).hom ≫
        (iso f ((complexRestriction g).obj A) ((complexRestriction g).obj B)).hom

def comparisonType : Prop :=
  ∀ (H : InternalMaps.{u}) (S : SignedModel H), Nonempty (Comparison S)

/-- The formula characterizes the comparison on the actual affine chart
restriction, with the source and target of the Koszul model's restriction. -/
def affineUniquenessType : Prop :=
  ∀ {H : InternalMaps.{u}} {S : SignedModel H} (C : Comparison S)
    {X : Scheme.{u}} (U : X.affineOpens) (A B : Complex X)
    (e : (AffineRegularImmersionKoszulModel.restrictComplex U).obj (totalObj S A B) ≅
      totalObj S ((AffineRegularImmersionKoszulModel.restrictComplex U).obj A)
        ((AffineRegularImmersionKoszulModel.restrictComplex U).obj B)),
    SectionFormula S U.2.fromSpec A B e.hom → e = C.iso U.2.fromSpec A B

def exactRestrictionType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f],
    (moduleRestriction f).PreservesHomology

/-- The canonical comparison from exactness, in the orientation of the affine
Koszul comparison after identifying the ambient signed Hom. -/
def cohomologyIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    [(moduleRestriction f).PreservesHomology] (A : Complex Y) (r : ℤ) :
    ((complexRestriction f).obj A).homology r ≅ (moduleRestriction f).obj (A.homology r) :=
  (A.sc r).mapHomologyIso (moduleRestriction f)

/-- Cohomology of a roof, with both arrows specified. -/
def roofIso {X : Scheme.{u}} {A B T : Complex X} (a : A ⟶ T) (b : B ⟶ T)
    [QuasiIso a] [QuasiIso b] (r : ℤ) : A.homology r ≅ B.homology r :=
  asIso (HomologicalComplex.homologyMap a r) ≪≫
    (asIso (HomologicalComplex.homologyMap b r)).symm

/-- Exact restriction transports both arrows of the cohomology comparison.
In particular the arrows can be the actual signed augmentation and
coefficient-resolution maps on the affine chart. -/
def cohomologyRoofType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    [(moduleRestriction f).PreservesHomology] {A B T : Complex Y} (a : A ⟶ T) (b : B ⟶ T)
    [QuasiIso a] [QuasiIso b] (r : ℤ),
    letI := HomologicalComplex.quasiIso_map_of_preservesHomology a (moduleRestriction f)
    letI := HomologicalComplex.quasiIso_map_of_preservesHomology b (moduleRestriction f)
    (roofIso ((complexRestriction f).map a) ((complexRestriction f).map b) r).hom ≫
      (cohomologyIso f B r).hom =
    (cohomologyIso f A r).hom ≫ (moduleRestriction f).map (roofIso a b r).hom

end Specs.SchemeFoundations.SignedHomOpenRestrictionComposition
