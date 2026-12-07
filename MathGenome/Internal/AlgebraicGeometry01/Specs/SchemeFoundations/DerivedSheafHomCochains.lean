import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.CochainComplexPlus

noncomputable section

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.HomComplex

universe u

namespace Specs.SchemeFoundations.DerivedSheafHomCochains

open _root_.SchemeFoundations.LineBundleSpecs (HomOn AdditiveHomOn homToSheaf internalHom unit)
open _root_.SchemeFoundations.DerivedSchemeSections (sections)

abbrev Complex (X : Scheme.{u}) := CochainComplex X.Modules ℤ
def bounded (X : Scheme.{u}) : ObjectProperty (Complex X) :=
  fun K => (∃ l : ℤ, K.IsStrictlyGE l) ∧ (∃ h : ℤ, K.IsStrictlyLE h)

abbrev BoundedComplex (X : Scheme.{u}) := (bounded X).FullSubcategory

abbrev onOpen {X : Scheme.{u}} (U : X.Opens) : X.Modules ⥤ U.toScheme.Modules :=
  Scheme.Modules.restrictFunctor U.ι

instance {X : Scheme.{u}} (U : X.Opens) : PreservesFiniteLimits (onOpen U) := by
  let F := AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U
  have e : F ≅ onOpen U := Scheme.Modules.overFunctorEquiv U
  letI : F.IsRightAdjoint := inferInstanceAs
    (AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U).IsRightAdjoint
  letI : PreservesLimitsOfSize.{0, 0} F :=
    (Adjunction.ofIsRightAdjoint F).rightAdjoint_preservesLimits
  have hF : PreservesFiniteLimits F := PreservesLimitsOfSize.preservesFiniteLimits F
  exact @preservesFiniteLimits_of_natIso _ _ _ _ F _ e hF

instance {X : Scheme.{u}} (U : X.Opens) : PreservesFiniteColimits (onOpen U) := by
  let F := AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U
  have e : F ≅ onOpen U := Scheme.Modules.overFunctorEquiv U
  letI : F.IsLeftAdjoint := inferInstanceAs
    (AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U).IsLeftAdjoint
  letI : PreservesColimitsOfSize.{0, 0} F :=
    (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits
  have hF : PreservesFiniteColimits F := PreservesColimitsOfSize.preservesFiniteColimits F
  exact @preservesFiniteColimits_of_natIso _ _ _ _ F _ e hF

instance {X : Scheme.{u}} (U : X.Opens) : (onOpen U).Additive := by
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts (onOpen U)
  exact Functor.additive_of_preservesBinaryBiproducts _

abbrev onOpenComplex {X : Scheme.{u}} (U : X.Opens) : Complex X ⥤ Complex U.toScheme :=
  (onOpen U).mapHomologicalComplex (.up ℤ)

def restrictionPreservesInjectivesType : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens) (I : X.Modules), Injective I →
    Injective ((onOpen U).obj I)

abbrev sheafification (X : Scheme.{u}) : X.PresheafOfModules ⥤ X.Modules :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

/-- A degree-zero map of ordinary signed Hom complexes, by composition of cochains. -/
def ordinaryMap {X : Scheme.{u}} {A A' B B' : Complex X}
    (f : A' ⟶ A) (g : B ⟶ B') :
    CochainComplex.HomComplex A B ⟶ CochainComplex.HomComplex A' B' where
  f r := AddCommGrpCat.ofHom
    { toFun := fun a => ((Cochain.ofHom f).comp a (zero_add r)).comp
        (Cochain.ofHom g) (add_zero r)
      map_zero' := by simp [Cochain.comp_zero, Cochain.zero_comp]
      map_add' := by intros; simp [Cochain.comp_add, Cochain.add_comp] }
  comm' r s _ := by
    ext a
    symm
    change ((Cochain.ofHom f).comp (δ r s a) (zero_add s)).comp
        (Cochain.ofHom g) (add_zero s) =
      δ r s (((Cochain.ofHom f).comp a (zero_add r)).comp (Cochain.ofHom g) (add_zero r))
    rw [δ_comp_ofHom, δ_ofHom_comp]

abbrev underlyingSections {X : Scheme.{u}} (U : X.Opens) :=
  (sections U ⋙ forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u}).mapHomologicalComplex (.up ℤ)

/-- Local degree-zero sheaf Hom maps are specified on the common upstream
internal Hom by composition on sections before sheafification. -/
structure InternalMaps where
  map {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    internalHom A B ⟶ internalHom A' B'
  app {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B')
      (U : X.Opens) (v : HomOn A B U) :
    ∃ w : HomOn A' B' U,
      (map a b).app U ((homToSheaf A B).app (op U) v) =
        (homToSheaf A' B').app (op U) w ∧
      ∀ (V : Over U) (s : Γ(A', V.left)),
        w.val.apply V s = b.app V.left (v.val.apply V (a.app V.left s))

/-- The signed complex of internal sheaf Homs and its maps of complexes. -/
structure SignedModel (H : InternalMaps.{u}) where
  total (X : Scheme.{u}) : (Complex X)ᵒᵖ × Complex X ⥤ Complex X
  degreeIso {X : Scheme.{u}} (A B : Complex X) (r : ℤ) :
    ((total X).obj (op A, B)).X r ≅
      ∏ᶜ (fun t : Triplet r => internalHom (A.X t.p) (B.X t.q))
  differential {X : Scheme.{u}} (A B : Complex X) (r s : ℤ) (h : r + 1 = s)
      (p q : ℤ) (hpq : p + s = q) :
    let P := fun (r : ℤ) (t : Triplet r) =>
      internalHom (A.X t.p) (B.X t.q)
    let π := fun (r : ℤ) (t : Triplet r) =>
      (degreeIso A B r).hom ≫ Pi.π (P r) t
    ((total X).obj (op A, B)).d r s ≫ π s ⟨p, q, hpq⟩ =
      (π r ⟨p, p + r, rfl⟩ ≫ H.map (𝟙 _) (B.d (p + r) q)) +
        s.negOnePow • (π r ⟨p + 1, q, by omega⟩ ≫ H.map (A.d p (p + 1)) (𝟙 _))
  map_degree {X : Scheme.{u}} {A A' B B' : Complex X}
      (f : A' ⟶ A) (g : B ⟶ B') (r : ℤ) (t : Triplet r) :
    ((total X).map (f.op, g)).f r ≫ (degreeIso A' B' r).hom ≫ Pi.π _ t =
      (degreeIso A B r).hom ≫ Pi.π _ t ≫ H.map (f.f t.p) (g.f t.q)
  boundedBelow {X : Scheme.{u}} (A : BoundedComplex X) (B : CochainComplex.Plus X.Modules) :
    CochainComplex.plus X.Modules ((total X).obj (op A.obj, B.obj))
  homotopy {X : Scheme.{u}} {A A' B B' : Complex X}
      {f f' : A' ⟶ A} {g g' : B ⟶ B'}
      (hf : Homotopy f f') (hg : Homotopy g g') :
    Nonempty (Homotopy ((total X).map (X := (op A, B)) (Y := (op A', B')) (f.op, g))
        ((total X).map (X := (op A, B)) (Y := (op A', B')) (f'.op, g')))
  restrictIso {X : Scheme.{u}} (U : X.Opens) :
    total X ⋙ onOpenComplex U ≅ ((onOpenComplex U).op.prod (onOpenComplex U)) ⋙ total U.toScheme
  sectionIso {X : Scheme.{u}} (U : X.Opens) (A B : Complex X) :
    (underlyingSections U).obj ((total X).obj (op A, B)) ≅
      CochainComplex.HomComplex ((onOpenComplex U).obj A) ((onOpenComplex U).obj B)
  section_naturality {X : Scheme.{u}} (U : X.Opens) {A A' B B' : Complex X}
      (f : A' ⟶ A) (g : B ⟶ B') :
    (underlyingSections U).map ((total X).map (f.op, g)) ≫
      (sectionIso U A' B').hom =
    (sectionIso U A B).hom ≫ ordinaryMap ((onOpenComplex U).map f) ((onOpenComplex U).map g)
  section_component {X : Scheme.{u}} (U : X.Opens) (A B : Complex X) (r : ℤ)
      (t : Triplet r) (x : Γ(((total X).obj (op A, B)).X r, U)) :
    ∃ v : HomOn (A.X t.p) (B.X t.q) U,
      ((degreeIso A B r).hom ≫ Pi.π _ t).app U x =
        (homToSheaf (A.X t.p) (B.X t.q)).app (op U) v ∧
      ∀ (V : U.toScheme.Opens) (y : Γ((A.X t.p).restrict U.ι, V)),
        (Cochain.v ((sectionIso U A B).hom.f r x) t.p t.q t.hpq).app V y =
          ((B.X t.q).restrictAppIso U.ι V).inv
            (v.val.apply
              (Over.mk (homOfLE (x := U.ι ''ᵁ V) (y := U) (U.ι_image_le V)))
              (((A.X t.p).restrictAppIso U.ι V).hom y))

abbrev totalObj {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} (A B : Complex X) : Complex X := (S.total X).obj (op A, B)

abbrev totalMap {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} {A A' B B' : Complex X} (f : A' ⟶ A) (g : B ⟶ B') :
    totalObj S A B ⟶ totalObj S A' B' := (S.total X).map (f.op, g)

def flasqueHomType : Prop :=
  ∀ (X : Scheme.{u}) (A I : X.Modules), Injective I →
    AdvancedHomologicalAlgebra.SheafTheory.IsFlasque X.ringCatSheaf (internalHom A I)

def extensionByZeroExactType : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens),
    ∃ L : U.toScheme.Modules ⥤ X.Modules,
      Nonempty (L ⊣ onOpen U) ∧ PreservesFiniteLimits L ∧ PreservesFiniteColimits L

namespace SignedModel

variable {H : InternalMaps.{u}} (S : SignedModel H)

abbrev π {X : Scheme.{u}} (A B : Complex X) {r : ℤ} (t : Triplet r) :=
  (S.degreeIso A B r).hom ≫ Pi.π _ t

end SignedModel

/-- The component of each shift comparison is signed reindexing. -/
structure ShiftComparisons {H : InternalMaps.{u}} (S : SignedModel H) where
  right {X : Scheme.{u}} (A B : Complex X) (a : ℤ) :
    (totalObj S A B)⟦a⟧ ≅ totalObj S A (B⟦a⟧)
  right_component {X : Scheme.{u}} (A B : Complex X) (a r : ℤ) (t : Triplet r) :
    ((right A B a).hom.f r) ≫ S.π A (B⟦a⟧) t =
      ((totalObj S A B).shiftFunctorObjXIso a r (r + a) rfl).hom ≫
        S.π A B ⟨t.p, t.q + a, by have := t.hpq; omega⟩ ≫
          H.map (𝟙 _) (B.shiftFunctorObjXIso a t.q (t.q + a) rfl).inv
  left {X : Scheme.{u}} (A B : Complex X) (a : ℤ) :
    (totalObj S A B)⟦-a⟧ ≅ totalObj S (A⟦a⟧) B
  left_component {X : Scheme.{u}} (A B : Complex X) (a r : ℤ) (t : Triplet r) :
    ((left A B a).hom.f r) ≫ S.π (A⟦a⟧) B t =
      (a * r + (a * (a - 1)) / 2).negOnePow •
        (((totalObj S A B).shiftFunctorObjXIso (-a) r (r + -a) rfl).hom ≫
          S.π A B ⟨t.p + a, t.q, by have := t.hpq; omega⟩ ≫
            H.map (A.shiftFunctorObjXIso a t.p (t.p + a) rfl).hom (𝟙 _))

open CochainComplex.mappingCone

/-- Cone comparisons with both graded projections specified. -/
structure ConeComparisons {H : InternalMaps.{u}} (S : SignedModel H) where
  right {X : Scheme.{u}} (A : Complex X) {B C : Complex X} (f : B ⟶ C) :
    CochainComplex.mappingCone (totalMap S (𝟙 A) f) ≅
      totalObj S A (CochainComplex.mappingCone f)
  right_fst {X : Scheme.{u}} (A : Complex X) {B C : Complex X} (f : B ⟶ C)
      (r : ℤ) (t : Triplet r) :
    (right A f).hom.f r ≫ S.π A (CochainComplex.mappingCone f) t ≫
        H.map (𝟙 _) ((fst f).1.v t.q (t.q + 1) rfl) =
      (fst (totalMap S (𝟙 A) f)).1.v r (r + 1) rfl ≫
        S.π A B ⟨t.p, t.q + 1, by have := t.hpq; omega⟩
  right_snd {X : Scheme.{u}} (A : Complex X) {B C : Complex X} (f : B ⟶ C)
      (r : ℤ) (t : Triplet r) :
    (right A f).hom.f r ≫ S.π A (CochainComplex.mappingCone f) t ≫
        H.map (𝟙 _) ((snd f).v t.q t.q (add_zero _)) =
      (snd (totalMap S (𝟙 A) f)).v r r (add_zero _) ≫ S.π A C t
  left {X : Scheme.{u}} {A B : Complex X} (f : A ⟶ B) (C : Complex X) :
    totalObj S (CochainComplex.mappingCone f) C ≅
      (CochainComplex.mappingCone (totalMap S f (𝟙 C)))⟦(-1 : ℤ)⟧
  left_fst {X : Scheme.{u}} {A B : Complex X} (f : A ⟶ B) (C : Complex X)
      (r : ℤ) (t : Triplet (r - 1)) :
    let g := totalMap S f (𝟙 C)
    let K := CochainComplex.mappingCone g
    (left f C).hom.f r ≫ (K.shiftFunctorObjXIso (-1) r (r - 1) (by omega)).hom ≫
        (snd g).v (r - 1) (r - 1) (add_zero _) ≫ S.π A C t =
      (r + 1).negOnePow • (S.π (CochainComplex.mappingCone f) C
        ⟨t.p - 1, t.q, by have := t.hpq; omega⟩ ≫
        H.map ((inl f).v t.p (t.p - 1) (by omega)) (𝟙 _))
  left_snd {X : Scheme.{u}} {A B : Complex X} (f : A ⟶ B) (C : Complex X)
      (r : ℤ) (t : Triplet r) :
    let g := totalMap S f (𝟙 C)
    let K := CochainComplex.mappingCone g
    (left f C).hom.f r ≫ (K.shiftFunctorObjXIso (-1) r (r - 1) (by omega)).hom ≫
        (fst g).1.v (r - 1) r (by omega) ≫ S.π B C t =
      S.π (CochainComplex.mappingCone f) C t ≫ H.map ((inr f).f t.p) (𝟙 _)

abbrev unitComplex (X : Scheme.{u}) : Complex X :=
  (CochainComplex.singleFunctor X.Modules 0).obj (unit X)

/-- Evaluation on the unit term, after projection to source degree zero. -/
structure UnitComparison {H : InternalMaps.{u}} (S : SignedModel H) where
  iso {X : Scheme.{u}} (B : Complex X) : totalObj S (unitComplex X) B ≅ B
  component {X : Scheme.{u}} (B : Complex X) (r : ℤ) (U : X.Opens)
      (x : Γ((totalObj S (unitComplex X) B).X r, U)) :
    ∃ v : HomOn (unit X) (B.X r) U,
      ((S.π (unitComplex X) B ⟨0, r, zero_add r⟩ ≫
        H.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (unit X)).inv (𝟙 _)).app U x) =
        (homToSheaf (unit X) (B.X r)).app (op U) v ∧
      ((iso B).hom.f r).app U x = v.val.apply (Over.mk (𝟙 U)) (1 : Γ(X, U))

def internalMapsType : Prop := Nonempty InternalMaps.{u}

def constructionType : Prop :=
  Nonempty (Σ (H : InternalMaps.{u}) (S : SignedModel H),
    ShiftComparisons S × ConeComparisons S × UnitComparison S)

end Specs.SchemeFoundations.DerivedSheafHomCochains
