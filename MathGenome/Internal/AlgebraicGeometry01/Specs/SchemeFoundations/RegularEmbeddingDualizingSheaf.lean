import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothEmbeddingAdjunction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHom
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularKoszulResolution
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalAffineSections
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SignedHomOpenRestrictionComposition
import Mathlib.Algebra.Homology.Embedding.CochainComplex

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry CategoryTheory.Pretriangulated

universe u

namespace Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf

open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.SmoothEmbeddingAdjunction
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence
open Specs.SchemeFoundations.ConormalAffineSections
open _root_.AdvCommAlg.Koszul

noncomputable section

attribute [local instance] HasDerivedCategory.standard

abbrev push {Z P : Scheme.{u}} (i : Z ⟶ P) := Scheme.Modules.pushforward i

/-- Annihilation by the defining ideal is tested on every subopen. -/
def Annihilated {Z P : Scheme.{u}} (i : Z ⟶ P) {N : P.Modules} {U : P.Opens}
    (s : Γ(N, U)) : Prop :=
  ∀ (V : P.Opens) (j : V ⟶ U) (a : RingHom.ker (i.app V).hom),
    a.val • N.presheaf.map j.op s = 0

/-- The unshifted annihilator adjunction on all sheaves of modules. -/
structure ClosedAdjunction {Z P : Scheme.{u}} (i : Z ⟶ P) where
  right : P.Modules ⥤ Z.Modules
  adj : push i ⊣ right
  exactPush : PreservesFiniteColimits (push i)
  additiveRight : right.Additive
  counitInjective (N : P.Modules) (U : P.Opens) :
    Function.Injective ((adj.counit.app N).app U)
  counitImage (N : P.Modules) (U : P.Opens) (s : Γ(N, U)) :
    s ∈ Set.range ((adj.counit.app N).app U) ↔ Annihilated i s

/-- The sectionwise internal Hom isomorphism takes the adjunct by factoring
through the counit on every subopen. -/
structure ClosedHom {Z P : Scheme.{u}} {i : Z ⟶ P} (A : ClosedAdjunction i)
    (H : InternalMaps.{u}) where
  iso (M : Z.Modules) (N : P.Modules) :
    internalHom ((push i).obj M) N ≅ (push i).obj (internalHom M (A.right.obj N))
  onSections (M : Z.Modules) (N : P.Modules) (U : P.Opens)
      (v : HomOn ((push i).obj M) N U) :
    ∃ w : HomOn M (A.right.obj N) (i ⁻¹ᵁ U),
      (iso M N).hom.app U
          ((homToSheaf ((push i).obj M) N).app (op U) v) =
        (homToSheaf M (A.right.obj N)).app (op (i ⁻¹ᵁ U)) w ∧
      ∀ (V : Over U) (t : Γ(M, i ⁻¹ᵁ V.left)),
        (A.adj.counit.app N).app V.left
          (w.val.apply (Over.mk ((Opens.map i.base).map V.hom)) t) = v.val.apply V t
  naturality {M M' : Z.Modules} {N N' : P.Modules} (f : M' ⟶ M) (g : N ⟶ N') :
    H.map ((push i).map f) g ≫ (iso M' N').hom =
      (iso M N).hom ≫ (push i).map (H.map f (A.right.map g))
  unitIso (N : P.Modules) : internalHom ((push i).obj (unit Z)) N ≅
    (push i).obj (A.right.obj N)
  unitIso_counit (N : P.Modules) (U : P.Opens)
      (v : HomOn ((push i).obj (unit Z)) N U) :
    ((unitIso N).hom ≫ A.adj.counit.app N).app U
      ((homToSheaf _ _).app (op U) v) =
        v.val.apply (Over.mk (𝟙 U)) (1 : Γ(Z, i ⁻¹ᵁ U))

def closedAdjunctionType : Prop :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i],
    ∃ A : ClosedAdjunction i, ∀ H : InternalMaps.{u}, Nonempty (ClosedHom A H)

abbrev pushComplex {Z P : Scheme.{u}} (i : Z ⟶ P) :=
  (push i).mapHomologicalComplex (.up ℤ)

abbrev pushDerived {Z P : Scheme.{u}} {i : Z ⟶ P} (A : ClosedAdjunction i) :
    DC Z ⥤ DC P :=
  letI := A.exactPush
  (push i).mapDerivedCategory

abbrev rightComplex {Z P : Scheme.{u}} {i : Z ⟶ P} (A : ClosedAdjunction i) :
    Complex P ⥤ Complex Z :=
  letI := A.additiveRight
  A.right.mapHomologicalComplex (.up ℤ)

abbrev single (X : Scheme.{u}) := DerivedCategory.singleFunctor X.Modules 0

abbrev shapeSingle (X : Scheme.{u}) (M : X.Modules) : Complex X :=
  (CochainComplex.singleFunctor X.Modules 0).obj M

abbrev ωP {P T : Scheme.{u}} (p : P ⟶ T) (n : ℕ) := relativeDifferentialForms p n

abbrev ωZ {Z P T : Scheme.{u}} (i : Z ⟶ P) (p : P ⟶ T) (d : ℕ) :=
  relativeDifferentialForms (i ≫ p) d

abbrev determinantLine {Z P T : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i]
    (p : P ⟶ T) (n c : ℕ) : Z.Modules :=
  tensor ((Scheme.Modules.pullback i).obj (ωP p n)) (dual (exteriorPower (conormal i) c))

/-- The adjunction for an injective complex, with its image represented by the
termwise right adjoint. Its inverse is the shifted derived counit. -/
structure InjectiveAdjunction {Z P : Scheme.{u}} {i : Z ⟶ P}
    (A : ClosedAdjunction i) (I : InjectiveComplex P) where
  injective : injectivePlus Z ((rightComplex A).obj I.obj)
  homEquiv (B : DC Z) (r : ℤ) :
    ((pushDerived A).obj B ⟶ (DerivedCategory.Q.obj I.obj)⟦r⟧) ≃+
      (B ⟶ (DerivedCategory.Q.obj ((rightComplex A).obj I.obj))⟦r⟧)
  inv_eq (B : DC Z) (r : ℤ) (v : B ⟶ (DerivedCategory.Q.obj
      ((rightComplex A).obj I.obj))⟦r⟧) :
    letI := A.exactPush
    letI := A.additiveRight
    let e : (pushComplex i).obj ((rightComplex A).obj I.obj) ⟶ I.obj :=
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (A.right ⋙ push i)) (.up ℤ)).hom.app I.obj)
        ≫ (A.adj.counit.mapHomologicalComplex (.up ℤ)).app I.obj ≫
        (Functor.mapHomologicalComplexIdIso P.Modules (.up ℤ)).hom.app I.obj
    (homEquiv B r).symm v =
      (pushDerived A).map v ≫ ((pushDerived A).commShiftIso r).hom.app _ ≫
        (shiftFunctor _ r).map (((push i).mapDerivedCategoryFactors.hom.app _) ≫
          DerivedCategory.Q.map e)

abbrev shiftPrecomp {C : Type*} [Category C] [HasShift C ℤ] {A B K : C}
    {a r : ℤ} (f : A ⟶ B⟦a⟧) (g : B ⟶ K⟦r⟧) : A ⟶ K⟦r+a⟧ :=
  f ≫ (shiftFunctor C a).map g ≫ (shiftFunctorAdd C r a).inv.app K

/-- Compatibility includes a shifted input from an arbitrary derived object. -/
def ShiftedComposition {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
    {I : InjectiveComplex P} (L : InjectiveAdjunction A I) : Prop :=
  letI := A.exactPush
  ∀ {B B' : DC Z} (a r : ℤ) (f : B' ⟶ B⟦a⟧)
      (g : (pushDerived A).obj B ⟶ (DerivedCategory.Q.obj I.obj)⟦r⟧),
    L.homEquiv B' (r+a)
        (shiftPrecomp ((pushDerived A).map f ≫ ((pushDerived A).commShiftIso a).hom.app B) g) =
      shiftPrecomp f (L.homEquiv B r g)

def injectiveAdjunctionType : Prop :=
  ∀ {Z P : Scheme.{u}} {i : Z ⟶ P} (A : ClosedAdjunction i) (I : InjectiveComplex P),
    ∃ L : InjectiveAdjunction A I, ShiftedComposition L

abbrev asInjective {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
    {I : InjectiveComplex P} (L : InjectiveAdjunction A I) : InjectiveComplex Z :=
  ⟨(rightComplex A).obj I.obj, L.injective⟩

abbrev pushBounded {Z P : Scheme.{u}} (i : Z ⟶ P) (B : BoundedComplex Z) :
    BoundedComplex P := ⟨(pushComplex i).obj B.obj, by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := B.property
  exact ⟨⟨l, inferInstance⟩, ⟨r, inferInstance⟩⟩⟩

abbrev homModel {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}}
    (B : BoundedComplex X) (I : InjectiveComplex X) :=
  (modelPlus S X).obj (op B, I)

abbrev rHomModel {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S)
    {X : Scheme.{u}} (B : BoundedComplex X) (I : InjectiveComplex X) :=
  (D.rHom X).obj (op ((boundedQ X).obj B), (injectiveQ X).obj I)

abbrev viaPushSingle {Z P : Scheme.{u}} {i : Z ⟶ P} (A : ClosedAdjunction i)
    (M : Z.Modules) :
    (pushDerived A).obj ((single Z).obj M) ≅ (single P).obj ((push i).obj M) :=
  letI := A.exactPush
  ((push i).mapDerivedCategorySingleFunctor 0).app M

/-- Transport a shifted morphism to the category of the top open. -/
def restrictMorph {X : Scheme.{u}} {B K : DC X} (U : X.Opens) (r : ℤ)
    (f : B ⟶ K⟦r⟧) :
    (onOpenDerived U).obj B ⟶ ((onOpenDerived U).obj K)⟦r⟧ :=
  (onOpenDerived U).map f ≫ ((onOpenDerived U).commShiftIso r).hom.app K

abbrev injectiveQIso {X : Scheme.{u}} (I : InjectiveComplex X) :
    DerivedCategory.Plus.ι.obj ((injectiveQ X).obj I) ≅ DerivedCategory.Q.obj I.obj :=
  (DerivedCategory.Plus.QCompιIso X.Modules).app ⟨I.obj, I.property.1⟩

set_option maxHeartbeats 800000 in
/-- The same termwise adjunction compares the signed models and their
hypercohomology interpretations. -/
structure HomAdjunction {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
    {H : InternalMaps.{u}} (F : ClosedHom A H) {S : SignedModel H} {D : DerivedModel H S}
    (C : SectionsComparison D) {I : InjectiveComplex P} (L : InjectiveAdjunction A I) where
  complexIso (B : BoundedComplex Z) : (homModel S (pushBounded i B) I).obj ≅
    (pushComplex i).obj (homModel S B (asInjective L)).obj
  component (B : BoundedComplex Z) (r : ℤ) (t : CochainComplex.HomComplex.Triplet r) :
    (complexIso B).hom.f r ≫ (push i).map ((S.degreeIso B.obj (asInjective L).obj r).hom ≫
        Pi.π _ t) =
      (S.degreeIso (pushBounded i B).obj I.obj r).hom ≫ Pi.π _ t ≫ (F.iso (B.obj.X t.p) (I.obj.X t.q)).hom
  unitComplexIso : (homModel S (pushBounded i ((singleBounded Z 0).obj (unit Z))) I).obj ≅
    (pushComplex i).obj (asInjective L).obj
  unitComponent (r : ℤ) :
    let K := (pushComplex i).obj (shapeSingle Z (unit Z))
    let π := (S.degreeIso K I.obj r).hom ≫ Pi.π
      (fun t : CochainComplex.HomComplex.Triplet r => internalHom (K.X t.p) (I.obj.X t.q))
      ⟨0, r, zero_add r⟩
    let m : internalHom (K.X 0) (I.obj.X r) ⟶
        internalHom ((push i).obj (unit Z)) (I.obj.X r) :=
      H.map ((push i).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (unit Z)).inv)
        (𝟙 (I.obj.X r))
    (unitComplexIso.hom).f r = π ≫ m ≫ (F.unitIso (I.obj.X r)).hom
  -- The derived section comparison is induced by reidentifying global
  -- sections of the two cochain models.
  hyperIso (B : BoundedComplex Z) (r : ℤ) :
    AddCommGrpCat.of ((hypercohomology (⊤ : P.Opens) r).obj
      (rHomModel D (pushBounded i B) I)) ≅
    AddCommGrpCat.of ((hypercohomology (⊤ : Z.Opens) r).obj
      (rHomModel D B (asInjective L)))
  hyperOnModel (B : BoundedComplex Z) (r : ℤ) :
    ∃ e : (underlyingSections (⊤ : P.Opens)).obj
        ((pushComplex i).obj (homModel S B (asInjective L)).obj) ≅
        (underlyingSections (⊤ : Z.Opens)).obj (homModel S B (asInjective L)).obj,
      (∀ n s, e.hom.f n s =
        ((homModel S B (asInjective L)).obj.X n).presheaf.map
          (eqToHom (show (⊤ : Z.Opens) = i ⁻¹ᵁ (⊤ : P.Opens) by simp)).op s) ∧
      ∀ x : ((moduleSections (⊤ : P.Opens)).obj (homModel S (pushBounded i B) I).obj).homology r,
        let eP := (((moduleSections (⊤ : P.Opens)).obj
          (homModel S (pushBounded i B) I).obj).sc r).mapHomologyIso (forget₂ _ AddCommGrpCat)
        let eZ := (((moduleSections (⊤ : Z.Opens)).obj
          (homModel S B (asInjective L)).obj).sc r).mapHomologyIso (forget₂ _ AddCommGrpCat)
        let m := ((underlyingSections (⊤ : P.Opens)).map (complexIso B).hom ≫ e.hom)
        (hyperIso B r).hom (modelSectionMap D ⊤ (pushBounded i B) I r x) =
          modelSectionMap D ⊤ B (asInjective L) r
            (eZ.hom (HomologicalComplex.homologyMap m r (eP.inv x)))
  compares (B : BoundedComplex Z) (r : ℤ)
      (f : (pushDerived A).obj (DerivedCategory.Q.obj B.obj) ⟶
        (DerivedCategory.Q.obj I.obj)⟦r⟧)
      (x : (hypercohomology (⊤ : P.Opens) r).obj (rHomModel D (pushBounded i B) I)) :
    letI := A.exactPush
    let eB := ((push i).mapDerivedCategoryFactors.app B.obj)
    let eI := injectiveQIso I
    let LZ := asInjective L
    let eZ := injectiveQIso LZ
    C.comparison ⊤ ((boundedQ P).obj (pushBounded i B)) ((injectiveQ P).obj I) r x =
      restrictMorph ⊤ r (eB.inv ≫ f ≫ (shiftFunctor _ r).map eI.inv) →
    C.comparison ⊤ ((boundedQ Z).obj B) ((injectiveQ Z).obj LZ) r ((hyperIso B r).hom x) =
      restrictMorph ⊤ r (L.homEquiv _ r f ≫ (shiftFunctor _ r).map eZ.inv)

def homAdjunctionType : Prop :=
  ∀ {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i} {H : InternalMaps.{u}}
    (F : ClosedHom A H) {S : SignedModel H} {D : DerivedModel H S} (C : SectionsComparison D)
    {I : InjectiveComplex P} (L : InjectiveAdjunction A I),
    Nonempty (HomAdjunction F C L)

/-- A regular presentation of the actual ideal on an affine open. -/
structure RegularChart {Z P : Scheme.{u}} (i : Z ⟶ P) (c : ℕ) where
  U : P.affineOpens
  generators : List Γ(P, U.1)
  length_eq : generators.length = c
  ideal_eq : Ideal.ofList generators = RingHom.ker (i.app U.1).hom
  regular : RingTheory.Sequence.IsRegular Γ(P, U.1) generators

abbrev chartRing {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ} (B : RegularChart i c) :=
  Γ(P, B.U.1)

abbrev chartScheme {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ} (B : RegularChart i c) :=
  Spec (chartRing B)

abbrev chartRestriction {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ}
    (B : RegularChart i c) :=
  Scheme.Modules.restrictFunctor B.U.2.fromSpec

abbrev chartKoszul {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ} (B : RegularChart i c) :
    Complex (chartScheme B) :=
  ((tilde.functor (chartRing B)).mapHomologicalComplex (.down ℕ) |>.obj
    (listComplex B.generators)).extend ComplexShape.embeddingDownNat

abbrev restrictComplex {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ} (B : RegularChart i c) :=
  (chartRestriction B).mapHomologicalComplex (.up ℤ)

abbrev chartDual {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ} {H : InternalMaps.{u}}
    (S : SignedModel H) (B : RegularChart i c) (N : P.Modules) :
    Complex (chartScheme B) :=
  totalObj S (chartKoszul B) (shapeSingle (chartScheme B) ((chartRestriction B).obj N))

/-- The actual Koszul augmentation after sheafification and the two comparison
maps into the signed internal Hom with injective coefficients. -/
structure ChartComparison {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ}
    (B : RegularChart i c) {H : InternalMaps.{u}} (S : SignedModel H)
    {N : P.Modules} {I : InjectiveComplex P} (ρ : shapeSingle P N ⟶ I.obj) where
  augmentation : chartKoszul B ⟶ (restrictComplex B).obj (shapeSingle P
    ((push i).obj (unit Z)))
  quotientIso : tilde (ModuleCat.of (chartRing B) ((chartRing B) ⧸ listIdeal B.generators)) ≅
    (chartRestriction B).obj ((push i).obj (unit Z))
  sourceZero : (chartKoszul B).X 0 ≅ tilde ((listComplex B.generators).X 0)
  targetZero : ((restrictComplex B).obj (shapeSingle P ((push i).obj (unit Z)))).X 0 ≅
    (chartRestriction B).obj ((push i).obj (unit Z))
  targetZero_eq : targetZero =
    (chartRestriction B).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _)
  sourceZero_eq : sourceZero = HomologicalComplex.extendXIso _ _ (i := 0) (i' := 0) rfl
  augmentation_zero : augmentation.f 0 ≫ targetZero.hom =
    sourceZero.hom ≫ (tilde.functor (chartRing B)).map (augmentationZero B.generators) ≫
      quotientIso.hom
  quotient_formula (a : chartRing B) :
    (chartSections B.U ((push i).obj (unit Z))).hom
      (quotientIso.hom.app ⊤ (tilde.toOpen _
        ⊤ (Ideal.Quotient.mk (listIdeal B.generators) a))) =
      (show Γ((push i).obj (unit Z), B.U.1) from i.app B.U.1 a)
  augmentation_quasiIso : QuasiIso augmentation
  localCoefficients : shapeSingle (chartScheme B) ((chartRestriction B).obj N) ⟶
    (restrictComplex B).obj I.obj
  localCoefficients_zero :
    localCoefficients.f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom ≫
        (chartRestriction B).map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv ≫ ρ.f 0)
  compareFirst : QuasiIso (totalMap S augmentation (𝟙 ((restrictComplex B).obj I.obj)))
  compareSecond : QuasiIso (totalMap S (𝟙 (chartKoszul B)) localCoefficients)
  vanish (q : ℤ) (hne : q ≠ (c : ℤ)) : IsZero ((chartDual S B N).homology q)

/-- The evaluation bridge to a finite locally free dual tensor. -/
structure DualTensor {X : Scheme.{u}} (H : InternalMaps.{u}) (M : X.Modules) where
  homFunctor : X.Modules ⥤ X.Modules
  additive : homFunctor.Additive
  objIso (N : X.Modules) : homFunctor.obj N ≅ internalHom M N
  homMap {N N' : X.Modules} (f : N ⟶ N') :
    homFunctor.map f ≫ (objIso N').hom = (objIso N).hom ≫ H.map (𝟙 M) f
  exactLimits : PreservesFiniteLimits homFunctor
  exactColimits : PreservesFiniteColimits homFunctor
  iso (N : X.Modules) : tensor (dual M) N ≅ internalHom M N
  evaluates (N : X.Modules) (U : X.Opens) (a : HomOn M (unit X) U) (t : Γ(N, U)) :
    ∃ b : HomOn M N U,
      (iso N).hom.app U
        (tensorSection (dual M) N U ((homToSheaf M (unit X)).app (op U) a) t) =
        (homToSheaf M N).app (op U) b ∧
      ∀ (V : Over U) (s : Γ(M, V.left)),
        b.val.apply V s = (show Γ(X, V.left) from a.val.apply V s) •
          N.presheaf.map V.hom.op t

set_option maxHeartbeats 800000 in
/-- The shifted dualizing object and the adjunction identification used to take
the projective trace. -/
structure DualizingComparison {Z P T : Scheme.{u}} {i : Z ⟶ P} {p : P ⟶ T}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} (F : ClosedHom A H)
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
    (G : HomAdjunction F C L) (n d : ℕ) where
  shifted : (DerivedCategory.Q.obj (asInjective L).obj)⟦(n : ℤ)⟧ ≅
    ((single Z).obj (ωZ i p d))⟦(d : ℤ)⟧
  compare (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    (DerivedCategory.Plus.ι.obj (rHomModel D (pushBounded i ((singleBounded Z 0).obj E)) I))⟦(n : ℤ)⟧ ≅
      ((single P).obj ((push i).obj (tensor (dual E) (ωZ i p d))))⟦(d : ℤ)⟧
  dualTensor (E : Z.Modules) (hE : IsFiniteLocallyFree E) : DualTensor H E
  tensorModel (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    letI := (dualTensor E hE).additive
    (homModel S ((singleBounded Z 0).obj E) (asInjective L)).obj ≅
      ((dualTensor E hE).homFunctor.mapHomologicalComplex (.up ℤ)).obj (asInjective L).obj
  tensorModel_component (E : Z.Modules) (hE : IsFiniteLocallyFree E) (r : ℤ) :
    (tensorModel E hE).hom.f r ≫ ((dualTensor E hE).objIso ((asInjective L).obj.X r)).hom =
      (S.degreeIso (shapeSingle Z E) (asInjective L).obj r).hom ≫ Pi.π _ ⟨0, r, zero_add r⟩ ≫
        H.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv (𝟙 _)
  compare_eq (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    let B := (singleBounded Z 0).obj E
    let O := (dualTensor E hE)
    letI := O.additive
    letI := O.exactLimits
    letI := O.exactColimits
    letI := A.exactPush
    let e₁ := DerivedCategory.Plus.ι.mapIso ((D.model P).app (op (pushBounded i B), I)) ≪≫
      (DerivedCategory.Plus.QCompιIso P.Modules).app (homModel S (pushBounded i B) I)
    let e₂ := DerivedCategory.Q.mapIso (G.complexIso B ≪≫
      (pushComplex i).mapIso (tensorModel E hE))
    let e₃ := ((push i).mapDerivedCategoryFactors.app _).symm ≪≫
      (pushDerived A).mapIso (O.homFunctor.mapDerivedCategoryFactors.app _).symm
    let e₄ := (((pushDerived A).commShiftIso (n : ℤ)).symm.app _) ≪≫
      (pushDerived A).mapIso ((O.homFunctor.mapDerivedCategory.commShiftIso (n : ℤ)).symm.app _)
    let e₅ := (pushDerived A).mapIso (O.homFunctor.mapDerivedCategory.mapIso shifted)
    let e₆ := (pushDerived A).mapIso (((O.homFunctor.mapDerivedCategory.commShiftIso (d : ℤ)).app _) ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso ((O.homFunctor.mapDerivedCategorySingleFunctor 0).app _ ≪≫
        (single Z).mapIso (O.objIso _ ≪≫ (O.iso _).symm)))
    let e₇ := ((pushDerived A).commShiftIso (d : ℤ)).app _ ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso (viaPushSingle A _)
    compare E hE = (shiftFunctor _ (n : ℤ)).mapIso (e₁ ≪≫ e₂ ≪≫ e₃) ≪≫
      e₄ ≪≫ e₅ ≪≫ e₆ ≪≫ e₇
  empty (h : IsEmpty Z) (E : Z.Modules) :
    IsZero (DerivedCategory.Q.obj (asInjective L).obj) ∧
    IsZero (DerivedCategory.Plus.ι.obj (rHomModel D (pushBounded i ((singleBounded Z 0).obj E)) I))

open _root_.AdvCommAlg.Koszul.SelfDuality (cochainComplex orientation)

abbrev chartAlgebraicDual {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ}
    (B : RegularChart i c) (N : P.Modules) :=
  (((tilde.functor (chartRing B)).mapHomologicalComplex (.up ℕ)).obj
    (cochainComplex Γ(N, B.U.1) B.generators)).extend ComplexShape.embeddingUpNat

abbrev conormalWedge {Z P : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i] {c : ℕ}
    (B : RegularChart i c) : Γ(exteriorPower (conormal i) c, i ⁻¹ᵁ B.U.1) :=
  exteriorProduct (conormal i) c (i ⁻¹ᵁ B.U.1) (fun j =>
    let s := B.generators.get (Fin.cast B.length_eq.symm j)
    conormalSection i B.U.1 ⟨s, B.ideal_eq ▸ Ideal.subset_span (List.get_mem _ _)⟩)

abbrev topClass {X : Scheme.{u}} {K : Complex X} (r : ℤ) (h : IsZero (K.X (r+1))) :
    K.X r ⟶ K.homology r :=
  K.liftCycles (𝟙 _) (r+1) ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk r (r+1) rfl)) (h.eq_of_tgt _ _) ≫ K.homologyπ r

abbrev topAlgebraicTerm {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ} (B : RegularChart i c)
    (N : P.Modules) : (chartAlgebraicDual B N).X (c : ℤ) ≅
      tilde ((cochainComplex Γ(N, B.U.1) B.generators).X B.generators.length) :=
  HomologicalComplex.extendXIso _ _ (show (B.generators.length : ℤ) = (c : ℤ) by rw [B.length_eq])


abbrev homologyExactIso {V W : Type*} [Category V] [Category W] [Abelian V] [Abelian W]
    (F : V ⥤ W) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex V ℤ) (r : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).homology r ≅ F.obj (K.homology r) :=
  (K.sc r).mapHomologyIso F

/-- The signed Hom model whose first input is the single complex of the pushforward unit. -/
abbrev unitSignedComplex {Z P : Scheme.{u}} (i : Z ⟶ P) {H : InternalMaps.{u}}
    (S : SignedModel H) (I : InjectiveComplex P) : Complex P :=
  totalObj S (shapeSingle P ((push i).obj (unit Z))) I.obj

/-- Identify the two presentations of the first input of the signed Hom model. -/
def unitSignedInputIso {Z P : Scheme.{u}} (i : Z ⟶ P) {H : InternalMaps.{u}}
    (S : SignedModel H) (I : InjectiveComplex P) :
    (homModel S (pushBounded i ((singleBounded Z 0).obj (unit Z))) I).obj ≅
      unitSignedComplex i S I :=
  (S.total P).mapIso
    ((Iso.op ((HomologicalComplex.singleMapHomologicalComplex (push i) (.up ℤ) 0).app
      (unit Z))).symm.prod (Iso.refl I.obj))

/-- Cohomology of the unit signed Hom model, identified by the adjunction and exact pushforward. -/
def unitSignedCohomology {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
    {H : InternalMaps.{u}} {F : ClosedHom A H} {S : SignedModel H} {D : DerivedModel H S}
    {C : SectionsComparison D} {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
    (G : HomAdjunction F C L) (r : ℤ) :
    (unitSignedComplex i S I).homology r ≅ (push i).obj ((asInjective L).obj.homology r) := by
  letI := A.exactPush
  exact HomologicalComplex.homologyMapIso ((unitSignedInputIso i S I).symm ≪≫ G.unitComplexIso) r ≪≫
    homologyExactIso (push i) (asInjective L).obj r

set_option maxHeartbeats 650000 in
/-- The algebraic signed top term evaluated as a homomorphism on the chart. -/
abbrev ChartAlgebraicEvaluation {Z P T : Scheme.{u}} {i : Z ⟶ P}
    {p : P ⟶ T} {c n : ℕ} (B : RegularChart i c)
    {H : InternalMaps.{u}} {S : SignedModel H}
    (algebraicModel : chartAlgebraicDual B (ωP p n) ≅ chartDual S B (ωP p n))
    (liftCoefficient : tilde (sectionModule (ωP p n) B.U.1) ≅
      (chartRestriction B).obj (ωP p n))
    (dualTerm : (chartDual S B (ωP p n)).X (c : ℤ) ≅
      internalHom (tilde ((listComplex B.generators).X B.generators.length))
        ((chartRestriction B).obj (ωP p n))) : Prop :=
    ∀ (f : (_root_.AdvCommAlg.Koszul.SelfDuality.determinantLine B.generators) →ₗ[chartRing B]
        Γ(ωP p n, B.U.1)),
    ∃ g : HomOn (tilde ((listComplex B.generators).X B.generators.length))
        ((chartRestriction B).obj (ωP p n)) ⊤,
      ((topAlgebraicTerm B (ωP p n)).inv ≫ algebraicModel.hom.f (c : ℤ) ≫ dualTerm.hom).app ⊤
        (tilde.toOpen _ ⊤ f) = (homToSheaf _ _).app (op ⊤) g ∧
      ∀ v : (listComplex B.generators).X B.generators.length,
        g.val.apply (Over.mk (𝟙 (⊤ : (chartScheme B).Opens))) (tilde.toOpen _ ⊤ v) =
          liftCoefficient.hom.app ⊤ (tilde.toOpen _ ⊤ (f v))

set_option maxHeartbeats 650000 in
/-- The chart comparison expressed using the two signed roof maps. -/
abbrev ChartCohomologyFormula {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ}
    (B : RegularChart i c) {A : ClosedAdjunction i} {H : InternalMaps.{u}}
    {F : ClosedHom A H} {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I} (G : HomAdjunction F C L)
    {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj} (chart : ChartComparison B S ρ)
    (restrictTotalIso : (restrictComplex B).obj (unitSignedComplex i S I) ≅
      totalObj S ((restrictComplex B).obj (shapeSingle P ((push i).obj (unit Z))))
        ((restrictComplex B).obj I.obj))
    (restrictionLimits : PreservesFiniteLimits (chartRestriction B))
    (restrictionColimits : PreservesFiniteColimits (chartRestriction B))
    (r : ℤ) (cohomologyComparison : (chartDual S B N).homology r ≅
      (chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology r))) : Prop :=
    letI := restrictionLimits
    letI := restrictionColimits
    letI := chart.compareFirst
    letI := chart.compareSecond
    let first := restrictTotalIso.hom ≫ totalMap S chart.augmentation (𝟙 _)
    letI : QuasiIso first := by dsimp only [first]; infer_instance
    cohomologyComparison.hom =
      HomologicalComplex.homologyMap
        (totalMap S (𝟙 _) chart.localCoefficients) r ≫
      (asIso (HomologicalComplex.homologyMap first r)).inv ≫
      (homologyExactIso (chartRestriction B) (unitSignedComplex i S I) r).hom ≫
        (chartRestriction B).map (unitSignedCohomology G r).hom

set_option maxHeartbeats 650000 in
/-- Compare the signed top quotient with the dual of the ordered conormal wedge. -/
abbrev ChartQuotientEvaluation {Z P T : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    {p : P ⟶ T} {c n : ℕ} (B : RegularChart i c)
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {S : SignedModel H}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
    (algebraicModel : chartAlgebraicDual B (ωP p n) ≅ chartDual S B (ωP p n))
    (topZero : IsZero ((chartAlgebraicDual B (ωP p n)).X ((c : ℤ)+1)))
    (closedWedgeDual : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1))
    (cohomologyComparison : (chartDual S B (ωP p n)).homology (c : ℤ) ≅
      (chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology (c : ℤ))))
    (e : (asInjective L).obj.homology (c : ℤ) ≅ determinantLine i p n c) : Prop :=
    ∀ (f : (_root_.AdvCommAlg.Koszul.SelfDuality.determinantLine B.generators) →ₗ[chartRing B]
        Γ(ωP p n, B.U.1)),
    (chartSections B.U ((push i).obj (determinantLine i p n c))).hom
      (((topAlgebraicTerm B (ωP p n)).inv ≫ topClass (c : ℤ) topZero ≫
          (HomologicalComplex.homologyMapIso algebraicModel (c : ℤ)).hom ≫
          cohomologyComparison.hom ≫ (chartRestriction B).map ((push i).map e.hom)).app ⊤
        (tilde.toOpen _ ⊤ f)) =
      tensorSection ((Scheme.Modules.pullback i).obj (ωP p n))
        (dual (exteriorPower (conormal i) c)) (i ⁻¹ᵁ B.U.1)
        (pullSection i (ωP p n) B.U.1 (f ((orientation B.generators).symm 1)))
        ((homToSheaf _ _).app (op (i ⁻¹ᵁ B.U.1)) closedWedgeDual)

set_option maxHeartbeats 1400000 in
/-- An equality of two presentations of the same derived local comparison,
normalized using the dual of the ordered wedge of the regular generators. -/
structure ChartPurity {Z P : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    {T : Scheme.{u}} {p : P ⟶ T} {c n : ℕ} (B : RegularChart i c)
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} (F : ClosedHom A H)
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I} (G : HomAdjunction F C L)
    (ρ : shapeSingle P (ωP p n) ⟶ I.obj)
    (e : (asInjective L).obj.homology (c : ℤ) ≅ determinantLine i p n c) where
  chart : ChartComparison B S ρ
  algebraicModel : chartAlgebraicDual B (ωP p n) ≅ chartDual S B (ωP p n)
  liftCoefficient : tilde (sectionModule (ωP p n) B.U.1) ≅
    (chartRestriction B).obj (ωP p n)
  coefficient_formula (t : Γ(ωP p n, B.U.1)) :
    (chartSections B.U (ωP p n)).hom
      (liftCoefficient.hom.app ⊤ (tilde.toOpen (sectionModule (ωP p n) B.U.1) ⊤ t)) = t
  dualTerm :
    (chartDual S B (ωP p n)).X (c : ℤ) ≅
      internalHom (tilde ((listComplex B.generators).X B.generators.length))
        ((chartRestriction B).obj (ωP p n))
  dualTerm_eq :
    let k := chartKoszul B
    let m := (chartRestriction B).obj (ωP p n)
    let n₀ := shapeSingle (chartScheme B) m
    let t : CochainComplex.HomComplex.Triplet (c : ℤ) := ⟨-(c : ℤ), 0, by omega⟩
    let a : k.X t.p ≅ tilde ((listComplex B.generators).X B.generators.length) :=
      HomologicalComplex.extendXIso _ _
        (show -(B.generators.length : ℤ) = -(c : ℤ) by rw [B.length_eq])
    let b := HomologicalComplex.singleObjXSelf (.up ℤ) 0 m
    let π := (S.degreeIso k n₀ (c : ℤ)).hom ≫ Pi.π
      (fun v : CochainComplex.HomComplex.Triplet (c : ℤ) =>
        internalHom (k.X v.p) (n₀.X v.q)) t
    dualTerm.hom = π ≫ H.map a.inv b.hom
  algebraic_formula :
    ChartAlgebraicEvaluation (p := p) (n := n) (S := S) B algebraicModel liftCoefficient dualTerm
  topZero : IsZero ((chartAlgebraicDual B (ωP p n)).X ((c : ℤ)+1))
  closedWedgeDual : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1)
  closedWedgeDual_value :
    closedWedgeDual.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) (conormalWedge B) =
      (1 : Γ(Z, i ⁻¹ᵁ B.U.1))
  restrictTotalIso : (restrictComplex B).obj (unitSignedComplex i S I) ≅
    totalObj S ((restrictComplex B).obj (shapeSingle P ((push i).obj (unit Z))))
      ((restrictComplex B).obj I.obj)
  restrictTotalFormula :
    SignedHomOpenRestrictionComposition.SectionFormula S B.U.2.fromSpec
      (shapeSingle P ((push i).obj (unit Z))) I.obj restrictTotalIso.hom
  restrictionLimits : PreservesFiniteLimits (chartRestriction B)
  restrictionColimits : PreservesFiniteColimits (chartRestriction B)
  cohomologyComparison : (chartDual S B (ωP p n)).homology (c : ℤ) ≅
    (chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology (c : ℤ)))
  cohomologyComparison_eq :
    ChartCohomologyFormula B G (ρ := ρ) chart restrictTotalIso restrictionLimits
      restrictionColimits (c : ℤ) cohomologyComparison
  quotient_formula :
    ChartQuotientEvaluation (p := p) (n := n) (S := S) (L := L) B algebraicModel topZero
      closedWedgeDual cohomologyComparison e

/-- Changing a regular presentation changes the top dual component by the
determinant of the generator map in the ordered bases. -/
def generatorDeterminantType : Prop :=
  ∀ {R : Type u} [CommRing R] (x y : List R) (h : x.length = y.length)
    (a : (Fin x.length → R) →ₗ[R] (Fin y.length → R)),
    (listForm y).comp a = listForm x →
    ∀ (M : Type u) [AddCommGroup M] [Module R M]
      (v : (_root_.AdvCommAlg.Koszul.SelfDuality.determinantLine y) →ₗ[R] M),
      let C : Matrix (Fin x.length) (Fin x.length) R :=
        fun r s => a (Pi.single s 1) (Fin.cast h r)
      v (exteriorPower.map x.length a ((orientation x).symm 1) |> fun w =>
        (LinearEquiv.ofEq (⋀[R]^x.length (Fin y.length → R)) _ (congrArg
          (fun q => ⋀[R]^q (Fin y.length → R)) h)) w) =
        C.det • v ((orientation y).symm 1)

/-- The regular case keeps the global conormal determinant and its
identification with the top form. Every local quotient formula uses the
restriction of that same global comparison. -/
structure RegularPurity {Z P T : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    {p : P ⟶ T} {A : ClosedAdjunction i} {H : InternalMaps.{u}} (F : ClosedHom A H)
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
    (G : HomAdjunction F C L) (n d : ℕ) (ρ : shapeSingle P (ωP p n) ⟶ I.obj) where
  dim_le : d ≤ n
  covers (z : Z) : ∃ B : RegularChart i (n-d), i z ∈ B.U.1
  vanish (r : ℤ) (hr : r ≠ ((n-d : ℕ) : ℤ)) : IsZero ((asInjective L).obj.homology r)
  quotientIso : (asInjective L).obj.homology ((n-d : ℕ) : ℤ) ≅ determinantLine i p n (n-d)
  localModel (B : RegularChart i (n-d)) : Nonempty (ChartPurity B F G ρ quotientIso)
  conormalExact : ConormalSequence i p
  conormalAdjunction : DeterminantComparison i p conormalExact n d
  dualExterior : dual (exteriorPower (conormal i) (n-d)) ≅
    exteriorPower (dual (conormal i)) (n-d)
  dualExterior_value (U : Z.Opens) (s : Fin (n-d) → Γ(conormal i, U))
      (a : Fin (n-d) → HomOn (conormal i) (unit Z) U) :
    ∃ b : HomOn (exteriorPower (conormal i) (n-d)) (unit Z) U,
      dualExterior.inv.app U (exteriorProduct (dual (conormal i)) (n-d) U
          (fun j => (homToSheaf _ _).app (op U) (a j))) =
        (homToSheaf _ _).app (op U) b ∧
      b.val.apply (Over.mk (𝟙 U)) (exteriorProduct (conormal i) (n-d) U s) =
        (show Matrix (Fin (n-d)) (Fin (n-d)) Γ(Z, U) from
          fun j k => (a j).val.apply (Over.mk (𝟙 U)) (s k)).det
  topForm : determinantLine i p n (n-d) ≅ ωZ i p d
  topForm_section (U : Z.Opens)
      (s : Γ((Scheme.Modules.pullback i).obj (ωP p n), U))
      (a : Γ(dual (exteriorPower (conormal i) (n-d)), U)) :
    topForm.hom.app U (tensorSection _ _ U s a) =
      conormalAdjunction.cancelConormal.hom.app U
        (tensorSection _ _ U (conormalAdjunction.pullbackForms.hom.app U s)
          (dualExterior.hom.app U a))

abbrev singleIn {X : Scheme.{u}} (r : ℤ) := DerivedCategory.singleFunctor X.Modules r

abbrev concentratedShift {X : Scheme.{u}} {n d : ℕ} (h : d ≤ n) (M : X.Modules) :
    ((singleIn (X := X) ((n-d : ℕ) : ℤ)).obj M)⟦(n : ℤ)⟧ ≅
      ((single X).obj M)⟦(d : ℤ)⟧ :=
  (shiftFunctor _ (n : ℤ)).mapIso
      (((DerivedCategory.singleFunctors X.Modules).shiftIso (-((n-d : ℕ) : ℤ)) ((n-d : ℕ) : ℤ)
        0 (by omega)).symm.app M) ≪≫
    (shiftFunctorAdd' _ (-((n-d : ℕ) : ℤ)) (n : ℤ) (d : ℤ) (by omega)).symm.app _

/-- A comparison with the single cohomology sheaf is normalized by the
selected isomorphism on that cohomology. -/
def RealizesHomology {X : Scheme.{u}} {K : Complex X} {M : X.Modules} {r : ℤ}
    (a : K.homology r ≅ M) (e : DerivedCategory.Q.obj K ≅ (singleIn (X := X) r).obj M) : Prop :=
  (DerivedCategory.homologyFunctor _ r).map e.hom ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules r).hom.app M =
    (DerivedCategory.homologyFunctorFactors _ r).hom.app K ≫ a.hom

/-- The chosen comparison in the nonempty case is the truncation comparison
with the canonical Koszul and conormal identification on cohomology. -/
def dualizingComparisonType : Prop :=
  ∀ (k : Type u) [Field k] (n d : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)], PureDimension Z d →
    let p := (projective k n).hom
    ∀ {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
      {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
      {I : InjectiveComplex _} {L : InjectiveAdjunction A I}
      (G : HomAdjunction F C L)
      (ρ : shapeSingle _ (ωP p n) ⟶ I.obj), QuasiIso ρ →
      ∃ K : DualizingComparison (p := p) F G n d,
        ∀ (_ : Nonempty Z), ∃ R : RegularPurity (p := p) F G n d ρ,
          ∃ e : DerivedCategory.Q.obj (asInjective L).obj ≅
              (singleIn (X := Z) ((n-d : ℕ) : ℤ)).obj (ωZ i p d),
            RealizesHomology (R.quotientIso ≪≫ R.topForm) e ∧
            K.shifted = (shiftFunctor _ (n : ℤ)).mapIso e ≪≫
              concentratedShift R.dim_le (ωZ i p d)

end

end Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
