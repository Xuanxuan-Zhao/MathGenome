import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AssociatedAffineSheaves
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Algebra.Homology.ShortComplex.Exact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PrimeSpectrum (basicOpen)
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.AffineModuleOperations

noncomputable section

open AssociatedAffineSheaves (moduleFunctor moduleBaseChangeIsoType)

abbrev QC (A : CommRingCat.{u}) :=
  (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).FullSubcategory

abbrev inclusion (A : CommRingCat.{u}) : QC A ⥤ (Spec A).Modules :=
  (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).ι

def affineEquivalenceType := ∀ A : CommRingCat.{u}, ModuleCat.{u} A ≌ QC A

def affineEquivalence : affineEquivalenceType.{u} :=
  fun _ => tildeEquiv

/-- Exactness of tilde, global sections, and the inclusion in all sheaves. -/
def affine_exact : Prop :=
  ∀ A : CommRingCat.{u},
    (affineEquivalence A).functor ⋙ inclusion A = moduleFunctor A ∧
    (affineEquivalence A).inverse = inclusion A ⋙ moduleSpecΓFunctor ∧
    PreservesFiniteLimits (affineEquivalence A).functor ∧
    PreservesFiniteColimits (affineEquivalence A).functor ∧
    PreservesFiniteLimits (affineEquivalence A).inverse ∧
    PreservesFiniteColimits (affineEquivalence A).inverse ∧
    PreservesFiniteLimits (inclusion A) ∧
    PreservesFiniteColimits (inclusion A)

instance inclusionAdditive (A : CommRingCat.{u}) : (inclusion A).Additive where
  map_add := rfl

def exact_sequences : Prop :=
  ∀ (A : CommRingCat.{u}) (C : ShortComplex (QC A)),
    C.Exact ↔ (C.map (inclusion A)).Exact

/-- The global sections comparison is induced by preimage of opens and restriction
of the scalar action along the given ring homomorphism. -/
def pushforwardSectionsIso {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := A) ≅
      moduleSpecΓFunctor (R := B) ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤))

def pushforwardIsoType :=
  ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B),
    moduleFunctor B ⋙ Scheme.Modules.pushforward (Spec.map φ) ≅
      ModuleCat.restrictScalars φ.hom ⋙ moduleFunctor A

def PullbackComparisonType {A B : CommRingCat.{u}} (φ : A ⟶ B) :=
  moduleFunctor A ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
    ModuleCat.extendScalars φ.hom ⋙ moduleFunctor B

def PushforwardComparisonType {A B : CommRingCat.{u}} (φ : A ⟶ B) :=
  moduleFunctor B ⋙ Scheme.Modules.pushforward (Spec.map φ) ≅
    ModuleCat.restrictScalars φ.hom ⋙ moduleFunctor A

/-- The two adjunctions induce the same hom correspondence using tilde and the
canonical sections identification. -/
def IsPullbackAdjunctionComparison {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (e : PullbackComparisonType φ) : Prop :=
    ∀ (M : ModuleCat.{u} A) (N : (Spec B).Modules)
      (k : ((ModuleCat.extendScalars φ.hom ⋙ moduleFunctor B).obj M) ⟶ N),
      (tilde.adjunction (R := A)).homEquiv _ _
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _
            (e.hom.app M ≫ k)) ≫ (pushforwardSectionsIso φ).hom.app N =
        (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
          ((tilde.adjunction (R := B)).homEquiv _ _ k)

def IsPushforwardSectionsComparison {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (p : PushforwardComparisonType φ) : Prop :=
    ∀ N : ModuleCat.{u} B,
      (tilde.adjunction (R := A)).homEquiv _ _ (p.inv.app N) ≫
        (pushforwardSectionsIso φ).hom.app ((moduleFunctor B).obj N) =
      (ModuleCat.restrictScalars φ.hom).map (tilde.isoTop N).hom

def affine_adjoint_formulas : Prop :=
  ∃ e : moduleBaseChangeIsoType.{u}, ∃ p : pushforwardIsoType.{u},
    (∀ (A B : CommRingCat.{u}) (φ : A ⟶ B), IsPullbackAdjunctionComparison φ (e A B φ)) ∧
    (∀ (A B : CommRingCat.{u}) (φ : A ⟶ B), IsPushforwardSectionsComparison φ (p φ))

/-- Natural comparisons in the full categories of quasi-coherent modules. -/
def quasiCoherent_formulas : Prop :=
  ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B),
    ∃ (hL : ∀ F : QC A, ((Scheme.Modules.pullback (Spec.map φ)).obj F.obj).IsQuasicoherent)
      (hR : ∀ F : QC B, ((Scheme.Modules.pushforward (Spec.map φ)).obj F.obj).IsQuasicoherent),
      Nonempty ((affineEquivalence A).functor ⋙
        ObjectProperty.lift (SheafOfModules.isQuasicoherent (Spec B).ringCatSheaf)
          (inclusion A ⋙ Scheme.Modules.pullback (Spec.map φ)) hL ≅
        ModuleCat.extendScalars φ.hom ⋙ (affineEquivalence B).functor) ∧
      Nonempty ((affineEquivalence B).functor ⋙
        ObjectProperty.lift (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf)
          (inclusion B ⋙ Scheme.Modules.pushforward (Spec.map φ)) hR ≅
        ModuleCat.restrictScalars φ.hom ⋙ (affineEquivalence A).functor)

/-- Restriction to an affine chart in its canonical spectrum coordinates. -/
abbrev chart {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :=
  Scheme.Modules.restrictFunctor hU.fromSpec

/-- Evaluation as a module over the ring of sections of the same open. -/
abbrev sectionsOn (X : Scheme.{u}) (U : X.Opens) : X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op U)

def chart_sections : Prop :=
  ∀ {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U),
    ∃ e : chart hU ⋙ moduleSpecΓFunctor ≅ sectionsOn X U,
      ∀ (F : X.Modules) (s : Γ(F.restrict hU.fromSpec, ⊤)),
        e.hom.app F s =
          F.presheaf.map
            (eqToHom (hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec).symm).op
            ((F.restrictAppIso hU.fromSpec ⊤).hom s)

/-- Restriction of the actual pullback and pushforward to an affine target chart
and its full inverse image. The pushforward comparison is the identity on sections
after identifying the two descriptions of the inverse-image open. -/
def affine_chart_comparison : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] {U : Y.Opens} (hU : IsAffineOpen U),
    let hV := hU.preimage f
    let g := Spec.map (f.app U)
    ∃ H : IsPullback g hV.fromSpec hU.fromSpec f,
      Nonempty (Scheme.Modules.pullback f ⋙ chart hV ≅
        chart hU ⋙ Scheme.Modules.pullback g) ∧
      ∃ p : Scheme.Modules.pushforward f ⋙ chart hU ≅
          chart hV ⋙ Scheme.Modules.pushforward g,
        ∀ (F : X.Modules) (W : (Spec Γ(Y, U)).Opens),
          (p.hom.app F).app W = F.presheaf.map
            (eqToHom (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W)).op

abbrev qcInclusion (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ⥤ X.Modules :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

/-- A linear map and the map it induces between its localizations. -/
def IsLocalizedSquare {A : CommRingCat.{u}} {M N M' N' : ModuleCat.{u} A}
    (a : A) (m : M ⟶ M') (n : N ⟶ N') (k : M ⟶ N) (k' : M' ⟶ N') : Prop :=
  IsLocalizedModule (.powers a) m.hom ∧ IsLocalizedModule (.powers a) n.hom ∧
    m ≫ k' = k ≫ n ∧ ∀ v : M' ⟶ N', m ≫ v = k ≫ n → v = k'

/-- A comparison is obtained on every principal open by localizing its global map
along the actual restriction maps. -/
def IsPrincipalLocalizationComparison {A : CommRingCat.{u}} {F G : (Spec A).Modules}
    (k : F ⟶ G) : Prop :=
  ∀ a : A,
    let U : (Spec A).Opens := basicOpen a
    let r : op (⊤ : (Spec A).Opens) ⟶ op U := U.leTop.op
    let m := (modulesSpecToSheaf.obj F).presheaf.map r
    let n := (modulesSpecToSheaf.obj G).presheaf.map r
    let T := (modulesSpecToSheaf.map k).hom
    IsLocalizedSquare a m n (T.app (op ⊤)) (T.app (op U))

/-- The chart formulas use the sections modules of the original opens.
On principal refinements each component is the localization of its global map. -/
def affine_chart_formulas : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] {U : Y.Opens} (hU : IsAffineOpen U),
    (∃ e : qcInclusion Y ⋙ (Scheme.Modules.pullback f ⋙ chart (hU.preimage f)) ≅
        (qcInclusion Y ⋙ sectionsOn Y U) ⋙
          (ModuleCat.extendScalars (f.app U).hom ⋙ moduleFunctor _),
      ∀ F, IsPrincipalLocalizationComparison (e.hom.app F)) ∧
    (∃ p : qcInclusion X ⋙ (Scheme.Modules.pushforward f ⋙ chart hU) ≅
        (qcInclusion X ⋙ sectionsOn X (f ⁻¹ᵁ U)) ⋙
          (ModuleCat.restrictScalars (f.app U).hom ⋙ moduleFunctor _),
      ∀ F, IsPrincipalLocalizationComparison (p.hom.app F))

/-- The comparisons restrict by localization, and direct image uses preimage on
principal opens and on their restriction maps. -/
def principal_open_formulas : Prop :=
  ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B),
    (∀ a : A, (Opens.map (Spec.map φ).base).obj (basicOpen a) = basicOpen (φ a)) ∧
    (∃ e : PullbackComparisonType φ, IsPullbackAdjunctionComparison φ e ∧
      ∀ M : ModuleCat.{u} A, IsPrincipalLocalizationComparison (e.hom.app M)) ∧
    (∃ p : PushforwardComparisonType φ, IsPushforwardSectionsComparison φ p ∧
      ∀ N : ModuleCat.{u} B, IsPrincipalLocalizationComparison (p.hom.app N)) ∧
    (∀ (F : (Spec B).Modules) {U V : (Spec A).Opens} (i : U ⟶ V),
      ((Scheme.Modules.pushforward (Spec.map φ)).obj F).presheaf.map i.op =
        F.presheaf.map ((Opens.map (Spec.map φ).base).map i).op)

/-- The map on rings over a principal refinement of any affine target chart
is the localization of the map on chart rings. -/
def principal_chart_ring_map : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] {U : Y.Opens}
    (hU : IsAffineOpen U) (a : Γ(Y, U)),
    letI := hU.isLocalization_basicOpen a
    letI := (hU.preimage f).isLocalization_basicOpen (f.app U a)
    f.app (Y.basicOpen a) =
      CommRingCat.ofHom (IsLocalization.Away.map Γ(Y, Y.basicOpen a)
        Γ(X, X.basicOpen (f.app U a)) (f.app U).hom a) ≫
        X.presheaf.map (eqToHom (Scheme.preimage_basicOpen f a)).op

end

end Specs.SchemeFoundations.AffineModuleOperations
