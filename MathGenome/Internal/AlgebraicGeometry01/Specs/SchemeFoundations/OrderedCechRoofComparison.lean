import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.OrderedCechSource
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteLocallyFreeDualTensor
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.OrderedCechSource
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open _root_.SchemeFoundations.LineBundleSpecs
open _root_.SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.OrderedCechRoofComparison

attribute [local instance] HasDerivedCategory.standard

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]

abbrev Cech (p : X ⟶ Spec A) (U : J → X.Opens) (F : X.Modules) :=
  (orderedCechValue p U).obj F

abbrev inDerived (M : X.Modules) := DerivedCategory.Q.obj (single M)

/-- Local maps associated to the sections of a coefficient sheaf. In the two
applications they are the inverse of the internal Hom sheafification map, and
the identification of sections with maps from the structure sheaf. -/
structure LocalCoefficients (M N F : X.Modules) where
  toLocal (V : X.Opens) : Γ(F, V) ≃ₗ[Γ(X, V)] HomOn M N V
  naturality {V W : X.Opens} (i : W ⟶ V) (x : Γ(F, V)) :
    toLocal W (F.presheaf.map i.op x) = (toLocal V x).restrict i

def IsInternalHomCoefficients {M N : X.Modules}
    (L : LocalCoefficients M N (internalHom M N)) : Prop :=
  ∀ (V : X.Opens) (g : HomOn M N V),
    L.toLocal V ((homToSheaf M N).app (op V) g) = g

def IsUnitCoefficients {F : X.Modules} (L : LocalCoefficients (unit X) F F) : Prop :=
  ∀ (V : X.Opens) (x : Γ(F, V)),
    (L.toLocal V x).val.apply (Over.mk (𝟙 V)) (1 : Γ(X, V)) = x

def roofSign (n : ℕ) : ℤ := (-1) ^ (n * (n + 1) / 2)

/-- The localized class of the roof using the canonical commutation of
localization with cochain shift. -/
def roof {U : J → X.Opens} {M N : X.Modules} (K : CechSource U M) (n : ℕ)
    (f : K.chain.extend ComplexShape.embeddingDownNat ⟶ (single N)⟦(n : ℤ)⟧) :
    inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧ :=
  letI := (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules K.augment).2 K.quasiIso
  inv (DerivedCategory.Q.map K.augment) ≫ DerivedCategory.Q.map f ≫
    (DerivedCategory.Q.commShiftIso (n : ℤ)).hom.app (single N)

def roofComponent {U : J → X.Opens} {M N : X.Modules} (K : CechSource U M) (n : ℕ)
    (f : K.chain.extend ComplexShape.embeddingDownNat ⟶ (single N)⟦(n : ℤ)⟧) :
    K.chain.X n ⟶ N :=
  (K.chain.extendXIso ComplexShape.embeddingDownNat (by simp :
    ComplexShape.embeddingDownNat.f n = -(n : ℤ))).inv ≫
    f.f (-(n : ℤ)) ≫ ((single N).shiftFunctorObjXIso n (-(n : ℤ)) 0 (by simp)).hom ≫
    (singleObjXSelf (.up ℤ) 0 N).hom

/-- The isomorphism with shifted morphisms is normalized on every cocycle.
The sign converts the alternating boundary to the signed Hom differential. -/
def IsClassComparison (p : X ⟶ Spec A) (U : J → X.Opens) {M N F : X.Modules}
    (L : LocalCoefficients M N F)
    (e : ∀ n : ℕ, (Cech p U F).homology n ≃+
      (inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧)) : Prop :=
  ∀ (K : CechSource U M) (n : ℕ) (z : (Cech p U F).cycles n),
    ∃ f : K.chain.extend ComplexShape.embeddingDownNat ⟶ (single N)⟦(n : ℤ)⟧,
      (∀ t : Fin (n + 1) ↪o J, K.localize n N (roofComponent K n f) t =
        roofSign n • L.toLocal (tupleOpen U t) (((Cech p U F).iCycles n z) t)) ∧
      e n ((Cech p U F).homologyπ n z) = roof K n f

/-- An injective resolution obtained by applying an exact functor that preserves injectives. -/
def mapResolution (T : X.Modules ⥤ X.Modules) [T.Additive] [T.PreservesHomology]
    [T.PreservesInjectiveObjects] {N : X.Modules} (I : InjectiveResolution N) :
    InjectiveResolution (T.obj N) where
  cocomplex := (T.mapHomologicalComplex _).obj I.cocomplex
  injective n := Functor.PreservesInjectiveObjects.injective_obj (I.injective n)
  ι := (singleMapHomologicalComplex T (.up ℕ) 0).inv.app N ≫
    (T.mapHomologicalComplex _).map I.ι

abbrev resolutionInt {N : X.Modules} (I : InjectiveResolution N) : CochainComplex X.Modules ℤ :=
  I.cocomplex.extend intEmbedding

def resolutionAugment {N : X.Modules} (I : InjectiveResolution N) :
    single N ⟶ resolutionInt I :=
  (extendSingleIso intEmbedding N 0 0 (by simp [intEmbedding])).inv ≫
    extendMap I.ι intEmbedding

abbrev sectionComplex (p : X ⟶ Spec A) {F : X.Modules} (B : InjectiveResolution F) :=
  ((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).obj B.cocomplex

abbrev CoverComparison (p : X ⟶ Spec A) (U : J → X.Opens) :=
  ∀ (F : X.Modules), F.IsQuasicoherent → ∀ n : ℕ,
    (baseCohomologyValue p ⊤ n).obj F ≅ (Cech p U F).homology n

/-- Agreement after COH03 with the map defined by global sections in the target
resolution. The restriction at the top open identifies the component in
degree zero of the numerator from the single complex. -/
def IsCanonicalComparison (p : X ⟶ Spec A) (U : J → X.Opens) {M N F : X.Modules}
    (I : InjectiveResolution N) (B : InjectiveResolution F)
    (L : ∀ n : ℕ, LocalCoefficients M (I.cocomplex.X n) (B.cocomplex.X n))
    (e : ∀ n : ℕ, (baseCohomologyValue p ⊤ n).obj F ≅ (Cech p U F).homology n)
    (c : ∀ n : ℕ, (Cech p U F).homology n ≃+
      (inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧)) : Prop :=
  ∀ (n : ℕ) (z : (sectionComplex p B).cycles n),
    ∃ f : single M ⟶ (resolutionInt I)⟦(n : ℤ)⟧,
      restrictMap ((singleObjXSelf (.up ℤ) 0 M).inv ≫ f.f 0 ≫
        ((resolutionInt I).shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) (zero_add _).symm).hom ≫
        (I.cocomplex.extendXIso intEmbedding (show intEmbedding.f n = (n : ℤ) by simp [intEmbedding])).hom) ⊤ =
        (L n).toLocal ⊤ ((sectionComplex p B).iCycles n z) ∧
      (c n ((e n).hom
        ((sectionCohomologyIso p n).hom.app F
          ((InjectiveResolution.isoRightDerivedObj (C := (Over.mk p).left.Modules) B (sectionsFunctor (Over.mk p)) n).inv
            ((sectionComplex p B).homologyπ n z))))) ≫
        (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map (resolutionAugment I)) =
      DerivedCategory.Q.map f ≫ (DerivedCategory.Q.commShiftIso (n : ℤ)).hom.app (resolutionInt I)

/-- The normalization and the canonical comparison for both coefficient models,
with the same cohomology comparison as the two COH03 resolution augmentations. -/
def orderedRoofComparisonType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) [IsSeparated p]
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens),
    (⨆ i, U i) = ⊤ → (∀ i, IsAffineOpen (U i)) →
    ∃ (e : CoverComparison p U)
      (L : ∀ (M N : X.Modules), LocalCoefficients M N (internalHom M N))
      (S : ∀ (N : X.Modules), LocalCoefficients (unit X) N N)
      (c : ∀ (M N : X.Modules), IsFiniteLocallyFree M → N.IsQuasicoherent →
        ∀ n : ℕ, (Cech p U (internalHom M N)).homology n ≃+
          (inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧))
      (s : ∀ (N : X.Modules), N.IsQuasicoherent →
        ∀ n : ℕ, (Cech p U N).homology n ≃+
          (inDerived (unit X) ⟶ (inDerived N)⟦(n : ℤ)⟧)),
      (∀ {F G : X.Modules} (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent)
        (f : F ⟶ G) (n : ℕ),
        (baseCohomologyValue p ⊤ n).map f ≫ (e G hG n).hom =
          (e F hF n).hom ≫ homologyMap ((orderedCechValue p U).map f) n) ∧
      (∀ (F : X.Modules) (hF : F.IsQuasicoherent) (B : InjectiveResolution F),
        IsResolutionComparison p U B (e F hF)) ∧
      (∀ (M N : X.Modules), IsInternalHomCoefficients (L M N)) ∧
      (∀ (N : X.Modules), IsUnitCoefficients (S N)) ∧
      (∀ (M N : X.Modules) (hM : IsFiniteLocallyFree M) (hN : N.IsQuasicoherent),
        IsClassComparison p U (L M N) (c M N hM hN) ∧
        ∃ hF : (internalHom M N).IsQuasicoherent,
          ∃ hA : (internalHomFunctor M).Additive,
            letI := hA
            ∃ hH : (internalHomFunctor M).PreservesHomology,
            letI := hH
            ∃ hI : (internalHomFunctor M).PreservesInjectiveObjects,
            letI := hI
            ∀ I : InjectiveResolution N,
              IsCanonicalComparison p U I (mapResolution (internalHomFunctor M) I)
                (fun n ↦ L M (I.cocomplex.X n)) (e _ hF) (c M N hM hN)) ∧
      (∀ (N : X.Modules) (hN : N.IsQuasicoherent),
        IsClassComparison p U (S N) (s N hN) ∧
        ∀ I : InjectiveResolution N,
          IsCanonicalComparison p U I I (fun n ↦ S (I.cocomplex.X n)) (e N hN) (s N hN)) ∧
      (∀ {M M' N N' : X.Modules} (f : M' ⟶ M) (g : N ⟶ N')
        (hM : IsFiniteLocallyFree M) (hM' : IsFiniteLocallyFree M')
        (hN : N.IsQuasicoherent) (hN' : N'.IsQuasicoherent)
        (n : ℕ) (x : (Cech p U (internalHom M N)).homology n),
        c M' N' hM' hN' n (homologyMap ((orderedCechValue p U).map (mapInternalHom f g)) n x) =
          DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map f) ≫
          c M N hM hN n x ≫
          (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map g))) ∧
      (∀ {N N' : X.Modules} (g : N ⟶ N') (hN : N.IsQuasicoherent) (hN' : N'.IsQuasicoherent)
        (n : ℕ) (x : (Cech p U N).homology n),
        s N' hN' n (homologyMap ((orderedCechValue p U).map g) n x) =
          s N hN n x ≫
          (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map g)))

end Specs.SchemeFoundations.OrderedCechRoofComparison
