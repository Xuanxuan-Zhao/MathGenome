import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularKoszulResolution
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalAffineSections
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHom
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
open _root_.AdvCommAlg.Koszul
open _root_.AdvCommAlg.Koszul.SelfDuality
open _root_.SchemeFoundations.LineBundleSpecs
  (unit internalHom homToSheaf HomOn IsFiniteLocallyFree)
open Specs.SchemeFoundations.ConormalAffineSections (sectionModule chartSections)
open Specs.SchemeFoundations.DerivedSheafHom
open CochainComplex.HomComplex (Triplet)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

universe u

namespace Specs.SchemeFoundations.AffineRegularImmersionKoszulModel

/-- An ordered regular generating list of the defining ideal on the given affine open. -/
structure Presentation {Z X : Scheme.{u}} (i : Z ⟶ X) (U : X.affineOpens) where
  generators : List Γ(X, U.1)
  ideal_eq : Ideal.ofList generators = RingHom.ker (i.app U.1).hom
  regular : RingTheory.Sequence.IsRegular Γ(X, U.1) generators

variable {Z X : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens}

abbrev A (U : X.affineOpens) := Γ(X, U.1)
abbrev chart (U : X.affineOpens) := Spec (A U)
abbrev restrict (U : X.affineOpens) := Scheme.Modules.restrictFunctor U.2.fromSpec
abbrev closedUnit (i : Z ⟶ X) := (Scheme.Modules.pushforward i).obj (unit Z)
abbrev singleZero {Y : Scheme.{u}} (M : Y.Modules) :=
  (HomologicalComplex.single Y.Modules (.up ℤ) 0).obj M
abbrev restrictComplex (U : X.affineOpens) := (restrict U).mapHomologicalComplex (.up ℤ)

abbrev koszul (B : Presentation i U) : Complex (chart U) :=
  (((tilde.functor (A U)).mapHomologicalComplex (.down ℕ)).obj
    (listComplex B.generators)).extend ComplexShape.embeddingDownNat

abbrev algebraicDual (B : Presentation i U) (N : X.Modules) : Complex (chart U) :=
  (((tilde.functor (A U)).mapHomologicalComplex (.up ℕ)).obj
    (cochainComplex Γ(N, U.1) B.generators)).extend ComplexShape.embeddingUpNat

abbrev signedDual {H : InternalMaps.{u}} (S : SignedModel H)
    (B : Presentation i U) (N : X.Modules) : Complex (chart U) :=
  totalObj S (koszul B) (singleZero ((restrict U).obj N))

/-- The quotient augmentation resolves the restriction of the actual pushed-forward unit. -/
structure Augmentation (B : Presentation i U) where
  quotientIso : tilde (ModuleCat.of (A U) (A U ⧸ listIdeal B.generators)) ≅
    (restrict U).obj (closedUnit i)
  quotient_formula (a : A U) :
    (chartSections U (closedUnit i)).hom
      (quotientIso.hom.app ⊤ (tilde.toOpen _ ⊤ (Ideal.Quotient.mk (listIdeal B.generators) a))) =
      (show Γ(closedUnit i, U.1) from i.app U.1 a)
  map : koszul B ⟶ (restrictComplex U).obj (singleZero (closedUnit i))
  map_zero : map.f 0 ≫
      (restrict U).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom =
    (HomologicalComplex.extendXIso _ _ (i := 0) (i' := 0) rfl).hom ≫
      (tilde.functor (A U)).map (augmentationZero B.generators) ≫ quotientIso.hom
  quasiIso : QuasiIso map
  bounded : bounded (chart U) (koszul B)
  locallyFree (p : ℤ) : IsFiniteLocallyFree ((koszul B).X p)

def augmentationType : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (U : X.affineOpens)
    (B : Presentation i U), Nonempty (Augmentation B)

/-- The two canonical maps into signed Hom with the restricted injective coefficients. -/
structure ResolutionComparison (B : Presentation i U) (a : Augmentation B)
    {H : InternalMaps.{u}} (S : SignedModel H) {N : X.Modules}
    {I : InjectiveComplex X} (ρ : singleZero N ⟶ I.obj) where
  coefficients : singleZero ((restrict U).obj N) ⟶ (restrictComplex U).obj I.obj
  coefficients_zero : coefficients.f 0 =
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom ≫
      (restrict U).map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv ≫ ρ.f 0)
  precompose : QuasiIso (totalMap S a.map (𝟙 ((restrictComplex U).obj I.obj)))
  postcompose : QuasiIso (totalMap S (𝟙 (koszul B)) coefficients)
  restrictTotalIso :
    (restrictComplex U).obj (totalObj S (singleZero (closedUnit i)) I.obj) ≅
      totalObj S ((restrictComplex U).obj (singleZero (closedUnit i)))
        ((restrictComplex U).obj I.obj)

def resolutionComparisonType : Prop :=
  ∀ {Z X : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens} (B : Presentation i U)
    (a : Augmentation B) {H : InternalMaps.{u}} (S : SignedModel H) {N : X.Modules}
    (I : InjectiveComplex X) (ρ : singleZero N ⟶ I.obj), QuasiIso ρ →
    Nonempty (ResolutionComparison B a S ρ)

abbrev topTerm (B : Presentation i U) (N : X.Modules) :
    (algebraicDual B N).X (B.generators.length : ℤ) ≅
      tilde ((cochainComplex Γ(N, U.1) B.generators).X B.generators.length) :=
  HomologicalComplex.extendXIso _ _ rfl

abbrev topSource (B : Presentation i U) :
    (koszul B).X (-(B.generators.length : ℤ)) ≅
      tilde ((listComplex B.generators).X B.generators.length) :=
  HomologicalComplex.extendXIso _ _ rfl

abbrev topProjection {H : InternalMaps.{u}} (S : SignedModel H)
    (B : Presentation i U) (N : X.Modules) :
    (signedDual S B N).X (B.generators.length : ℤ) ⟶
      internalHom (tilde ((listComplex B.generators).X B.generators.length))
        ((restrict U).obj N) :=
  let n := B.generators.length
  let K := koszul B
  let M := (restrict U).obj N
  let t : Triplet (n : ℤ) := ⟨-(n : ℤ), 0, neg_add_cancel _⟩
  (S.degreeIso K (singleZero M) n).hom ≫
    Pi.π (fun v : Triplet (n : ℤ) => internalHom (K.X v.p) ((singleZero M).X v.q)) t ≫
      H.map (topSource B).inv (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom

/-- The identification with the unsigned algebraic dual is normalized on the
top term. Its sections act by the original linear map on exterior vectors. -/
structure SignedComparison {H : InternalMaps.{u}} (S : SignedModel H)
    (B : Presentation i U) (N : X.Modules) where
  iso : algebraicDual B N ≅ signedDual S B N
  coefficientIso : tilde (sectionModule N U.1) ≅ (restrict U).obj N
  coefficient_formula (y : Γ(N, U.1)) :
    (chartSections U N).hom
      (coefficientIso.hom.app ⊤ (tilde.toOpen (sectionModule N U.1) ⊤ y)) = y
  top_formula (f : determinantLine B.generators →ₗ[A U] Γ(N, U.1)) :
    ∃ g : HomOn (tilde ((listComplex B.generators).X B.generators.length))
        ((restrict U).obj N) ⊤,
      ((topTerm B N).inv ≫ iso.hom.f (B.generators.length : ℤ) ≫
        topProjection S B N).app ⊤ (tilde.toOpen _ ⊤ f) =
          (homToSheaf _ _).app (op ⊤) g ∧
      ∀ v : determinantLine B.generators,
        g.val.apply (Over.mk (𝟙 (⊤ : (chart U).Opens))) (tilde.toOpen _ ⊤ v) =
          coefficientIso.hom.app ⊤ (tilde.toOpen _ ⊤ (f v))

def signedComparisonType : Prop :=
  ∀ {Z X : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens}
    (B : Presentation i U) {H : InternalMaps.{u}} (S : SignedModel H)
    (N : X.Modules) [N.IsQuasicoherent], Nonempty (SignedComparison S B N)

abbrev topClass {Y : Scheme.{u}} {K : Complex Y} (r : ℤ) (h : IsZero (K.X (r+1))) :
    K.X r ⟶ K.homology r :=
  K.liftCycles (𝟙 _) (r+1)
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk r (r+1) rfl)) (h.eq_of_tgt _ _) ≫ K.homologyπ r

abbrev coefficientQuotient (_B : Presentation i U) (N : X.Modules) :=
  ModuleCat.of (A U) (Γ(N, U.1) ⧸
    (RingHom.ker (i.app U.1).hom • (⊤ : Submodule (A U) Γ(N, U.1))))

/-- The orientation is the ordered top exterior generator, including in degree zero. -/
def quotientEvaluation (B : Presentation i U) (N : X.Modules) :
    (cochainComplex Γ(N, U.1) B.generators).X B.generators.length ⟶ coefficientQuotient B N :=
  ModuleCat.ofHom
    ((RingHom.ker (i.app U.1).hom • (⊤ : Submodule (A U) Γ(N, U.1))).mkQ.comp
      (LinearMap.applyₗ (R := A U) ((orientation B.generators).symm 1)))

structure TopQuotient (B : Presentation i U) (N : X.Modules) where
  nextZero : IsZero ((algebraicDual B N).X ((B.generators.length : ℤ) + 1))
  iso : (algebraicDual B N).homology (B.generators.length : ℤ) ≅
    tilde (coefficientQuotient B N)
  evaluation : topClass _ nextZero ≫ iso.hom =
    (topTerm B N).hom ≫ (tilde.functor (A U)).map (quotientEvaluation B N)
  vanish (r : ℤ) (hr : r ≠ (B.generators.length : ℤ)) :
    IsZero ((algebraicDual B N).homology r)

def topQuotientType : Prop :=
  ∀ {Z X : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens}
    (B : Presentation i U) (N : X.Modules) [Module.Flat (A U) Γ(N, U.1)],
    Nonempty (TopQuotient B N)

end Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
