import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PerfectFlatComplex
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperCohomologyFiniteness

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open Specs.SchemeFoundations.AffineCoverCohomology

universe u

namespace Specs.SchemeFoundations.ProperPerfectCohomologyModel

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false

variable {A B D : CommRingCat.{u}} {X Y : Scheme.{u}}

abbrev extension (φ : A ⟶ B) := ModuleCat.extendScalars.{u,u,u} φ.hom

abbrev extendComplex (φ : A ⟶ B) := (extension φ).mapHomologicalComplex (.up ℤ)

abbrev restriction (φ : A ⟶ B) := ModuleCat.restrictScalars.{u} φ.hom

/-- Flatness of the coefficient at each point over the local ring of the base. -/
def RelativelyFlat (p : X ⟶ Spec A) (F : X.Modules) : Prop :=
  ∀ x : X, Module.Flat ((Spec A).presheaf.stalk (p x))
    ((ModuleCat.restrictScalars (p.stalkMap x).hom).obj
      (HigherImageBaseChangeMap.moduleAtPoint x F))

/-- A cartesian base extension with the ordinary pullback of the coefficient. -/
structure BaseExtension (p : X ⟶ Spec A) (φ : A ⟶ B) where
  scheme : Scheme.{u}
  projection : scheme ⟶ X
  structureMap : scheme ⟶ Spec B
  cartesian : IsPullback projection structureMap p (Spec.map φ)

abbrev BaseExtension.coefficient {p : X ⟶ Spec A} {φ : A ⟶ B}
    (T : BaseExtension p φ) (F : X.Modules) :=
  (Scheme.Modules.pullback T.projection).obj F

abbrev pullCover {J : Type u} (g : Y ⟶ X) (U : J → X.Opens) :=
  fun j => g ⁻¹ᵁ U j

abbrev BaseExtension.cover {p : X ⟶ Spec A} {φ : A ⟶ B}
    (T : BaseExtension p φ) {J : Type u} (U : J → X.Opens) :=
  pullCover T.projection U

abbrev cechNat (p : X ⟶ Spec A) {J : Type u} [LinearOrder J] (U : J → X.Opens)
    (F : X.Modules) : CochainComplex (ModuleCat.{u} A) ℕ :=
  cechComplex U (coefficientPresheaf (X := Over.mk p) F)

def cechRestriction (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)
    {F : X.Modules} {G : Y.Modules} (α : F ⟶ (Scheme.Modules.pushforward g).obj G) :
    cechNat p U F ⟶ ((restriction φ).mapHomologicalComplex (.up ℕ)).obj
      (cechNat q (pullCover g U) G) :=
  cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom g w U α

/-- The adjoint of an integer Čech tensor comparison in each nonnegative
degree is the usual map on sections of the pulled-back intersections. -/
def IsCechTensorComparison (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)
    {F : X.Modules} {G : Y.Modules} (α : F ⟶ (Scheme.Modules.pushforward g).obj G)
    (c : (extendComplex φ).obj ((cechNat p U F).extend intEmbedding) ⟶
      (cechNat q (pullCover g U) G).extend intEmbedding) : Prop :=
  let K := cechNat p U F
  let L := cechNat q (pullCover g U) G
  ∀ n : ℕ,
    let h : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv (K.X n) (L.X n)
      ((extension φ).map (K.extendXIso intEmbedding h).inv ≫
        c.f (n : ℤ) ≫ (L.extendXIso intEmbedding h).hom) =
      (cechRestriction φ p q g w U α).f n

/-- Scalar extension along a composite, identified with the two successive tensors. -/
def extendComplexComp (φ : A ⟶ B) (ψ : B ⟶ D) :
    extendComplex (φ ≫ ψ) ≅ extendComplex φ ⋙ extendComplex ψ :=
  (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp φ.hom ψ.hom) (.up ℤ)) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).symm

abbrev TensorComparisons (p : X ⟶ Spec A) (F : X.Modules)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) :=
  ∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ),
    (extendComplex φ).obj ((cechNat p U F).extend intEmbedding) ≅
      (cechNat T.structureMap (T.cover U) (T.coefficient F)).extend intEmbedding

/-- Compatibility with the geometric pullback on further base extension. -/
def TensorComparisonsNatural (p : X ⟶ Spec A) (F : X.Modules)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)
    (c : TensorComparisons p F U) : Prop :=
  ∀ {B D : CommRingCat.{u}} {φ : A ⟶ B} (ψ : B ⟶ D)
    (T : BaseExtension p φ) (S : BaseExtension p (φ ≫ ψ))
    (g : S.scheme ⟶ T.scheme) (hg : g ≫ T.projection = S.projection)
    (w : g ≫ T.structureMap = S.structureMap ≫ Spec.map ψ),
    let hU : pullCover g (T.cover U) = S.cover U := funext fun j => by
      simp only [pullCover, BaseExtension.cover, ← Scheme.Hom.comp_preimage, hg]
    let β : T.coefficient F ⟶ (Scheme.Modules.pushforward g).obj (S.coefficient F) :=
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        ((Scheme.Modules.pullbackComp g T.projection).hom.app F ≫
          (Scheme.Modules.pullbackCongr hg).hom.app F)
    let v := eqToIso (congrArg
      (fun V => (cechNat S.structureMap V (S.coefficient F)).extend intEmbedding) hU.symm)
    IsCechTensorComparison ψ T.structureMap S.structureMap g w (T.cover U)
      (F := T.coefficient F) (G := S.coefficient F) β
      (((extendComplex ψ).mapIso (c T).symm ≪≫
        (extendComplexComp φ ψ).symm.app _ ≪≫ c S ≪≫ v).hom)

/-- Derived global sections in coordinates over the structural ring. -/
abbrev groundDerivedSections (p : X ⟶ Spec A) (F : X.Modules) :=
  ((sectionsFunctor (Over.mk p)).rightDerivedFunctorPlus).obj
    ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj F)

abbrev groundCech (p : X ⟶ Spec A) {J : Type u} [LinearOrder J] (U : J → X.Opens)
    (F : X.Modules) : CochainComplex.Plus (ModuleCat.{u} A) :=
  ⟨(cechNat p U F).extend intEmbedding, ⟨0, inferInstance⟩⟩

abbrev CechModelIso (p : X ⟶ Spec A) {J : Type u} [LinearOrder J] (U : J → X.Opens)
    (F : X.Modules) :=
  DerivedCategory.Plus.Q.obj (groundCech p U F) ≅ groundDerivedSections p F

/-- The map of extended Čech complexes induced by ordinary pullback of sections. -/
def cechRestrictionPlus (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)
    {F : X.Modules} {G : Y.Modules} (α : F ⟶ (Scheme.Modules.pushforward g).obj G) :
    groundCech p U F ⟶
      (restriction φ).mapCochainComplexPlus.obj (groundCech q (pullCover g U) G) := by
  let L := cechNat q (pullCover g U) G
  let e := AdvancedHomologicalAlgebra.CechToCohomology.mapExtendIso
    (restriction φ) L intEmbedding
  exact (CochainComplex.plus _).homMk
    (extendMap (cechRestriction φ p q g w U α) intEmbedding ≫ e.inv)

/-- The Čech models identify the canonical derived unit with pullback on
cochains. Both sides are compared in the derived sections of the derived
pushforward. The unit normalizations are those of the right derived functors. -/
def CechModelsComputeUnit (φ : A ⟶ B) (p : X ⟶ Spec A) {J : Type u} [LinearOrder J]
    (U : J → X.Opens) (F : X.Modules) (T : BaseExtension p φ)
    (r : CechModelIso p U F)
    (s : CechModelIso T.structureMap (T.cover U) (T.coefficient F)) : Prop :=
  let g := T.projection
  let P := Scheme.Modules.pushforward g
  let E := sectionsFunctor (Over.mk p)
  let H := sectionsFunctor (Over.mk T.structureMap)
  let R := restriction φ
  letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
  letI : H.Additive := inferInstanceAs ((sectionsFunctor (Over.mk T.structureMap)).Additive)
  let G := T.coefficient F
  let M := (DerivedCategory.Plus.singleFunctor T.scheme.Modules 0).obj G
  let C := groundCech T.structureMap (T.cover U) G
  let d := DerivedCategory.Plus.Q.map
    (cechRestrictionPlus φ p T.structureMap g T.cartesian.w U (F := F) (G := G)
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F))
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk T.structureMap)
    φ.hom g T.cartesian.w
  ∃ _h : IsIso ((comparisonValue H R).app M),
    d ≫ R.rightDerivedFunctorPlusUnit.app C ≫ R.rightDerivedFunctorPlus.map s.hom ≫
        inv ((comparisonValue H R).app M) ≫ e.inv.rightDerivedFunctorPlus.app M ≫
          (comparisonValue P E).app M =
      r.hom ≫ E.rightDerivedFunctorPlus.map (HigherImageBaseChangeMap.pullbackUnit g F)

def HasBaseComparison (p : X ⟶ Spec A) (F : X.Modules)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (φ : A ⟶ B)
    (T : BaseExtension p φ) (r : CechModelIso p U F)
    (s : CechModelIso T.structureMap (T.cover U) (T.coefficient F))
    (c : (extendComplex φ).obj ((cechNat p U F).extend intEmbedding) ≅
      (cechNat T.structureMap (T.cover U) (T.coefficient F)).extend intEmbedding) : Prop :=
  @IsCechTensorComparison A B X T.scheme φ p T.structureMap T.projection T.cartesian.w J
    _ U F (T.coefficient F)
    ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F) c.hom ∧
  CechModelsComputeUnit φ p U F T r s

set_option maxHeartbeats 1000000 in
/-- One bounded complex of finite projectives computes the derived global
sections of every base extension, compatibly with the canonical pullback
and further extension. The degreewise adjunction comparison identifies
the ordinary cohomology map with the map on cycles under tensoring. -/
def perfectCohomologyModelType : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec A) [IsProper p] (F : X.Modules),
    CoherentModules.IsCoherent F → RelativelyFlat p F →
    ∃ (k : ℕ) (U : ULift.{u} (Fin k) → X.Opens),
      (⨆ j, U j) = ⊤ ∧ (∀ j, IsAffineOpen (U j)) ∧
      ∃ (K : CochainComplex (ModuleCat.{u} A) ℤ) (f : K ⟶ (cechNat p U F).extend intEmbedding),
        (∀ n, n < 0 ∨ (k : ℤ) < n → IsZero (K.X n)) ∧
        (∀ n, Module.Finite A (K.X n) ∧ Module.Projective A (K.X n)) ∧
        QuasiIso f ∧
        (∀ {B : CommRingCat.{u}} (φ : A ⟶ B), QuasiIso ((extendComplex φ).map f)) ∧
        ∃ (r : CechModelIso p U F)
          (rBase : ∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ),
            CechModelIso T.structureMap (T.cover U) (T.coefficient F))
          (c : TensorComparisons p F U),
          (∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ),
            @HasBaseComparison A B X p F (ULift.{u} (Fin k)) inferInstance
              U φ T r (@rBase B φ T) (@c B φ T)) ∧
          TensorComparisonsNatural p F U c

end Specs.SchemeFoundations.ProperPerfectCohomologyModel
