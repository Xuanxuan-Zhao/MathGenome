import Mathlib.CategoryTheory.Abelian.Injective.Extend
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHom
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.DerivedHomAdjunction

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.AmbientProjectiveTraceDuality

open ProjectiveTwistSheaves
open ProjectiveTwistCohomology (ProjectiveComparison traceDegree traceExponent)
open RelativeDifferentialSheaf
open DerivedSheafHom
open _root_.SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open DerivedSchemeSections (derivedBaseSectionsValue)
open Specs.DerivedFormalization.DerivedHomModels (Models rHomValue)
open Specs.DerivedFormalization.DerivedHomAdjunction (Cohomology)

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false

variable {A : CommRingCat.{u}} {n : ℕ}

/-- The structure morphism and top relative forms on the polynomial model. -/
abbrev structuralMap (M : ProjectiveComparison A n) := (Model M.p).hom

abbrev TopForms (M : ProjectiveComparison A n) :=
  relativeDifferentialForms (structuralMap M) n

abbrev CanonicalTwist (M : ProjectiveComparison A n) := modelTwist M.p (traceDegree n)

/-- The section corresponding to the homogeneous ratio X_j/X_i. -/
def coordinateRatio (M : ProjectiveComparison A n) (i j : Fin (n + 1)) :
    Γ(P M.p, chart M.G {i}) :=
  ProjTwistingLine.restrictRing (singleton_chart M.G i).le
    (ProjTwistingLine.chartRatio M.G (topAffine A) (coord M.p i) (coord M.p j))

/-- The signed wedge, with factors in increasing order among the indices other than i. -/
def orderedWedge (M : ProjectiveComparison A n) (i : Fin (n + 1)) :
    Γ(TopForms M, chart M.G {i}) :=
  (-1 : Γ(P M.p, chart M.G {i})) ^ i.val •
    exteriorProduct (relativeDifferentials (structuralMap M)) n (chart M.G {i})
      (fun j => (relativeDifferential (structuralMap M)).d (coordinateRatio M i (i.succAbove j)))

/-- The frame X_i^(-n-1) in the actual signed power of the twisting line. -/
def canonicalFrame (M : ProjectiveComparison A n) (i : Fin (n + 1)) :
    Γ(CanonicalTwist M, chart M.G {i}) :=
  signedFrame (frameOne M.D i)
    ((SchemeFoundations.LineBundleSpecs.homToSheaf _ _).app (op (chart M.G {i})) (M.T.dualMap i))
    (traceDegree n)

def PreservesFrames (M : ProjectiveComparison A n) (e : TopForms M ≅ CanonicalTwist M) : Prop :=
  ∀ i, e.hom.app (chart M.G {i}) (orderedWedge M i) = canonicalFrame M i

def CanonicalFormsStatement : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (M : ProjectiveComparison (CommRingCat.of k) n),
    ∃ e : TopForms M ≅ CanonicalTwist M, PreservesFrames M e

abbrev RGamma (M : ProjectiveComparison A n) :
    DerivedCategory.Plus (P M.p).Modules ⥤ DerivedCategory (ModuleCat.{u} A) :=
  derivedBaseSectionsValue (structuralMap M) ⊤ ⋙ DerivedCategory.Plus.ι

instance (M : ProjectiveComparison A n) : (RGamma M).CommShift ℤ := by
  unfold RGamma derivedBaseSectionsValue
  infer_instance

/-- The bounded source of the shared derived sheaf Hom is bounded below. -/
abbrev boundedToPlus (X : Scheme.{u}) :
    DerivedCategory.Bounded X.Modules ⥤ DerivedCategory.Plus X.Modules :=
  (DerivedCategory.TStructure.t.bounded).ιOfLE (fun _ h => h.1)

abbrev sheafStalk {X : Scheme.{u}} (F : X.Modules) : DerivedCategory.Plus X.Modules :=
  (DerivedCategory.Plus.singleFunctor X.Modules 0).obj F

abbrev shiftedTopForms (M : ProjectiveComparison A n) : DerivedCategory.Plus (P M.p).Modules :=
  (sheafStalk (TopForms M))⟦(n : ℤ)⟧

abbrev scalarStalk (A : CommRingCat.{u}) : DerivedCategory (ModuleCat.{u} A) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)

abbrev baseCohomologyFunctor (M : ProjectiveComparison A n) (q : ℕ) :=
  DerivedSchemeSections.baseCohomologyValue (structuralMap M) ⊤ q

private def mapExtendComponent {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℕ) (i : Option ℕ) :
    F.obj (HomologicalComplex.extend.X K i) ≅
      HomologicalComplex.extend.X ((F.mapHomologicalComplex (.up ℕ)).obj K) i :=
  match i with
  | some _ => Iso.refl _
  | none => F.mapZeroObject

private def mapExtend {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℕ)
    (b : (ComplexShape.up ℕ).Embedding (.up ℤ)) :
    (F.mapHomologicalComplex (.up ℤ)).obj (K.extend b) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).extend b :=
  HomologicalComplex.Hom.isoOfComponents (fun i => mapExtendComponent F K (b.r i)) (by
    intro i j _
    change (mapExtendComponent F K (b.r i)).hom ≫
        HomologicalComplex.extend.d ((F.mapHomologicalComplex (.up ℕ)).obj K) (b.r i) (b.r j) =
      F.map (HomologicalComplex.extend.d K (b.r i) (b.r j)) ≫
        (mapExtendComponent F K (b.r j)).hom
    cases b.r i <;> cases b.r j <;> simp [mapExtendComponent, HomologicalComplex.extend.d])

/-- The cohomology comparison uses the unit of the total derived functor on
an injective resolution and the augmentation of that resolution. -/
def sectionCohomology (M : ProjectiveComparison A n) (q : ℕ) (F : (P M.p).Modules) :
    (DerivedCategory.homologyFunctor _ (q : ℤ)).obj ((RGamma M).obj (sheafStalk F)) ≅
      (baseCohomologyFunctor M q).obj F := by
  let S := (sections (⊤ : (P M.p).Opens) ⋙ baseScalars (structuralMap M) ⊤)
  let I := injectiveResolution F
  let K : CochainComplex.Plus (P M.p).Modules := ⟨I.cochainComplex, 0, inferInstance⟩
  let L : CochainComplex.Plus (P M.p).Modules :=
    ⟨(CochainComplex.singleFunctor (P M.p).Modules 0).obj F, 0, inferInstance⟩
  let i : L ⟶ K := (CochainComplex.plus _).homMk I.ι'
  letI : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) i
      (inferInstanceAs (QuasiIso I.ι'))
  letI : IsIso (S.rightDerivedFunctorPlusUnit.app K) := by
    have h : ∀ r : ℤ, Injective (K.obj.X r) := fun r =>
      inferInstanceAs (Injective (I.cochainComplex.X r))
    rw [Functor.rightDerivedFunctorPlusUnit_app]
    infer_instance
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) (q : ℤ)
  let J := (S.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let e : ((S.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex) ≅
      J.extend ComplexShape.embeddingUpNat :=
    mapExtend S I.cocomplex ComplexShape.embeddingUpNat
  exact H.mapIso (S.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map i)) ≪≫
      (asIso (S.rightDerivedFunctorPlusUnit.app K)).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors _ (q : ℤ)).app _ ≪≫
    (HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso e ≪≫
    J.extendHomologyIso ComplexShape.embeddingUpNat rfl ≪≫
    (I.isoRightDerivedObj S q).symm ≪≫
    (DerivedSchemeSections.rightDerivedPostcompose (sections ⊤) (baseScalars (structuralMap M) ⊤) q).app F

/-- The coefficient of the all-minus-one Laurent exponent. -/
def coefficient (M : ProjectiveComparison A n) :
    ProjectiveTwistCohomology.H M.p (traceDegree n) n ⟶ ModuleCat.of A A :=
  let τ : ProjectiveTwistCohomology.H M.p (traceDegree n) n →ₗ[A] A :=
    (Finsupp.lapply (traceExponent n)).comp (M.upper (traceDegree n)).toLinearMap
  ConcreteCategory.ofHom (C := ModuleCat.{u} A)
    (X := ProjectiveTwistCohomology.H M.p (traceDegree n) n) (Y := ModuleCat.of A A) τ

/-- The specified coefficient map after shifting the top forms into degree zero. -/
def traceOnCohomology (M : ProjectiveComparison A n) (e : TopForms M ≅ CanonicalTwist M) :
    (DerivedCategory.homologyFunctor _ 0).obj ((RGamma M).obj (shiftedTopForms M)) ⟶
      ModuleCat.of A A :=
  (DerivedCategory.homologyFunctor _ 0).map (((RGamma M).commShiftIso (n : ℤ)).hom.app _) ≫
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso (n : ℤ) 0 (n : ℤ)
      (add_zero _)).hom.app _ ≫
    (sectionCohomology M n (TopForms M)).hom ≫ (baseCohomologyFunctor M n).map e.hom ≫ coefficient M

def IsCoefficientTrace (M : ProjectiveComparison A n) (e : TopForms M ≅ CanonicalTwist M)
    (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk A) : Prop :=
  (DerivedCategory.homologyFunctor _ 0).map t ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).hom.app
      (ModuleCat.of A A) = traceOnCohomology M e

def CoefficientTraceStatement : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (M : ProjectiveComparison (CommRingCat.of k) n)
    (e : TopForms M ≅ CanonicalTwist M), PreservesFrames M e →
    (∀ r : ℤ, r ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ r).obj
      ((RGamma M).obj (shiftedTopForms M)))) ∧
    ∃ t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk (CommRingCat.of k),
      IsCoefficientTrace M e t ∧
      ∀ t', IsCoefficientTrace M e t' → t' = t

/-- Apply the actual derived sections functor to a shifted morphism. -/
def mapShifted (M : ProjectiveComparison A n) {G : DerivedCategory.Bounded (P M.p).Modules}
    (r : ℤ) (b : DerivedCategory.Bounded.ι.obj G ⟶
      (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧) :
    (RGamma M).obj ((boundedToPlus (P M.p)).obj G) ⟶
      ((RGamma M).obj (shiftedTopForms M))⟦r⟧ :=
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let f : (boundedToPlus (P M.p)).obj G ⟶ (shiftedTopForms M)⟦r⟧ :=
    j.preimage (b ≫ (j.commShiftIso r).inv.app (shiftedTopForms M))
  (RGamma M).map f ≫ ((RGamma M).commShiftIso r).hom.app _

variable {k : Type u} [Field k]
variable (M : ProjectiveComparison (CommRingCat.of k) n)
variable {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S)

/-- Derived sections of the shared internal derived Hom into the shifted top forms. -/
abbrev sourceFunctor :=
  CategoryTheory.Prod.sectL _ (shiftedTopForms M) ⋙ D.rHom (P M.p) ⋙ RGamma M

/-- The signed derived scalar Hom into the ground field in degree zero. -/
abbrev targetFunctor (L : Models.{u,u} k) :=
  ((boundedToPlus (P M.p) ⋙ RGamma M).op) ⋙
    CategoryTheory.Prod.sectL _ (scalarStalk (CommRingCat.of k)) ⋙ rHomValue L

/-- A global morphism is the one represented by the shared derived Hom
comparison on the terminal open. -/
def Represents {D : DerivedModel H S} (C : SectionsComparison D)
    (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ)
    (a : (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj
      ((sourceFunctor M D).obj (op G)))
    (b : DerivedCategory.Bounded.ι.obj G ⟶ (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧) :
    Prop :=
  let U : (P M.p).Opens := ⊤
  let J := onOpenDerived U
  J.map b ≫ (J.commShiftIso r).hom.app _ =
    baseComparison C (structuralMap M) U G (shiftedTopForms M) r a

/-- The morphism is induced by applying derived sections to the shifted map
represented by the cohomology class, then composing with the shifted trace. -/
def RealizesTrace (C : SectionsComparison D) (L : Models.{u,u} k) (E : Cohomology L)
    (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk (CommRingCat.of k))
    (T : sourceFunctor M D ⟶ targetFunctor M L) : Prop :=
  ∀ (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ)
    (a : (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj
      ((sourceFunctor M D).obj (op G))),
    ∃ b, Represents M C G r a b ∧
      E.equiv ((RGamma M).obj ((boundedToPlus (P M.p)).obj G))
        (scalarStalk (CommRingCat.of k)) r
          ((DerivedCategory.homologyFunctor _ r).map (T.app (op G)) a) =
        mapShifted M r b ≫ (shiftFunctor _ r).map t

/-- Naturality is on the bounded derived category, hence applies to the maps
and connecting maps of the shifted cone triangles. -/
def TraceDualityStatement : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (M : ProjectiveComparison (CommRingCat.of k) n)
    {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S) (C : SectionsComparison D)
    (e : TopForms M ≅ CanonicalTwist M) (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk _),
    PreservesFrames M e → IsCoefficientTrace M e t →
    ∃ (L : Models.{u,u} k) (E : Cohomology L) (T : sourceFunctor M D ⟶ targetFunctor M L),
      RealizesTrace M D C L E t T ∧
      ∀ F : (P M.p).Modules, CoherentModules.IsCoherent F →
        IsIso (T.app (op ((singleBounded (P M.p) 0 ⋙ boundedQ (P M.p)).obj F)))

end Specs.SchemeFoundations.AmbientProjectiveTraceDuality
