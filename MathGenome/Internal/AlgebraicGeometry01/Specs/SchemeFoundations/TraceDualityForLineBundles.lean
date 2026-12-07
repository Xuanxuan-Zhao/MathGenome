import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothProjectiveDuality
import Mathlib.Topology.KrullDimension

/-!
# Trace duality for line bundles

Cohomology is indexed by integers, with the zero module in negative degrees.
The projective trace and ordered Čech cup are those of the smooth projective
duality interface.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry ZeroObject

universe u

namespace Specs.SchemeFoundations.TraceDualityForLineBundles

open _root_.SchemeFoundations.LineBundleSpecs (IsLineBundle unit)
open SmoothProjectiveDuality (Assembly CupModel HSheaf Hk CupCompatibility dualCoefficients projectiveAdjoint
    pushedInputIso IsNormalizedRegularComparison)
open SmoothEmbeddingAdjunction (projective)
open ProjectiveTwistCohomology (ProjectiveComparison)
open ProjectiveTwistSheaves (P)
open AmbientProjectiveTraceDuality (structuralMap RGamma mapShifted scalarStalk)
open RegularEmbeddingDualizingSheaf (push)
open DerivedSheafHom (DC)
open RelativeDifferentialSheaf (relativeDifferentialForms)

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Projectivity in the finite-dimensional closed-embedding convention. -/
def IsProjectiveOver (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ (projective k n).left),
    IsClosedImmersion i ∧ i ≫ (projective k n).hom = p

/-- Ordinary sheaf cohomology with its base-field action, extended by zero. -/
def H (p : X ⟶ Spec (CommRingCat.of k)) (F : X.Modules) (a : ℤ) : ModuleCat.{u} k :=
  if 0 ≤ a then HSheaf p F a.toNat else 0

/-- Identify nonnegative integral indices with the natural indices used by the Čech model. -/
def cohomologyNatIso (p : X ⟶ Spec (CommRingCat.of k)) (F : X.Modules) (a : ℕ) :
    H p F (a : ℤ) ≅ HSheaf p F a :=
  eqToIso (by simp [H])

/-- Identify an integral index given by a nonnegative natural number. -/
def cohomologyAtNat (p : X ⟶ Spec (CommRingCat.of k)) (F : X.Modules)
    {a : ℤ} {b : ℕ} (h : (b : ℤ) = a) : H p F a ≅ HSheaf p F b :=
  (eqToIso (congrArg (H p F) h.symm)) ≪≫ cohomologyNatIso p F b

/-- Degree-zero cohomology of the structure sheaf is global sections with
scalars restricted along the structure morphism. -/
def globalSectionsIso (p : X ⟶ Spec (CommRingCat.of k)) :
    HSheaf p (unit X) 0 ≅
      (_root_.SchemeFoundations.DerivedSchemeSections.baseScalars p ⊤).obj
        ((_root_.SchemeFoundations.DerivedSchemeSections.sections (⊤ : X.Opens)).obj (unit X)) :=
  let S := _root_.SchemeFoundations.DerivedSchemeSections.sections (⊤ : X.Opens)
  let T := _root_.SchemeFoundations.DerivedSchemeSections.baseScalars p ⊤
  T.mapIso (S.rightDerivedZeroIsoSelf.app (unit X))

/-- The cohomology class of the unit section. -/
def globalOne (p : X ⟶ Spec (CommRingCat.of k)) : HSheaf p (unit X) 0 :=
  (globalSectionsIso p).inv (1 : Γ(X, ⊤))

private abbrev globalSections {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) (F : Y.Modules) :=
  (_root_.SchemeFoundations.DerivedSchemeSections.baseScalars p ⊤).obj
    ((_root_.SchemeFoundations.DerivedSchemeSections.sections (⊤ : Y.Opens)).obj F)

def pushforwardGlobalSections {Y : Scheme.{u}} (i : X ⟶ Y)
    (p : Y ⟶ Spec (CommRingCat.of k)) :
    globalSections (i ≫ p) (unit X) →ₗ[k] globalSections p ((push i).obj (unit X)) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' c x := by
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (i ≫ p).appLE ⊤ ⊤ le_top) c *
        (show Γ(X, ⊤) from x) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ ⊤ le_top ≫ i.appTop) c *
        (show Γ(X, ⊤) from x)
    have hp : p.appLE ⊤ ⊤ le_top = p.appTop := p.appLE_eq_app
    have hi : (i ≫ p).appLE ⊤ ⊤ le_top = (i ≫ p).appTop := (i ≫ p).appLE_eq_app
    rw [hi, hp, Scheme.Hom.comp_appTop]

/-- The projective duality functional on global sections of the direct image
of the structure sheaf. -/
def ambientTraceEvaluation {n d : ℕ} {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : X ⟶ P M.p} (B : Assembly M i d)
    (Q : CupModel (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d))
    (z : HSheaf (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d) d) :
    globalSections (structuralMap M) ((push i).obj (unit X)) →ₗ[k] k :=
  letI := Q.order
  let S := _root_.SchemeFoundations.DerivedSchemeSections.sections (⊤ : (P M.p).Opens)
  let T := _root_.SchemeFoundations.DerivedSchemeSections.baseScalars (structuralMap M) ⊤
  let C := (T.mapIso (S.rightDerivedZeroIsoSelf.app ((push i).obj (unit X)))).symm ≪≫
    (AmbientProjectiveTraceDuality.sectionCohomology M 0 ((push i).obj (unit X))).symm
  let b := Q.unitEvaluation.gamma d ((Q.descent _ Q.quasicoherent d).hom z)
  let b' := b ≫ (shiftFunctorZero (DC X) ℤ).inv.app _
  let t := mapShifted M 0 (projectiveAdjoint M B.regular B.augmentationIso (unit X) 0 b') ≫
    (shiftFunctor _ (0 : ℤ)).map B.projectiveTrace
  let h := C.hom ≫ (Hk k 0).map ((RGamma M).map (pushedInputIso M i B.closed (unit X)).inv) ≫
    (Hk k 0).map t ≫
    ((Hk k 0).shiftIso (-(0 : ℤ)) 0 0 (neg_add_cancel 0)).hom.app (scalarStalk (CommRingCat.of k)) ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).hom.app (ModuleCat.of k k)
  h.hom

/-- Evaluate the projective duality functional on a degree-zero class of the structure sheaf. -/
def traceEvaluation {n d : ℕ} {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : X ⟶ P M.p} (B : Assembly M i d)
    (Q : CupModel (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d))
    (z : HSheaf (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d) d) :
    HSheaf (i ≫ structuralMap M) (unit X) 0 →ₗ[k] k :=
  (ambientTraceEvaluation B Q z).comp ((pushforwardGlobalSections i (structuralMap M)).comp
    (globalSectionsIso (i ≫ structuralMap M)).hom.hom)

/-- The regular comparison realizes the ordered Koszul identification, and
the resulting projective duality functional is evaluated at the class of 1. -/
def TraceAtOne {n d : ℕ} {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : X ⟶ P M.p} [IsClosedImmersion i] (B : Assembly M i d)
    (Q : CupModel (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d))
    (τ : HSheaf (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d) d →ₗ[k] k) :
    Prop :=
  IsNormalizedRegularComparison B.augmentation B.regular ∧
    ∀ z, τ z = traceEvaluation B Q z (globalOne (i ≫ structuralMap M))

/-- For a fixed projective realization, the trace pairs every line bundle with
its dual tensored with the top exterior power of the relative differential sheaf. -/
def TracePairings {n d : ℕ} {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : X ⟶ P M.p} [IsClosedImmersion i] (B : Assembly M i d)
    (Q : CupModel (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d))
    (τ : HSheaf (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d) d →ₗ[k] k) :
    Prop :=
  let p := i ≫ structuralMap M
  let W := relativeDifferentialForms p d
  letI := Q.order
  TraceAtOne B Q τ ∧ CupCompatibility B Q τ ∧
  ∀ (L : X.Modules), IsLineBundle L →
    ∃ (hL : _root_.SchemeFoundations.LineBundleSpecs.IsFiniteLocallyFree L)
      (pair : ∀ a : ℤ, H p L a →ₗ[k] H p (dualCoefficients W L) ((d : ℤ) - a) →ₗ[k] k),
      (∀ a, (pair a).IsPerfPair) ∧
      (∀ (a : ℤ) (ha : 0 ≤ a ∧ a ≤ (d : ℤ))
          (x : H p L a) (y : H p (dualCoefficients W L) ((d : ℤ) - a)),
        let b := a.toNat
        let c := ((d : ℤ) - a).toNat
        let f := cohomologyAtNat p L (Int.toNat_of_nonneg ha.1)
        let g := cohomologyAtNat p (dualCoefficients W L) (Int.toNat_of_nonneg
          (show 0 ≤ (d : ℤ) - a from sub_nonneg.mpr ha.2))
        pair a x y = τ (cast (congrArg (fun q : ℕ => ↥(HSheaf p W q)) (show b + c = d by omega))
          ((Q.evaluation L hL).tensorCup b c (f.hom x) (g.hom y)))) ∧
      (∀ a : ℤ, a < 0 ∨ (d : ℤ) < a →
        IsZero (H p L a) ∧ IsZero (H p (dualCoefficients W L) ((d : ℤ) - a)))

def TraceDualityStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] (d : ℕ), IsProjectiveOver p → topologicalKrullDim X = (d : WithBot ℕ∞) →
      ∃ (n : ℕ) (M : ProjectiveComparison (CommRingCat.of k) n) (i : X ⟶ P M.p),
        ∃ (hi : IsClosedImmersion i), i ≫ structuralMap M = p ∧
        ∃ (B : Assembly M i d)
          (Q : CupModel (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d))
          (τ : HSheaf (i ≫ structuralMap M) (relativeDifferentialForms (i ≫ structuralMap M) d) d →ₗ[k] k),
          letI := hi; TracePairings B Q τ

end Specs.SchemeFoundations.TraceDualityForLineBundles
