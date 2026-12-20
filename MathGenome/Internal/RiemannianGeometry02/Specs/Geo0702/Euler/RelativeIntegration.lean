import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.RelativeCochains
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.ConeKernel

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Specs.Geo0702.Euler.RelativeIntegration

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open _root_.SmoothManifolds.MapData (IsSmoothMap)
open Specs.Geo06.DeRhamComplex (complexValue Pullback)
open _root_.Specs.Geo0702.Euler.ExteriorCalculus
open _root_.Specs.Geo0702.Euler.DeRhamBridge
open P202Specs.SmoothSingularComparison
open P202Specs.UniversalCoefficients.Algebraic (cycles)
open P202Specs.UniversalCoefficientsCohomology (cycleClass)
open Top03Specs.DeRham.RelativeCochains
open _root_.Top03.DeRham (RealCochain)
open _root_.Top03.DeRham.ExactComparisonSpec (relativeCone relativeConeMap
  relativeConeProjection coneDegree degreeCast)
open _root_.Top03.DeRham.ConeKernelSpec (kernelToRelativeCone)
open _root_.Geo0702.Cohomology.Spec (Relative forgetRelative relativePullback relativeEval)

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

variable {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

abbrev inducedOpen (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) :=
  P202.DeRhamComparison.openSubmanifold S U

abbrev forms (S : SmoothManifold n a M) : RealCochain.{u} := complexValue (calculus S)

def formsPullback (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N) (hf : IsSmoothMap S T f) : forms T ⟶ forms S :=
  (Geo06.DeRhamComplex.pullback (canonicalCalculusValue S) (canonicalCalculusValue T) f hf).cochainValue

abbrev formsRestriction (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) :
    forms S ⟶ forms (inducedOpen S U) :=
  formsPullback (inducedOpen S U) S Subtype.val
    (P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U)

abbrev relativeForms (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) :=
  relativeCone (formsRestriction S U)

abbrev smoothCone (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) :=
  relativeCone (smoothOpenRestriction S U)

private def integrationDegree (S : SmoothManifold n a M) (q : ℤ) :
    (forms S).X q ⟶ (smoothCochains S).X q :=
  match q with
  | .ofNat k => ModuleCat.ofHom (integrateCochainValue S k)
  | .negSucc _ => 0

def integrationMap (S : SmoothManifold n a M) : forms S ⟶ smoothCochains S where
  f := integrationDegree S
  comm' := by
    intro i j hij
    change i + 1 = j at hij
    subst j
    cases i with
    | negSucc k =>
      change 0 ≫ _ = _ ≫ _
      rw [zero_comp, show (forms S).d (.negSucc k) (.negSucc k + 1) = 0 from
        CochainComplex.of_d _ _ _, zero_comp]
    | ofNat k =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro ω
      change (smoothCochains S).d (k : ℤ) ((k+1 : ℕ) : ℤ)
        (integrateCochainValue S k ω) = _
      have hd : (forms S).d (Int.ofNat k) (Int.ofNat k + 1) =
          ModuleCat.ofHom (exteriorDerivativeValue S k) :=
        CochainComplex.of_d _ _ (Int.ofNat k)
      rw [hd]
      exact (P202.DeRhamComparison.integrationInDegree_commutes S (integration S) k ω).symm

def IntegrationSquare (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) : Prop :=
  formsRestriction S U ≫ integrationMap (inducedOpen S U) =
    integrationMap S ≫ smoothOpenRestriction S U

def coneIntegration (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    (h : IntegrationSquare S U) : relativeForms S U ⟶ smoothCone S U :=
  relativeConeMap _ _ (integrationMap S) (integrationMap (inducedOpen S U)) h

def singularToSmoothCone (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) :
    (ordinaryRow U).X₁ ⟶ smoothCone S U :=
  relativeComparison S U ≫ kernelToRelativeCone (smoothOpenRestriction S U)

def comparisonSquareType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M), IntegrationSquare S U

def comparisonQuasiIsosType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) (h : IntegrationSquare S U),
    QuasiIso (coneIntegration S U h) ∧ QuasiIso (singularToSmoothCone S U)

def FormPairSquare (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (f : M → N) (hf : IsSmoothMap S T f) (hUV : Set.MapsTo f U V) : Prop :=
  formsRestriction T V ≫ formsPullback (inducedOpen S U) (inducedOpen T V)
      (mapOnOpen U V f hUV) (mapOnOpen_smooth S T U V f hf hUV) =
    formsPullback S T f hf ≫ formsRestriction S U

def formsConePullback (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (f : M → N) (hf : IsSmoothMap S T f) (hUV : Set.MapsTo f U V)
    (h : FormPairSquare S T U V f hf hUV) : relativeForms T V ⟶ relativeForms S U :=
  relativeConeMap _ _ (formsPullback S T f hf)
    (formsPullback (inducedOpen S U) (inducedOpen T V)
      (mapOnOpen U V f hUV) (mapOnOpen_smooth S T U V f hf hUV)) h

def pairSquareType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (f : M → N) (hf : IsSmoothMap S T f) (hUV : Set.MapsTo f U V),
    FormPairSquare S T U V f hf hUV

abbrev ComparisonFamily :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℤ),
    (relativeForms S U).homology q ≃ₗ[ℝ] Relative ℝ (openPair U) q

def IsComparison (E : ComparisonFamily.{u}) : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℤ)
    (h : IntegrationSquare S U) (x : (relativeForms S U).homology q),
    homologyMap (singularToSmoothCone S U) q (E S U q x) =
      homologyMap (coneIntegration S U h) q x

def IsNatural (E : ComparisonFamily.{u}) : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (f : M → N) (hf : IsSmoothMap S T f) (hUV : Set.MapsTo f U V)
    (h : FormPairSquare S T U V f hf hUV) (q : ℤ) (x : (relativeForms T V).homology q),
    E S U q (homologyMap (formsConePullback S T U V f hf hUV h) q x) =
      relativePullback ℝ (openPairMap S T U V f hf hUV) q (E T V q x)

/-- Forget the relative component before or after comparison, in every degree. -/
def IsProjectionCompatible (E : ComparisonFamily.{u}) : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℤ)
    (x : (relativeForms S U).homology q),
    homologyMap (restriction S) q (forgetRelative ℝ (openPair U) q (E S U q x)) =
      homologyMap (integrationMap S) q
        (homologyMap (relativeConeProjection (formsRestriction S U)) q x)

/-- The absolute class of the first component of a closed cone representative. -/
def IsForgetful (E : ComparisonFamily.{u}) : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℕ)
    (x : cycles (relativeForms S U) (q : ℤ))
    (ω : (calculus S).closed q) (_hω : ω.val = x.val.1),
    forgetRelative ℝ (openPair U) (q : ℤ)
        (E S U (q : ℤ) (cycleClass ℝ (relativeForms S U) (q : ℤ) x)) =
      comparisonValue S q (deRhamClassValue S q ω)

abbrev smoothChains (S : SmoothManifold n a M) := smoothOrdinaryComplex S

def openChainInclusion (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) :
    smoothChains (inducedOpen S U) ⟶ smoothChains S :=
  smoothOrdinaryMap (inducedOpen S U) S Subtype.val
    (P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U)

/-- A relative smooth cycle represented by a chain and its boundary in the open part. -/
structure SmoothRelativeCycle (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    (q : ℤ) where
  chain : (smoothChains S).X q
  boundary : (smoothChains (inducedOpen S U)).X (q + (-1))
  boundary_eq : (openChainInclusion S U).f (q + (-1)) boundary =
    (smoothChains S).d q (q + (-1)) chain

abbrev quotientChainMap (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) :
    smoothChains S ⟶ P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U) :=
  ordinaryInclusion S ≫ P202Specs.RelativeSingularChains.projection
    (P202Specs.SingularChains.ordinaryFunctor ℝ ℝ) (openPair U)

def relativeCycleType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℤ)
    (z : SmoothRelativeCycle S U q),
    ∃ z' : cycles (P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U)) q,
      z'.val = (quotientChainMap S U).f q z.chain

/-- Evaluation on a finite smooth chain by the degreewise integration cochain. -/
def integral (S : SmoothManifold n a M) (q : ℤ) (ω : (forms S).X q)
    (z : (smoothChains S).X q) : ℝ :=
  (show (smoothChains S).X q →ₗ[ℝ] ℝ from (integrationMap S).f q ω) z

def IsEvaluation (E : ComparisonFamily.{u}) : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℤ)
    (x : cycles (relativeForms S U) q) (z : SmoothRelativeCycle S U q)
    (z' : cycles (P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U)) q)
    (_hz : z'.val = (quotientChainMap S U).f q z.chain),
    relativeEval ℝ (openPair U) q (E S U q (cycleClass ℝ (relativeForms S U) q x))
        (cycleClass ℝ _ q z') =
      integral S q x.val.1 z.chain -
        integral (inducedOpen S U) (q + (-1)) x.val.2 z.boundary

/-- A closed form that vanishes on the open part represents the pair with second coordinate zero. -/
def IsVanishingComparison (E : ComparisonFamily.{u}) : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℕ)
    (ω : (calculus S).closed q)
    (_hω : (formsRestriction S U).f (q : ℤ) ω.val = 0),
    ∃ x : cycles (relativeForms S U) (q : ℤ), x.val = (ω.val, 0) ∧
      forgetRelative ℝ (openPair U) (q : ℤ)
        (E S U (q : ℤ) (cycleClass ℝ (relativeForms S U) (q : ℤ) x)) =
        comparisonValue S q (deRhamClassValue S q ω) ∧
      ∀ (z : SmoothRelativeCycle S U (q : ℤ))
        (z' : cycles (P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U)) (q : ℤ)),
        z'.val = (quotientChainMap S U).f (q : ℤ) z.chain →
        relativeEval ℝ (openPair U) (q : ℤ)
          (E S U (q : ℤ) (cycleClass ℝ (relativeForms S U) (q : ℤ) x))
          (cycleClass ℝ _ (q : ℤ) z') = integral S (q : ℤ) ω.val z.chain

def comparisonType : Prop :=
  ∃ E : ComparisonFamily.{u},
    IsComparison E ∧ IsNatural E ∧ IsProjectionCompatible E ∧ IsForgetful E ∧
      IsEvaluation E ∧ IsVanishingComparison E

def coneDifferentialType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℤ)
    (x : coneDegree (forms S) (forms (inducedOpen S U)) q),
    (relativeForms S U).d q (q + 1) x =
      ((forms S).d q (q + 1) x.1,
        degreeCast (forms (inducedOpen S U)) (show q = q + 1 + (-1) by omega)
          ((formsRestriction S U).f q x.1) -
        (forms (inducedOpen S U)).d (q + (-1)) (q + 1 + (-1)) x.2)

end Specs.Geo0702.Euler.RelativeIntegration
