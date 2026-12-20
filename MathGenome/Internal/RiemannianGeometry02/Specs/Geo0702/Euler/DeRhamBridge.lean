import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ExteriorCalculus
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Cohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Comparison.DeRhamRing

/-! Integration on the intrinsic Geo06 forms and comparison with the ordinary
singular cochains used by Geo0702. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Specs.Geo0702.Euler.DeRhamBridge

open CategoryTheory HomologicalComplex
open _root_.SmoothManifolds _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.DeRhamData
open P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison
open _root_.Specs.Geo0702.Euler.ExteriorCalculus
open _root_.Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open _root_.Geo0702.Cohomology.Spec (Absolute)

attribute [local irreducible] TangentData.smoothGermAlgebra TangentData.pointDerivations

universe u
variable {n m : ℕ} {a b c : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]

abbrev calculus (S : AtlasData.SmoothManifold n a M) := (canonicalCalculusValue S).val

def integration (S : AtlasData.SmoothManifold n a M) :
    IntegrationCochainData.IntegrationMap S (calculus S) :=
  Classical.choice (IntegrationCochain.integration_exists S (cotangentValue S)
    (formBundleValue S) (calculus S))

def integrateCochainValue (S : AtlasData.SmoothManifold n a M) (q : ℕ) :
    smoothFormValue S q →ₗ[ℝ] (smoothCochains S).X (q : ℤ) :=
  P202.DeRhamComparison.integrationInDegree S (integration S) q

/-- Ordinary real cohomology compared with the actual quotient of smooth forms.
The characterization below pins down the choice by every smooth simplex. -/
def comparisonValue (S : AtlasData.SmoothManifold n a M) :
    (q : ℕ) → deRhamValue S (q : ℤ) ≃ₗ[ℝ] Absolute ℝ (TopCat.of M) (q : ℤ) :=
  (P202.DeRhamComparison.deRhamComparison.1 S (cotangentValue S)
    (formBundleValue S) (calculus S)).choose

/-- The cup algebra constructed from the shared Alexander–Whitney product. -/
abbrev singularRing (X : TopCat.{u}) : P202Specs.CupProduct.CohomologyRing ℝ X :=
  (P202.CupProduct.naturalCupRing ℝ P202.EilenbergZilber.equivalence).ring X

abbrev cup (X : TopCat.{u}) := (singularRing X).product
abbrev externalCup {X Y : TopCat.{u}} :=
  @_root_.Geo0702.Cohomology.Spec.exterior ℝ _
    (P202.CupProduct.naturalCupRing ℝ P202.EilenbergZilber.equivalence) X Y

def integrationComparisonType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : AtlasData.SmoothManifold n a M),
    IsIntegrationComparison S (calculus S) (comparisonValue S)

def restrictComparisonType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : AtlasData.SmoothManifold n a M) (q : ℕ) (x : deRhamValue S (q : ℤ)),
    homologyMap (restriction S) (q : ℤ) (comparisonValue S q x) =
      P202.DeRhamComparison.smoothIntegrationCohomology S (integration S) q x

def simplexEvaluationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : AtlasData.SmoothManifold n a M) (q : ℕ) (ω : smoothFormValue S q) (σ : SmoothSimplex S q),
    evaluateSmoothCochain S (integrateCochainValue S q ω) σ =
      IntegrationCochainData.simplexIntegral S (cotangentValue S) ω.val (p104Simplex S σ)

def cochainStokesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : AtlasData.SmoothManifold n a M) (q : ℕ) (ω : smoothFormValue S q),
    integrateCochainValue S (q+1) (exteriorDerivativeValue S q ω) =
      (smoothCochains S).d (q : ℤ) ((q+1 : ℕ) : ℤ) (integrateCochainValue S q ω)

def cochainNaturalityType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : AtlasData.SmoothManifold n a M} {T : AtlasData.SmoothManifold m b N} (f : M → N) (hf : MapData.IsSmoothMap S T f) (q : ℕ) (ω : smoothFormValue T q),
    integrateCochainValue S q (pullbackValue f hf q ω) =
      (smoothCochainMap S T f hf).f (q : ℤ) (integrateCochainValue T q ω)

def naturalityType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : AtlasData.SmoothManifold n a M} {T : AtlasData.SmoothManifold m b N} (f : M → N) (hf : MapData.IsSmoothMap S T f) (q : ℕ) (x : deRhamValue T (q : ℤ)),
    comparisonValue S q (deRhamPullbackValue f hf (q : ℤ) x) =
      _root_.Geo0702.Cohomology.Spec.pullback ℝ (underlyingMap S T f hf) (q : ℤ)
        (comparisonValue T q x)

def gradedComparisonType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : AtlasData.SmoothManifold n a M),
    ∃ r : P202Specs.DeRhamRing.RingComparison S (calculus S) (singularRing (TopCat.of M)),
      r.degreewise = comparisonValue S

def wedgeCupType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : AtlasData.SmoothManifold n a M) (p q : ℕ)
      (x : deRhamValue S (p : ℤ)) (y : deRhamValue S (q : ℤ)),
    comparisonValue S (p+q) ((deRhamAlgebraValue S).val.mul (.ofNat p) (.ofNat q) x y) =
      cup (TopCat.of M) p q (comparisonValue S p x) (comparisonValue S q y)

def exteriorProductType : Prop :=
  ∀ {n m : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : AtlasData.SmoothManifold n a M} {T : AtlasData.SmoothManifold m b N} {P : AtlasData.SmoothManifold (n+m) c (M × N)} (hP : IsOrdinaryProduct S T P)
    (p q : ℕ) (α : (calculus S).closed p) (β : (calculus T).closed q),
    ∃ γ : (calculus P).closed (p+q),
      γ.val = exteriorProductValue hP α.val β.val ∧
      comparisonValue P (p+q) (deRhamClassValue P (p+q) γ) =
        externalCup p q (comparisonValue S p (deRhamClassValue S p α))
          (comparisonValue T q (deRhamClassValue T q β))

/-- The actual open submanifold and its smooth inclusion, with no compactness restriction. -/
abbrev openManifold (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M) :=
  _root_.SmoothManifolds.FiniteProperEmbedding.openSubmanifold S U U.isOpen

abbrev openInclusionSmooth (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M) :
    MapData.IsSmoothMap (openManifold S U) S Subtype.val :=
  P202.SmoothSingularComparison.smooth_openSubmanifold_inclusion S U U.isOpen

def openRestrictionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℕ)
      (x : deRhamValue S (q : ℤ)),
    comparisonValue (openManifold S U) q
        (deRhamPullbackValue Subtype.val (openInclusionSmooth S U) (q : ℤ) x) =
      _root_.Geo0702.Cohomology.Spec.pullback ℝ
        (underlyingMap (openManifold S U) S Subtype.val (openInclusionSmooth S U)) (q : ℤ)
        (comparisonValue S q x)

abbrev integrateCochainType := type_of% @integrateCochainValue
abbrev comparisonType := type_of% @comparisonValue

end Specs.Geo0702.Euler.DeRhamBridge
