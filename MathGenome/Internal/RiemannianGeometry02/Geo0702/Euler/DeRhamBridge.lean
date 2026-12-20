import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DeRhamBridge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geo0702.Euler.DeRhamBridge

open CategoryTheory HomologicalComplex
open SmoothManifolds (ModelKind differential differential_spec)
open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.MapData (IsSmoothMap)
open P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison
open P202Specs.AlexanderWhitney (firstProjection secondProjection)
open Specs.Geo0702.Euler.DeRhamBridge
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo06.DeRhamComplex (Pullback)
open SmoothManifolds.DeRhamData (IsCohomologyPullback)

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

def comparison : comparisonType.{u} := @comparisonValue
def integrateCochain : integrateCochainType.{u} := @integrateCochainValue

theorem integrationComparison : integrationComparisonType.{u} := by
  intro n a M _ S
  exact (P202.DeRhamComparison.deRhamComparison.1 S (cotangentValue S)
    (formBundleValue S) (calculus S)).choose_spec

theorem restrictComparison : restrictComparisonType.{u} := by
  intro n a M _ S q x
  obtain ⟨ω, rfl⟩ := ((calculus S).boundaries q).mkQ_surjective x
  exact (P202.DeRhamComparison.isIntegrationClass_iff S (integration S) ω _).mp
    ((integrationComparison S).2 q ω)

theorem simplexEvaluation : simplexEvaluationType.{u} := by
  intro n a M _ S q ω σ
  exact P202.DeRhamComparison.integrationInDegree_evaluation S (integration S) ω σ

theorem cochainStokes : cochainStokesType.{u} := by
  intro n a M _ S q ω
  exact P202.DeRhamComparison.integrationInDegree_commutes S (integration S) q ω

theorem cochainNaturality : cochainNaturalityType.{u} := by
  intro n m a b M N _ _ S T f hf q ω
  apply P202.DeRhamComparison.smoothCochain_ext S
  intro σ
  rw [P202.DeRhamComparison.evaluateSmoothCochain_pullback, simplexEvaluation,
    simplexEvaluation, P202.DeRhamComparison.p104Simplex_map]
  exact SmoothManifolds.IntegrationCochain.naturality S T (cotangentValue S)
    (cotangentValue T) f hf (differential S T f hf) (differential_spec S T f hf)
    ω.val (formBundleValue T q) (((calculus T).mem_forms q ω.val).mp ω.property)
    (p104Simplex S σ) (SmoothManifolds.SmoothSingular.smooth_postcompose hf
      (p104Simplex S σ).property)

section Maps

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}

private theorem cohomologyPullback_represents (f : M → N) (hf : IsSmoothMap S T f) :
    IsCohomologyPullback (cotangentValue S) (formBundleValue S)
      (calculus S) (calculus T) f (differential S T f hf)
      (fun q => deRhamPullbackValue f hf (q : ℤ)) := by
  intro q α
  let F := Geo06.DeRhamComplex.pullback (canonicalCalculusValue S)
    (canonicalCalculusValue T) f hf
  exact ⟨F.closed q α, F.forms_apply q α.val, Geo06.DeRhamComplex.pullback_class F q α⟩

end Maps

theorem naturality : naturalityType.{u} := by
  intro n m a b M N _ _ S T f hf q x
  exact P202.DeRhamRing.deRhamRing.1.2 S T (cotangentValue S) (cotangentValue T)
    (formBundleValue S) (formBundleValue T) (calculus S) (calculus T)
    (comparisonValue S) (comparisonValue T) (integrationComparison S) (integrationComparison T)
    f hf (differential S T f hf) (differential_spec S T f hf)
    (fun k => deRhamPullbackValue f hf (k : ℤ)) (cohomologyPullback_represents f hf) q x

theorem openRestriction : openRestrictionType.{u} := by
  intro n a M _ S U q x
  exact naturality Subtype.val (openInclusionSmooth S U) q x

section Products

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

/-- The ring comparison specializes to the particular natural singular cup
algebra used by Geo0702. -/
private theorem comparison_multiplicative (S : SmoothManifold n a M)
    (μ : (calculus S).GradedProduct) (hμ : (calculus S).IsGradedProduct μ)
    (p q : ℕ) (x : (calculus S).Cohomology p) (y : (calculus S).Cohomology q) :
    comparisonValue S (p+q) (μ.mul p q x y) =
      cup (TopCat.of M) p q (comparisonValue S p x) (comparisonValue S q y) :=
  let h := P202.DeRhamComparison.deRhamComparison
  let U := P202.CupProduct.naturalCupRing ℝ P202.EilenbergZilber.equivalence
  P202.DeRhamRing.comparison_mul_boundary_reduction h U
    (P202.DeRhamRing.comparison_mul_euclidean h U) S (cotangentValue S) (formBundleValue S)
      (calculus S) μ hμ (comparisonValue S) (integrationComparison S) p q x y

theorem gradedComparison : gradedComparisonType.{u} := by
  intro n a M _ S
  let A := P202.DeRhamRing.intrinsicFormsAlgebra S (calculus S)
  exact ⟨P202.DeRhamRing.ringComparisonOfMultiplicative S (calculus S) A
    (singularRing (TopCat.of M)) (comparisonValue S) (integrationComparison S)
    (comparison_multiplicative S A.product A.laws), rfl⟩

set_option maxHeartbeats 8000000 in
private theorem wedgeProducts_agree (S : SmoothManifold n a M)
    {C : SmoothManifolds.BundleOperationsData.CotangentBundle S}
    {B : ∀ k, SmoothManifolds.ExteriorData.FormBundle C k}
    (K : SmoothManifolds.DeRhamData.Calculus C B)
    (A : Specs.Geo06.DeRhamAlgebra.CohomologyAlgebra K)
    (hA : Specs.Geo06.DeRhamAlgebra.IsCohomologyAlgebra A)
    (μ : K.GradedProduct) (hμ : K.ProductRepresentatives μ)
    (p q : ℕ) (x : K.Cohomology p) (y : K.Cohomology q) :
    A.mul (.ofNat p) (.ofNat q) x y = μ.mul p q x y := by
  have hPx : Function.Surjective (K.classOf p) := (K.boundaries p).mkQ_surjective
  have hQy : Function.Surjective (K.classOf q) := (K.boundaries q).mkQ_surjective
  obtain ⟨α, rfl⟩ := hPx x
  obtain ⟨β, rfl⟩ := hQy y
  obtain ⟨γ, hγ, hγclass⟩ := hA.wedge_class p q α β
  obtain ⟨δ, hδ, hδclass⟩ := hμ p q α β
  have h : γ = δ := Subtype.ext (Subtype.ext (hγ.trans hδ.symm))
  exact hγclass.trans ((congrArg (K.classOf (p+q)) h).trans hδclass.symm)

theorem wedgeCup : wedgeCupType.{u} := by
  intro n a M _ S p q x y
  let A := P202.DeRhamRing.intrinsicFormsAlgebra S (calculus S)
  let W := deRhamAlgebraValue S
  have h := wedgeProducts_agree S (calculus S) W.val W.property
    A.product A.laws.2.2.2.2.1 p q x y
  exact (congrArg (comparisonValue S (p+q)) h).trans
    (comparison_multiplicative S A.product A.laws p q x y)

end Products

set_option maxHeartbeats 8000000 in
theorem exteriorProduct : Specs.Geo0702.Euler.DeRhamBridge.exteriorProductType.{u} := by
  intro n m a b c M N _ _ S T P hP p q α β
  let F := Geo06.DeRhamComplex.pullback (canonicalCalculusValue P)
    (canonicalCalculusValue S) Prod.fst hP.1.1
  let G := Geo06.DeRhamComplex.pullback (canonicalCalculusValue P)
    (canonicalCalculusValue T) Prod.snd hP.1.2.1
  obtain ⟨γ, hγ, hγclass⟩ :=
    (deRhamAlgebraValue P).property.wedge_class p q (F.closed p α) (G.closed q β)
  refine ⟨γ, Subtype.ext hγ, ?_⟩
  have hF := Geo06.DeRhamComplex.pullback_class F p α
  have hG := Geo06.DeRhamComplex.pullback_class G q β
  have hfst := naturality Prod.fst hP.1.1 p (deRhamClassValue S p α)
  have hsnd := naturality Prod.snd hP.1.2.1 q (deRhamClassValue T q β)
  change comparisonValue P (p+q) ((calculus P).classOf (p+q) γ) =
    cup (TopCat.of (M × N)) p q
      (Cohomology.Spec.pullback ℝ (firstProjection (TopCat.of M) (TopCat.of N)) (p : ℤ)
        (comparisonValue S p (deRhamClassValue S p α)))
      (Cohomology.Spec.pullback ℝ (secondProjection (TopCat.of M) (TopCat.of N)) (q : ℤ)
        (comparisonValue T q (deRhamClassValue T q β)))
  change comparisonValue P p (F.cohomologyValue p ((calculus S).classOf p α)) = _ at hfst
  change comparisonValue P q (G.cohomologyValue q ((calculus T).classOf q β)) = _ at hsnd
  have hfstMap : underlyingMap P S Prod.fst hP.1.1 =
      firstProjection (TopCat.of M) (TopCat.of N) := rfl
  have hsndMap : underlyingMap P T Prod.snd hP.1.2.1 =
      secondProjection (TopCat.of M) (TopCat.of N) := rfl
  rw [hF, hfstMap] at hfst
  rw [hG, hsndMap] at hsnd
  have hcup := wedgeCup P p q ((calculus P).classOf p (F.closed p α))
    ((calculus P).classOf q (G.closed q β))
  exact (congrArg (comparisonValue P (p+q)) hγclass.symm).trans
    (hcup.trans (congrArg₂ (fun x y => cup (TopCat.of (M × N)) p q x y) hfst hsnd))

end Geo0702.Euler.DeRhamBridge
