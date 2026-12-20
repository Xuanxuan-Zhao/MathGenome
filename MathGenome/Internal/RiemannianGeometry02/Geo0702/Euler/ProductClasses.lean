import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ProductClasses
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.FiniteBetti
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DeRhamBridge
import Mathlib.LinearAlgebra.Contraction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geo0702.ProductClasses

open scoped DirectSum TensorProduct
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open P202Specs.SingularChains (ordinaryComplex)
open P202Specs.TopologicalKunneth (H TensorSummand TensorSum ordinaryExternal)
open _root_.Specs.Geo0702.Euler.ProductClasses
open _root_.Specs.Geo0702.Euler.DeRhamBridge (comparisonValue singularRing)
open _root_.Geo0702.Cohomology.Spec (eval)

open SmoothManifolds.AtlasData (SmoothManifold)
open _root_.Specs.Geo0702.Euler.ExteriorCalculus (deRhamValue deRhamClassValue)

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

private def evaluationEquiv (X : TopCat.{u}) (p : ℕ) :
    singularDegree X p ≃ₗ[ℝ] Module.Dual ℝ (H ℝ X p) :=
  LinearEquiv.ofBijective (eval ℝ X (p : ℤ))
    (P202.UniversalCoefficients.evaluation_bijective ℝ (ordinaryComplex ℝ ℝ X) (p : ℤ))

private def directSumDual {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] :
    Module.Dual ℝ (⨁ i, V i) ≃ₗ[ℝ] (∀ i, Module.Dual ℝ (V i)) where
  toFun f i := f.comp (DirectSum.lof ℝ ι V i)
  invFun f := DirectSum.toModule ℝ ι ℝ f
  left_inv f := LinearMap.ext fun x => (DirectSum.toModule.unique ℝ f x).symm
  right_inv f := by
    funext i
    apply LinearMap.ext
    intro x
    exact DirectSum.toModule_lof ℝ i x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def tensorEvaluation (X Y : TopCat.{u}) (p q : ℕ)
    [FiniteDimensional ℝ (H ℝ X p)] [FiniteDimensional ℝ (H ℝ Y q)] :
    singularDegree X p ⊗[ℝ] singularDegree Y q ≃ₗ[ℝ]
      Module.Dual ℝ (TensorSummand ℝ X Y (p, q)) :=
  (TensorProduct.congr (evaluationEquiv X p) (evaluationEquiv Y q)).trans
    (TensorProduct.dualDistribEquiv ℝ (H ℝ X p) (H ℝ Y q))

private theorem tensorEvaluation_tmul (X Y : TopCat.{u}) (p q : ℕ)
    [FiniteDimensional ℝ (H ℝ X p)] [FiniteDimensional ℝ (H ℝ Y q)]
    (a : singularDegree X p) (b : singularDegree Y q) (z : H ℝ X p) (w : H ℝ Y q) :
    tensorEvaluation X Y p q (a ⊗ₜ[ℝ] b) (z ⊗ₜ[ℝ] w) =
      eval ℝ X (p : ℤ) a z * eval ℝ Y (q : ℤ) b w := by
  simp only [tensorEvaluation, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.dualDistribEquiv_tmul_tmul]
  exact mul_comm _ _

theorem exteriorMap_lof (X Y : TopCat.{u}) (k : ℕ) (i : Diagonal k)
    (a : singularDegree X i.val.1) (b : singularDegree Y i.val.2) :
    singularExteriorMap X Y k (DirectSum.lof ℝ _ _ i (a ⊗ₜ[ℝ] b)) =
      i.property ▸ _root_.Specs.Geo0702.Euler.DeRhamBridge.externalCup i.val.1 i.val.2 a b := by
  rcases i with ⟨⟨p, q⟩, hi⟩
  change p + q = k at hi
  subst k
  unfold singularExteriorMap
  rw [DirectSum.toModule_lof]
  rfl

/-- The exterior cup is an isomorphism when the real homology groups of
both factors are finite dimensional. -/
theorem singularExterior_bijective (X Y : TopCat.{u})
    [∀ p : ℕ, FiniteDimensional ℝ (H ℝ X p)] [∀ q : ℕ, FiniteDimensional ℝ (H ℝ Y q)]
    (k : ℕ) : Function.Bijective (singularExteriorMap X Y k) := by
  obtain ⟨P, T, ⟨s⟩, _⟩ := P202.TopologicalKunneth.kunneth.{0,u} ℝ
  let homologyEquiv := LinearEquiv.ofBijective (s.α X Y k)
    ⟨s.injective_α X Y k, P202.DeRhamRing.fieldKunneth_surjective ℝ P T s X Y k⟩
  let e := (evaluationEquiv (productSpace X Y) k).trans
    (homologyEquiv.dualMap.trans (directSumDual (fun i : Diagonal k =>
      TensorSummand ℝ X Y i.val)))
  let d := (DirectSum.congrLinearEquiv
    (fun i : Diagonal k => tensorEvaluation X Y i.val.1 i.val.2)).trans
      (DirectSum.linearEquivFunOnFintype ℝ (Diagonal k) _)
  have he : e.toLinearMap.comp (singularExteriorMap X Y k) = d.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    apply TensorProduct.ext'
    intro a b
    funext j
    apply TensorProduct.ext'
    intro z w
    change eval ℝ (productSpace X Y) (k : ℤ)
        (singularExteriorMap X Y k (DirectSum.lof ℝ _ _ i (a ⊗ₜ[ℝ] b)))
        (s.α X Y k (DirectSum.lof ℝ _ _ j (z ⊗ₜ[ℝ] w))) =
      (DirectSum.lmap (fun l : Diagonal k => (tensorEvaluation X Y l.val.1 l.val.2).toLinearMap)
        (DirectSum.lof ℝ _ _ i (a ⊗ₜ[ℝ] b))) j (z ⊗ₜ[ℝ] w)
    rw [DirectSum.lmap_lof, exteriorMap_lof]
    let shuffle := P202.EilenbergZilber.externalProductData.{0,u} ℝ
    have hα : s.α X Y k (DirectSum.lof ℝ _ _ j (z ⊗ₜ[ℝ] w)) =
        j.property ▸ ordinaryExternal ℝ shuffle X Y j.val.1 j.val.2 (z ⊗ₜ[ℝ] w) := by
      rcases j with ⟨⟨r, t⟩, hj⟩
      change r + t = k at hj
      subst k
      have hShuffle : ordinaryExternal ℝ s.external X Y r t =
          ordinaryExternal ℝ shuffle X Y r t := by
        unfold ordinaryExternal
        rw [P202.DeRhamRing.externalProduct_map_unique ℝ s.external shuffle]
      exact (s.α_external X Y r t z w).trans (LinearMap.congr_fun hShuffle _)
    rw [hα]
    rcases i with ⟨⟨p, q⟩, hi⟩
    change p + q = k at hi
    subst k
    let i : Diagonal (p + q) := ⟨(p, q), rfl⟩
    change _ =
      (DirectSum.lof ℝ _ (fun l : Diagonal (p + q) =>
        Module.Dual ℝ (TensorSummand ℝ X Y l.val)) i
          (tensorEvaluation X Y p q (a ⊗ₜ[ℝ] b))) j (z ⊗ₜ[ℝ] w)
    by_cases hj : j = i
    · subst j
      rw [DirectSum.lof_apply, tensorEvaluation_tmul]
      exact P202.DeRhamRing.externalCup_evaluation ℝ p q shuffle
        (singularRing (productSpace X Y)) a b z w
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj, LinearMap.zero_apply]
      exact P202.DeRhamRing.externalCup_evaluation_offDiagonal ℝ p q shuffle
        (singularRing (productSpace X Y)) a b j hj z w
  have hMap : singularExteriorMap X Y k = (d.trans e.symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply e.injective
    exact (LinearMap.congr_fun he x).trans (e.apply_symm_apply (d x)).symm
  rw [hMap]
  exact (d.trans e.symm).bijective

theorem singularProductIso : SingularProductIsoType.{u} := by
  intro n M _ _ S g k
  obtain ⟨_, hfin, _⟩ := Geo0702.FiniteBetti.finiteBetti S g
  let (p : ℕ) : FiniteDimensional ℝ (H ℝ (TopCat.of M) p) := (hfin (p : ℤ)).2.1
  exact singularExterior_bijective (TopCat.of M) (TopCat.of M) k

theorem deRhamProductIso : DeRhamProductIsoType.{u} := by
  intro n M _ _ S g P _ k
  exact (comparisonValue P k).symm.bijective.comp
    ((singularProductIso S g k).comp (comparisonSum S k).bijective)

private theorem comparisonSum_lof_tmul {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (p q : ℕ)
    (a : deRhamValue S (p : ℤ)) (b : deRhamValue S (q : ℤ)) :
    comparisonSum S (p + q)
      (DirectSum.lof ℝ _ _ (⟨(p, q), rfl⟩ : Diagonal (p + q)) (a ⊗ₜ[ℝ] b)) =
    DirectSum.lof ℝ _ _ (⟨(p, q), rfl⟩ : Diagonal (p + q))
      (comparisonValue S p a ⊗ₜ[ℝ] comparisonValue S q b) := by
  change DirectSum.lmap (fun i : Diagonal (p + q) => TensorProduct.map
    (comparisonValue S i.val.1).toLinearMap (comparisonValue S i.val.2).toLinearMap) _ = _
  rw [DirectSum.lmap_lof, TensorProduct.map_tmul]
  rfl

set_option maxHeartbeats 3500000 in
theorem deRhamProductRepresentatives : DeRhamProductRepresentativesType.{u} := by
  intro n M topM S P hP p q α β
  obtain ⟨γ, hγ, he⟩ := @Geo0702.Euler.DeRhamBridge.exteriorProduct
    n n .euclidean .euclidean .euclidean M M topM topM S S P hP p q α β
  refine ⟨γ, hγ, (comparisonValue P (p + q)).injective ?_⟩
  let a := deRhamClassValue S p α
  let b := deRhamClassValue S q β
  let i : Diagonal (p + q) := ⟨(p, q), rfl⟩
  let t : deRhamTensorSum S (p + q) := DirectSum.lof ℝ _ _ i (a ⊗ₜ[ℝ] b)
  let F := singularExteriorMap (TopCat.of M) (TopCat.of M) (p + q)
  let v := F (comparisonSum S (p + q) t)
  have hcomp : comparisonValue P (p + q) (deRhamExteriorMap S P (p + q) t) = v :=
    (comparisonValue P (p + q)).apply_symm_apply v
  refine hcomp.trans ((congrArg F (comparisonSum_lof_tmul S p q a b)).trans ?_)
  exact (exteriorMap_lof (TopCat.of M) (TopCat.of M) (p + q) i
    (comparisonValue S p a) (comparisonValue S q b)).trans he.symm

end Geo0702.ProductClasses
