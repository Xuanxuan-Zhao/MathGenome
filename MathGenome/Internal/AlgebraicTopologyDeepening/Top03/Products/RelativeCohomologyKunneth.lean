import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeCohomologyKunneth
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.AbsoluteProductAlgebra
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeExternalProducts
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.DualTensor
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.AlgebraCore.P103.Ch11.VanishingAndFlatness

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeHomologyKunneth
/-! The field cohomology Künneth isomorphism from the relative homology sequence. -/

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct
open P202Specs.RelativeSingularChains (Pair ordinary)
open P202Specs.RelativeCupProduct (HR relativePullback forget)
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open P202Specs.TopologicalKunneth (TailDiagonal)
open Top03.Products.Expected (productPairMap)
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct)
open Top03Specs.RelativeHomologyKunneth
open Top03Specs.RelativeCohomologyKunneth
open Top03Specs.RelativeExternalProducts (kronecker)
open P103.Specs.Ch11.ExtTorDefinitions (TorMaps)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Top03.Products

universe u v

/-- Restriction to the summands, inverted by the universal property of the direct sum. -/
private def directSumDual (k : Type*) [CommRing k] {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] :
    Module.Dual k (⨁ i, V i) ≃ₗ[k] (∀ i, Module.Dual k (V i)) where
  toFun f i := f.comp (DirectSum.lof k ι V i)
  invFun f := DirectSum.toModule k ι k f
  left_inv f := LinearMap.ext fun x => (DirectSum.toModule.unique k f x).symm
  right_inv f := by
    funext i
    apply LinearMap.ext
    intro x
    exact DirectSum.toModule_lof k i x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k : Type u) [Field k]

private theorem torSum_subsingleton (M : Models.{u,v} k)
    (T : TorMaps.{u,max u v,max u v} k 1) (P Q : Pair.{v}) (n : ℕ) :
    Subsingleton (TorSum k M T P Q n) := by
  let (i : TailDiagonal n) : Subsingleton (TorSummand k M P Q i.val) :=
    P103.Ch11.VanishingAndFlatness.tor_left_flat k _ (H k Q i.val.2)
      (P103.Ch02.FlatnessTests.projective_flat k (H k Q i.val.2) inferInstance)
      (M P i.val.1).val (M P i.val.1).property 0
  unfold TorSum
  infer_instance

private def homologyEquiv {M : Models.{u,v} k} {T : TorMaps.{u,max u v,max u v} k 1}
    (s : NaturalSequence k M T) (P Q : OpenPair.{v}) (n : ℕ) :
    TensorSum k P.val Q.val n ≃ₗ[k] H k (unionPair P.val Q.val) n := by
  apply LinearEquiv.ofBijective (s.α P Q n)
  refine ⟨s.injective_α P Q n, ?_⟩
  let _ := torSum_subsingleton k M T P.val Q.val n
  intro z
  exact (s.exact P Q n z).mp (Subsingleton.elim _ _)

private def kroneckerEquiv (P : Pair.{v}) (n : ℕ) :
    HR k P n ≃ₗ[k] Module.Dual k (H k P n) :=
  LinearEquiv.ofBijective (kronecker k P n)
    (P202.UniversalCoefficients.evaluation_bijective k (ordinary k k P) (n : ℤ))

private def summandEquiv (P Q : Pair.{v}) (h : FiniteFactor k P Q) (i : ℕ × ℕ) :
    CohomologySummand k P Q i ≃ₗ[k] Module.Dual k (TensorSummand k P Q i) :=
  (TensorProduct.congr (kroneckerEquiv k P i.1) (kroneckerEquiv k Q i.2)).trans
    (LinearEquiv.ofBijective (TensorProduct.dualDistrib k (H k P i.1) (H k Q i.2))
      (dualDistrib_bijective k _ _ (h.imp (fun hP => hP i.1) (fun hQ => hQ i.2))))

private theorem crossSum_lof (P Q : OpenPair.{v}) (n : ℕ) (i : Diagonal n)
    (x : CohomologySummand k P.val Q.val i.val) :
    crossSum k P Q n (DirectSum.lof k _ _ i x) =
      i.property ▸ (Top03Specs.CohomologyCrossProduct.product k P.val Q.val P.property
        Q.property i.val.1 i.val.2 x : HR k (unionPair P.val Q.val) (i.val.1 + i.val.2)) := by
  unfold crossSum
  rw [DirectSum.toModule_lof]
  rcases i with ⟨⟨p, q⟩, h⟩
  change p + q = n at h
  subst n
  rfl

private theorem alpha_lof {M : Models.{u,v} k} {T : TorMaps.{u,max u v,max u v} k 1}
    (s : NaturalSequence k M T) (P Q : OpenPair.{v}) (n : ℕ) (i : Diagonal n)
    (x : TensorSummand k P.val Q.val i.val) :
    s.α P Q n (DirectSum.lof k _ _ i x) =
      i.property ▸ homologyCrossProduct k P.val Q.val i.val.1 i.val.2 x := by
  rcases i with ⟨⟨p, q⟩, h⟩
  change p + q = n at h
  subst n
  exact LinearMap.congr_fun (s.α_product P Q p q) x

private theorem crossSum_natural {P P' Q Q' : OpenPair.{v}}
    (f : P.val ⟶ P'.val) (g : Q.val ⟶ Q'.val) (n : ℕ) :
    (relativePullback k (productPairMap f g).unionMap n).comp (crossSum k P' Q' n) =
      (crossSum k P Q n).comp (pullbackSum k f g n) := by
  apply DirectSum.linearMap_ext
  intro i
  rcases i with ⟨⟨p, q⟩, h⟩
  change p + q = n at h
  subst n
  apply TensorProduct.ext'
  intro a b
  let i : Diagonal (p + q) := ⟨(p, q), rfl⟩
  change (relativePullback k (productPairMap f g).unionMap (p + q))
      (crossSum k P' Q' (p + q) (DirectSum.lof k _ _ i (a ⊗ₜ[k] b))) =
    crossSum k P Q (p + q) (pullbackSum k f g (p + q) (DirectSum.lof k _ _ i (a ⊗ₜ[k] b)))
  rw [pullbackSum, DirectSum.lmap_lof, TensorProduct.map_tmul, crossSum_lof, crossSum_lof]
  exact relativeExternalProducts.cohomology_natural k f g
    P.property Q.property P'.property Q'.property p q a b

private theorem crossSum_bijective {M : Models.{u,v} k}
    {T : TorMaps.{u,max u v,max u v} k 1}
    (s : NaturalSequence k M T) (P Q : OpenPair.{v}) (h : FiniteFactor k P.val Q.val) (n : ℕ) :
    Function.Bijective (crossSum k P Q n) := by
  let e := (kroneckerEquiv k (unionPair P.val Q.val) n).trans
    ((homologyEquiv k s P Q n).dualMap.trans
      (directSumDual k (fun i : Diagonal n => TensorSummand k P.val Q.val i.val)))
  let d := (DirectSum.congrLinearEquiv
    (fun i : Diagonal n => summandEquiv k P.val Q.val h i.val)).trans
      (DirectSum.linearEquivFunOnFintype k (Diagonal n) _)
  -- Only the matching bidegree can contribute to evaluation on a tensor generator.
  have he : e.toLinearMap.comp (crossSum k P Q n) = d.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    apply TensorProduct.ext'
    intro a b
    funext j
    apply TensorProduct.ext'
    intro x y
    change kronecker k (unionPair P.val Q.val) n
      (crossSum k P Q n (DirectSum.lof k _ _ i (a ⊗ₜ[k] b)))
      (s.α P Q n (DirectSum.lof k _ _ j (x ⊗ₜ[k] y))) =
      (DirectSum.lmap (fun l : Diagonal n => (summandEquiv k P.val Q.val h l.val).toLinearMap)
        (DirectSum.lof k _ _ i (a ⊗ₜ[k] b))) j (x ⊗ₜ[k] y)
    rw [DirectSum.lmap_lof]
    rcases i with ⟨⟨p, q⟩, hi⟩
    change p + q = n at hi
    subst n
    rw [crossSum_lof, alpha_lof]
    by_cases hj : j = (⟨(p, q), rfl⟩ : Diagonal (p + q))
    · subst j
      rw [DirectSum.lof_apply]
      change _ = (summandEquiv k P.val Q.val h (p, q) (a ⊗ₜ[k] b)) (x ⊗ₜ[k] y)
      simp only [summandEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        LinearEquiv.ofBijective_apply, dualDistrib_tmul]
      exact relativeExternalProducts.pairing.matching k P.val Q.val
        P.property Q.property p q a b x y
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj, LinearMap.zero_apply]
      rcases j with ⟨⟨r, t⟩, hj'⟩
      exact relativeExternalProducts.pairing.offDiagonal k P.val Q.val
        P.property Q.property p q r t hj' (fun hrt => hj (Subtype.ext hrt)) a b x y
  have hc : crossSum k P Q n = (d.trans e.symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply e.injective
    exact (LinearMap.congr_fun he x).trans (e.apply_symm_apply (d x)).symm
  rw [hc]
  exact (d.trans e.symm).bijective

section Absolute

open Top03Specs.AbsoluteProductAlgebra

local instance productCohomologyGradedRing (X : TopCat.{v}) : DirectSum.GRing (P202Specs.CupProduct.H k X) :=
  ((cupRing k).ring X).gradedRing

local instance productCohomologyGradedAlgebra (X : TopCat.{v}) :
    DirectSum.GAlgebra k (P202Specs.CupProduct.H k X) :=
  ((cupRing k).ring X).algebra

private theorem crossGrade_bijective (X Y : TopCat.{v})
    (h : ∀ n, Function.Bijective
      (crossSum k ⟨emptyPair X, empty_open X⟩ ⟨emptyPair Y, empty_open Y⟩ n))
    (n : ℕ) : Function.Bijective (crossGrade k X Y n) := by
  let P : OpenPair.{v} := ⟨emptyPair X, empty_open X⟩
  let Q : OpenPair.{v} := ⟨emptyPair Y, empty_open Y⟩
  let d := DirectSum.congrLinearEquiv (fun i : Diagonal n =>
    TensorProduct.congr (emptyCohomology k X i.val.1).symm (emptyCohomology k Y i.val.2).symm)
  have hForget : Function.Bijective (forget k (unionPair P.val Q.val) n) := by
    change Function.Bijective
      (forget k (unionPair (emptyPair X) (emptyPair Y)) n)
    rw [show unionPair (emptyPair X) (emptyPair Y) = emptyPair (productSpace X Y) from emptyUnion X Y,
      ← emptyCohomology_quotient k (productSpace X Y) n]
    exact (emptyCohomology k (productSpace X Y) n).bijective
  have he : crossGrade k X Y n =
      (forget k (unionPair P.val Q.val) n).comp ((crossSum k P Q n).comp d.toLinearMap) := by
    apply DirectSum.linearMap_ext
    intro i
    rcases i with ⟨⟨p, q⟩, hi⟩
    change p + q = n at hi
    subst n
    apply LinearMap.ext
    intro x
    let i : Diagonal (p + q) := ⟨(p, q), rfl⟩
    change crossGrade k X Y (p + q) (DirectSum.lof k _ _ i x) =
      forget k (unionPair P.val Q.val) (p + q)
        (crossSum k P Q (p + q) (d.toLinearMap (DirectSum.lof k _ _ i x)))
    rw [show d.toLinearMap = DirectSum.lmap (fun l : Diagonal (p + q) =>
      TensorProduct.map (emptyCohomology k X l.val.1).symm.toLinearMap
        (emptyCohomology k Y l.val.2).symm.toLinearMap) from rfl]
    rw [DirectSum.lmap_lof, crossSum_lof, crossGrade, DirectSum.toModule_lof]
    rfl
  rw [he]
  exact hForget.comp ((h n).comp d.bijective)

private theorem absoluteEquiv (X Y : TopCat.{v})
    (h : ∀ n, Function.Bijective
      (crossSum k ⟨emptyPair X, empty_open X⟩ ⟨emptyPair Y, empty_open Y⟩ n)) :
    Absolute.IsGradedEquivalence k X Y := by
  obtain ⟨A⟩ := absoluteProductAlgebra k X Y
  let _ := A.gradedRing
  let _ := A.algebra
  let e := DirectSum.congrLinearEquiv (fun n =>
    LinearEquiv.ofBijective (crossGrade k X Y n) (crossGrade_bijective k X Y h n))
  have he : e.toLinearMap = crossTotal k X Y := rfl
  have hb : Function.Bijective (A.crossAlgHom k) := by
    change Function.Bijective (crossTotal k X Y)
    rw [← he]
    exact e.bijective
  refine ⟨A, AlgEquiv.ofBijective (A.crossAlgHom k) hb, rfl, ?_⟩
  intro n x
  change crossTotal k X Y (DirectSum.of _ n x) = _
  exact DirectSum.lmap_of (crossGrade k X Y) n x

end Absolute

theorem relativeCohomologyKunneth_conditional
    (homology : relativeHomologyKunneth_type.{u,v}) : relativeCohomologyKunneth_type.{u,v} := by
  intro k _
  obtain ⟨M, T, ⟨s⟩, _⟩ := homology k
  refine ⟨crossSum_bijective k s, fun f g n => crossSum_natural k f g n, ?_⟩
  intro X Y h
  exact absoluteEquiv k X Y (crossSum_bijective k s _ _ h)

end Top03.Products

universe v8_closure_b73d777f10e5200e_u0 v8_closure_b73d777f10e5200e_u1
theorem _root_.«Top03».«Products».«relativeCohomologyKunneth» : _root_.«Top03Specs».«RelativeCohomologyKunneth».«relativeCohomologyKunneth_type».{v8_closure_b73d777f10e5200e_u0, v8_closure_b73d777f10e5200e_u1} :=
  @_root_.«Top03».«Products».«relativeCohomologyKunneth_conditional».{v8_closure_b73d777f10e5200e_u0, v8_closure_b73d777f10e5200e_u1} (@_root_.«Top03».«Products».«relativeHomologyKunneth».{v8_closure_b73d777f10e5200e_u0, v8_closure_b73d777f10e5200e_u1})
