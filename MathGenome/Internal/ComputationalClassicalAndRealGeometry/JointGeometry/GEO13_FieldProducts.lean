import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.WhiteheadSubcomplexRetraction
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.WedgeHomology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FieldProducts
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.TopologicalKunneth
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory HomologicalComplex Opposite Topology Set
open scoped DirectSum TensorProduct

universe u w

namespace JointGeometry.FieldProducts

open Homology.Specs
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open P202Specs.GoodPairQuotient (Data quotientPair quotientPairMap)
open P202Specs.RelativeSingularChains (projection)
open P202Specs.SingularChains (ordinaryFunctor)
open P202Specs.RelativeCupProduct (relativePullback)
open P202.Homology.CoefficientExtension (ordinaryRelativeHomologyMap_isIso_iff)
open Top03Specs.RelativeCohomologyKunneth (crossSum)
open Top03Specs.RelativeHomologyKunneth (OpenPair)
open Top03Specs.HomologyCrossProduct (unionPair)
open P202.GoodPairQuotient (enlargePairMap neighborhoodExcision)
open P202Specs.WedgeHomology (BasedSpace)
open P202.Cellular (StrongDeformationRetracts)
open Top03Specs.AbsoluteProductAlgebra (crossGrade)
open JointGeometry.FieldProducts.Specs (FiniteFactor pointPair wedgePair BasedCohomologySum)

open private crossSum_lof from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
open private forget_pullback from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.CohomologyCrossProduct

open private directSumDual from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth

variable (K : Type u) [Field K]

private theorem productCross_lof (X Y : TopCat.{w}) (p q : ℕ)
    (a : HC K X p) (b : HC K Y q) :
    crossGrade K X Y (p + q) (DirectSum.lof K (Diagonal (p + q))
      (fun i => Top03Specs.AbsoluteProductAlgebra.Bidegree K X Y i.val) ⟨(p,q), rfl⟩ (a ⊗ₜ[K] b)) =
      cohomologyCross K X Y p q a b := by
  unfold crossGrade
  rw [DirectSum.toModule_lof]
  exact Top03.Products.absoluteCross_cup K X Y p q a b

section HomologyProduct

open P202Specs.TopologicalKunneth
  (Models TensorSum TorSum TorSummand TailDiagonal NaturalSequence ordinaryExternal)
open P103.Specs.Ch11.ExtTorDefinitions (TorMaps)

private theorem torSum_zero_field (M : Models.{u,w} K)
    (T : TorMaps.{u,max u w,max u w} K 1) (X Y : TopCat.{w}) (n : ℕ) :
    Subsingleton (TorSum K M T X Y n) := by
  have hi (i : TailDiagonal n) : Subsingleton (TorSummand K M X Y i.val) :=
    P103.Ch11.VanishingAndFlatness.tor_left_flat K _
      (P202Specs.TopologicalKunneth.H K Y i.val.2)
      (P103.Ch02.FlatnessTests.projective_flat K _ inferInstance)
      (M X i.val.1).val (M X i.val.1).property 0
  unfold TorSum
  let (i : TailDiagonal n) : Zero (TorSummand K M X Y i.val) :=
    (inferInstance : AddCommGroup (TorSummand K M X Y i.val)).toZero
  change Subsingleton (Π₀ i : TailDiagonal n, TorSummand K M X Y i.val)
  exact ⟨fun x y => DFinsupp.ext (fun i => (hi i).elim (x i) (y i))⟩

private def homologyProductEquiv {M : Models.{u,w} K}
    {T : TorMaps.{u,max u w,max u w} K 1} (s : NaturalSequence K M T)
    (X Y : TopCat.{w}) (n : ℕ) :
    TensorSum K X Y n ≃ₗ[K] H K (productSpace X Y) n := by
  refine LinearEquiv.ofBijective (s.α X Y n) ⟨s.injective_α X Y n, ?_⟩
  let _ := torSum_zero_field K M T X Y n
  intro z
  exact (s.exact X Y n z).mp (Subsingleton.elim _ _)

private theorem productKronecker (X Y : TopCat.{w}) (p q : ℕ)
    (e : P202Specs.EilenbergZilber.ExternalProduct.{u,w} K)
    (a : HC K X p) (b : HC K Y q) (z : H K X p) (t : H K Y q) :
    kronecker K (productSpace X Y) ((p + q : ℕ) : ℤ)
      (cohomologyCross K X Y p q a b)
      (ordinaryExternal K e X Y p q (z ⊗ₜ[K] t)) =
    kronecker K X p a z * kronecker K Y q b t :=
  P202.DeRhamRing.externalCup_evaluation K p q e
    ((Top03Specs.AbsoluteProductAlgebra.cupRing K).ring (productSpace X Y)) a b z t

private theorem productKronecker_offDiagonal (X Y : TopCat.{w}) (p q : ℕ)
    (e : P202Specs.EilenbergZilber.ExternalProduct.{u,w} K)
    (a : HC K X p) (b : HC K Y q) (i : Diagonal (p + q)) (hi : i ≠ ⟨(p,q), rfl⟩)
    (z : H K X i.val.1) (t : H K Y i.val.2) :
    kronecker K (productSpace X Y) ((p + q : ℕ) : ℤ)
      (cohomologyCross K X Y p q a b)
      (i.property ▸ ordinaryExternal K e X Y i.val.1 i.val.2 (z ⊗ₜ[K] t)) = 0 :=
  P202.DeRhamRing.externalCup_evaluation_offDiagonal K p q e
    ((Top03Specs.AbsoluteProductAlgebra.cupRing K).ring (productSpace X Y)) a b i hi z t

private def absoluteDuality (X : TopCat.{w}) (n : ℕ) :
    HC K X n ≃ₗ[K] Module.Dual K (H K X n) :=
  LinearEquiv.ofBijective (kronecker K X n) ((CohomologyRing.evaluationDuality K).1 X n)

private def summandDuality (X Y : TopCat.{w}) (h : FiniteFactor K X Y) (i : ℕ × ℕ) :
    Top03Specs.AbsoluteProductAlgebra.Bidegree K X Y i ≃ₗ[K]
      Module.Dual K (P202Specs.TopologicalKunneth.TensorSummand K X Y i) :=
  (TensorProduct.congr (absoluteDuality K X i.1) (absoluteDuality K Y i.2)).trans
    (LinearEquiv.ofBijective (TensorProduct.dualDistrib K (H K X i.1) (H K Y i.2))
      (Top03.Products.dualDistrib_bijective K _ _ (h.imp (fun hX => hX i.1) (fun hY => hY i.2))))

private theorem alpha_lof {M : Models.{u,w} K} {T : TorMaps.{u,max u w,max u w} K 1}
    (s : NaturalSequence K M T) (X Y : TopCat.{w}) (n : ℕ)
    (i : Diagonal n) (z : H K X i.val.1) (t : H K Y i.val.2) :
    s.α X Y n (DirectSum.lof K (Diagonal n)
      (fun j => P202Specs.TopologicalKunneth.TensorSummand K X Y j.val) i (z ⊗ₜ[K] t)) =
      i.property ▸ ordinaryExternal K s.external X Y i.val.1 i.val.2 (z ⊗ₜ[K] t) := by
  rcases i with ⟨⟨p,q⟩, hi⟩
  change p + q = n at hi
  subst n
  exact s.α_external X Y p q z t

private theorem productCross_bijective (X Y : TopCat.{w}) (h : FiniteFactor K X Y) (n : ℕ) :
    Function.Bijective (crossGrade K X Y n) := by
  classical
  obtain ⟨M, T, ⟨s⟩, _⟩ := P202.TopologicalKunneth.kunneth K
  let e := (absoluteDuality K (productSpace X Y) n).trans
    ((homologyProductEquiv K s X Y n).dualMap.trans
      (directSumDual K (fun i : Diagonal n => P202Specs.TopologicalKunneth.TensorSummand K X Y i.val)))
  let d := (DirectSum.congrLinearEquiv (fun i : Diagonal n =>
    summandDuality K X Y h i.val)).trans (DirectSum.linearEquivFunOnFintype K (Diagonal n) _)
  have hdiag : e.toLinearMap.comp (crossGrade K X Y n) = d.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    apply TensorProduct.ext'
    intro a b
    funext j
    apply TensorProduct.ext'
    intro z t
    change kronecker K (productSpace X Y) n
      (crossGrade K X Y n (DirectSum.lof K _ _ i (a ⊗ₜ[K] b)))
      (s.α X Y n (DirectSum.lof K _ _ j (z ⊗ₜ[K] t))) =
      (DirectSum.lmap (fun l : Diagonal n => (summandDuality K X Y h l.val).toLinearMap)
        (DirectSum.lof K _ _ i (a ⊗ₜ[K] b))) j (z ⊗ₜ[K] t)
    rw [DirectSum.lmap_lof]
    rcases i with ⟨⟨p,q⟩, hi⟩
    change p + q = n at hi
    subst n
    have hprod := productCross_lof K X Y p q a b
    have halpha := alpha_lof K s X Y (p+q) j z t
    rw [hprod, halpha]
    by_cases hj : j = (⟨(p,q), rfl⟩ : Diagonal (p+q))
    · subst j
      rw [DirectSum.lof_apply]
      change _ = summandDuality K X Y h (p,q) (a ⊗ₜ[K] b) (z ⊗ₜ[K] t)
      exact productKronecker K X Y p q s.external a b z t
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj, LinearMap.zero_apply]
      exact productKronecker_offDiagonal K X Y p q s.external a b j hj z t
  have he : crossGrade K X Y n = (d.trans e.symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply e.injective
    exact (LinearMap.congr_fun hdiag x).trans (e.apply_symm_apply (d x)).symm
  rw [he]
  exact (d.trans e.symm).bijective

theorem productKunneth : Specs.productKunneth_type.{u,w} := by
  intro K _ X Y h n
  refine ⟨LinearEquiv.ofBijective (crossGrade K X Y n) (productCross_bijective K X Y h n), ?_⟩
  rintro ⟨⟨p,q⟩, hsum⟩ a b
  change p + q = n at hsum
  subst n
  exact productCross_lof K X Y p q a b

end HomologyProduct

private theorem relativePullback_eval {P Q : Pair.{w}} (f : P ⟶ Q)
    (n : ℕ) (a : HCR K Q n) (z : HR K P n) :
    relativeKronecker K P n (relativePullback K f n a) z =
      relativeKronecker K Q n a ((relativeHomologyFunctor K n).map f z) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural K K K
    ((relativeChainFunctor K).map f) LinearMap.id (n : ℤ) a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

private def relativePullbackEquiv {P Q : Pair.{w}} (f : P ⟶ Q) (n : ℕ)
    (hf : IsIso ((relativeHomologyFunctor K (n : ℤ)).map f)) :
    HCR K Q n ≃ₗ[K] HCR K P n := by
  let eH := (asIso ((relativeHomologyFunctor K (n : ℤ)).map f)).toLinearEquiv
  let eP := LinearEquiv.ofBijective (relativeKronecker K P n)
    ((CohomologyRing.evaluationDuality K).2 P n)
  let eQ := LinearEquiv.ofBijective (relativeKronecker K Q n)
    ((CohomologyRing.evaluationDuality K).2 Q n)
  let e := eQ.trans (eH.dualMap.trans eP.symm)
  refine LinearEquiv.ofBijective (relativePullback K f n) ?_
  have he : (relativePullback K f n : HCR K Q n → HCR K P n) = e := by
    funext a
    apply eP.injective
    ext z
    change relativeKronecker K P n (relativePullback K f n a) z = _
    refine (relativePullback_eval K f n a z).trans ?_
    change relativeKronecker K Q n a (eH z) = eP (e a) z
    change _ = eP (eP.symm (eH.dualMap (eQ a))) z
    rw [eP.apply_symm_apply]
    rfl
  rw [he]
  exact e.bijective

private theorem enlargeHomology_isIso (D : Data.{w}) (n : ℕ) :
    IsIso ((relativeHomologyFunctor K (n : ℤ)).map (enlargePairMap D)) :=
  (ordinaryRelativeHomologyMap_isIso_iff K K (enlargePairMap D) n).mpr
    (P202.GoodPairQuotient.enlargePairMap_isIso K D n)

private theorem quotientHomology_isIso (D : Data.{w}) (n : ℕ) :
    IsIso ((relativeHomologyFunctor K (n : ℤ)).map (quotientPairMap D.pair)) :=
  (ordinaryRelativeHomologyMap_isIso_iff K K (quotientPairMap D.pair) n).mpr
    (P202.GoodPairQuotient.relative_quotient_isIso_conditional
      P202.Excision.isomorphism P202.Excision.naturality K D n)

/-- Relative cohomology of a space modulo a singleton is the augmented
cohomology of the same space, including in degree zero. -/
def reducedCohomologyOfPointPair (P : Pair.{w}) [Nonempty P.sub] [Subsingleton P.sub]
    (n : ℕ) : HCR K P n ≃ₗ[K] reducedHC K P.space n := by
  let f := homologyMap (projection (P202Specs.SingularChains.reducedFunctor K K) P) (n : ℤ)
  haveI : IsIso f := P202.GoodPairQuotient.reduced_projection_isIso K P
    (P202.PrismHomotopy.contractible K K P.sub) (n : ℤ)
  let e := ((asIso f) ≪≫ ((HomologicalComplex.homologyFunctor (ModuleCat.{max u w} K) (ComplexShape.down ℤ)
    (n : ℤ)).mapIso (P202.GoodPairQuotient.relativeComparison K P))).toLinearEquiv
  let eO := LinearEquiv.ofBijective (relativeKronecker K P n)
    ((CohomologyRing.evaluationDuality K).2 P n)
  let eR := LinearEquiv.ofBijective _
    (P202.UniversalCoefficients.evaluation_bijective K ((reducedChains K).obj P.space) (n : ℤ))
  exact eO.trans (e.dualMap.trans eR.symm)

private theorem finiteRelativeOfRetraction {P : Pair.{w}} (r : P.space ⟶ P.sub)
    (hr : P.inclusion ≫ r = 𝟙 _) (n : ℕ) (h : FiniteDimensional K (H K P.space n)) :
    FiniteDimensional K (HR K P n) := by
  let F := homologyFunctor K ((n : ℤ) - 1)
  let S := P202Specs.RelativeSingularChains.sequence (ordinaryFunctor K K) P
  let hS := shortExact_of_degreewise_shortExact S
    (P202.RelativeSingularChains.ordinary_short_exact K K P)
  let δ := hS.δ (n : ℤ) ((n : ℤ) - 1) (by simp)
  have hcomp := hS.δ_comp (n : ℤ) ((n : ℤ) - 1) (by simp)
  change δ ≫ F.map P.inclusion = 0 at hcomp
  have hsplit : F.map P.inclusion ≫ F.map r = 𝟙 _ := by
    rw [← F.map_comp, hr, F.map_id]
  have hd : δ = 0 := by
    let δ' : S.X₃.homology (n : ℤ) ⟶ F.obj P.sub := δ
    change δ' = 0
    change δ' ≫ F.map P.inclusion = 0 at hcomp
    calc
      δ' = δ' ≫ 𝟙 (F.obj P.sub) := (Category.comp_id δ').symm
      _ = δ' ≫ (F.map P.inclusion ≫ F.map r) := congrArg (fun f => δ' ≫ f) hsplit.symm
      _ = (δ' ≫ F.map P.inclusion) ≫ F.map r := (Category.assoc ..).symm
      _ = 0 := (congrArg (fun f : S.X₃.homology (n : ℤ) ⟶ F.obj P.space =>
        f ≫ F.map r) hcomp).trans Limits.zero_comp
  have hex := hS.homology_exact₃ (n : ℤ) ((n : ℤ) - 1) (by simp)
  have hs : Function.Surjective (homologyMap S.g (n : ℤ)).hom := by
    have he := (ShortComplex.moduleCat_exact_iff _).mp hex
    intro z
    exact he z (by change δ z = 0; rw [hd]; rfl)
  have : FiniteDimensional K (S.X₂.homology (n : ℤ)) := h
  exact Module.Finite.of_surjective (homologyMap S.g (n : ℤ)).hom hs

private def openNeighborhood (D : Data.{w}) : OpenPair.{w} :=
  ⟨(neighborhoodExcision D).pair, D.open_neighborhood⟩

private def relativeNeighborhoodEquiv (D : Data.{w}) (n : ℕ) :
    HCR K (openNeighborhood D).val n ≃ₗ[K] HCR K D.pair n :=
  relativePullbackEquiv K (enlargePairMap D) n (enlargeHomology_isIso K D n)

private theorem forgetNeighborhood (D : Data.{w}) (n : ℕ)
    (a : HCR K (openNeighborhood D).val n) :
    Specs.forget K D.pair n (relativeNeighborhoodEquiv K D n a) =
      Specs.forget K (openNeighborhood D).val n a := by
  exact (forget_pullback K (enlargePairMap D) n a).trans
    (by
      let F := cohomologyFunctor K (n : ℤ)
      have hid : F.map ((𝟙 D.pair.space).op) = 𝟙 (F.obj (op D.pair.space)) := F.map_id _
      exact congrArg (fun f : F.obj (op D.pair.space) ⟶ F.obj (op D.pair.space) =>
        f (Specs.forget K (openNeighborhood D).val n a)) hid)

private theorem finiteOpenPointNeighborhood (D : Data.{w}) (X : BasedSpace.{w})
    (hD : D.pair = pointPair X) (h : ∀ n : ℕ, FiniteDimensional K (H K X.space n)) :
    ∀ n : ℕ, FiniteDimensional K (HR K (openNeighborhood D).val n) := by
  intro n
  let r : (pointPair X).space ⟶ (pointPair X).sub :=
    TopCat.ofHom (ContinuousMap.const _ ⟨X.base, rfl⟩)
  have hr : (pointPair X).inclusion ≫ r = 𝟙 _ := by
    ext x
    exact (Set.mem_singleton_iff.mp x.property).symm
  have hfinite := finiteRelativeOfRetraction K r hr n (h n)
  have hfinite' : FiniteDimensional K (HR K D.pair n) := hD ▸ hfinite
  have := enlargeHomology_isIso K D n
  let e := (asIso ((relativeHomologyFunctor K (n : ℤ)).map (enlargePairMap D))).toLinearEquiv
  exact @LinearEquiv.finiteDimensional K _ _ _ _ _ _ _ e hfinite'

private def productNeighborhood (D E : Data.{w}) :
    Set (productSpace D.pair.space E.pair.space) :=
  Prod.fst ⁻¹' D.neighborhood ∪ Prod.snd ⁻¹' E.neighborhood

private def unionData (D E : Data.{w})
    (h : StrongDeformationRetracts (unionPair D.pair E.pair).subspace
      (productNeighborhood D E)) : Data.{w} := by
  classical
  let H := Classical.choose h.2
  have hH := Classical.choose_spec h.2
  refine {
    pair := unionPair D.pair E.pair
    nonempty := ?_
    closed := (D.closed.preimage continuous_fst).union (E.closed.preimage continuous_snd)
    neighborhood := productNeighborhood D E
    open_neighborhood := (D.open_neighborhood.preimage continuous_fst).union
      (E.open_neighborhood.preimage continuous_snd)
    subset_neighborhood := h.1
    deformation := ⟨fun p => H (p.2, p.1), H.continuous.comp continuous_swap⟩
    at_zero := hH.1
    at_one := hH.2.1
    fixes := fun t x => hH.2.2 x t }
  exact ⟨(D.nonempty.some, E.nonempty.some), Or.inl D.nonempty.some_mem⟩

/-- Transport the open-pair exterior product along the actual inclusions and
the quotient map. The deformation hypothesis here is a geometric input. -/
theorem quotientProduct_of_deformation (D E : Data.{w})
    (h : StrongDeformationRetracts (unionPair D.pair E.pair).subspace (productNeighborhood D E))
    (hfin : Top03Specs.RelativeCohomologyKunneth.FiniteFactor K
      (openNeighborhood D).val (openNeighborhood E).val) (n : ℕ) :
    ∃ e : Top03Specs.RelativeCohomologyKunneth.CohomologySum K D.pair E.pair n ≃ₗ[K]
        HCR K (quotientPair (unionPair D.pair E.pair)) n,
      ∀ (i : Diagonal n) (a : HCR K D.pair i.val.1) (b : HCR K E.pair i.val.2),
        Specs.forget K (unionPair D.pair E.pair) n
          (relativePullback K (quotientPairMap (unionPair D.pair E.pair)) n
            (e (DirectSum.lof K (Diagonal n)
              (fun j => Top03Specs.RelativeCohomologyKunneth.CohomologySummand K D.pair E.pair j.val)
              i (a ⊗ₜ[K] b)))) =
          i.property ▸ cohomologyCross K D.pair.space E.pair.space i.val.1 i.val.2
            (Specs.forget K D.pair i.val.1 a) (Specs.forget K E.pair i.val.2 b) := by
  classical
  let U := unionData D E h
  let d := DirectSum.congrLinearEquiv (fun i : Diagonal n => TensorProduct.congr
    (relativeNeighborhoodEquiv K D i.val.1).symm (relativeNeighborhoodEquiv K E i.val.2).symm)
  let c := LinearEquiv.ofBijective (crossSum K (openNeighborhood D) (openNeighborhood E) n)
    ((Top03.Products.relativeCohomologyKunneth K).1 _ _ hfin n)
  let q := relativePullbackEquiv K (quotientPairMap U.pair) n (quotientHomology_isIso K U n)
  let r := relativeNeighborhoodEquiv K U n
  refine ⟨d.trans (c.trans (r.trans q.symm)), ?_⟩
  intro i a b
  change Specs.forget K U.pair n (q (q.symm (r (c (d _))))) = _
  rw [q.apply_symm_apply]
  rcases i with ⟨⟨p,q'⟩, hsum⟩
  change p + q' = n at hsum
  subst n
  let i : Diagonal (p + q') := ⟨(p,q'), rfl⟩
  let a' := (relativeNeighborhoodEquiv K D p).symm a
  let b' := (relativeNeighborhoodEquiv K E q').symm b
  have hd : d (DirectSum.lof K _ _ i (a ⊗ₜ[K] b)) =
      DirectSum.lof K _ _ i (a' ⊗ₜ[K] b') := by
    change DirectSum.lmap (fun j : Diagonal (p + q') =>
      TensorProduct.map (relativeNeighborhoodEquiv K D j.val.1).symm.toLinearMap
        (relativeNeighborhoodEquiv K E j.val.2).symm.toLinearMap)
      (DirectSum.lof K _ _ i (a ⊗ₜ[K] b)) = _
    rw [DirectSum.lmap_lof, TensorProduct.map_tmul]
    rfl
  refine (congrArg (fun x => Specs.forget K U.pair (p + q') (r (c x))) hd).trans ?_
  refine (forgetNeighborhood K U _ _).trans ?_
  have hc := crossSum_lof K (openNeighborhood D) (openNeighborhood E) (p+q') i (a' ⊗ₜ[K] b')
  change c (DirectSum.lof K _ _ i (a' ⊗ₜ[K] b')) =
    Top03Specs.CohomologyCrossProduct.product K (openNeighborhood D).val (openNeighborhood E).val
      (openNeighborhood D).property (openNeighborhood E).property p q' (a' ⊗ₜ[K] b') at hc
  refine (congrArg (Specs.forget K (openNeighborhood U).val (p+q')) hc).trans ?_
  have ha : Specs.forget K (openNeighborhood D).val p a' = Specs.forget K D.pair p a :=
    (forgetNeighborhood K D p a').symm.trans
      (congrArg (Specs.forget K D.pair p) ((relativeNeighborhoodEquiv K D p).apply_symm_apply a))
  have hb : Specs.forget K (openNeighborhood E).val q' b' = Specs.forget K E.pair q' b :=
    (forgetNeighborhood K E q' b').symm.trans
      (congrArg (Specs.forget K E.pair q') ((relativeNeighborhoodEquiv K E q').apply_symm_apply b))
  refine (Top03.Products.cohomologyCrossProduct_absolute K _ _ (openNeighborhood D).property
    (openNeighborhood E).property p q' a' b'
    ((Top03Specs.AbsoluteProductAlgebra.cupRing K).ring _)).trans ?_
  exact congrArg₂ (cohomologyCross K D.pair.space E.pair.space p q') ha hb

/-- The smash-product conclusion for specific vertex neighborhoods whose union
in the product deformation retracts onto the axes. -/
theorem smashKunneth_of_neighborhoods (X Y : BasedSpace.{w}) (D E : Data.{w})
    (hD : D.pair = pointPair X) (hE : E.pair = pointPair Y)
    (h : StrongDeformationRetracts (unionPair D.pair E.pair).subspace (productNeighborhood D E))
    (hfin : FiniteFactor K X.space Y.space) (n : ℕ) :
    ∃ e : BasedCohomologySum K X Y n ≃ₗ[K] HCR K (quotientPair (wedgePair X Y)) n,
      ∀ (i : Diagonal n) (a : HCR K (pointPair X) i.val.1) (b : HCR K (pointPair Y) i.val.2),
        Specs.forget K (wedgePair X Y) n
          ((relativeCohomologyFunctor K (n : ℤ)).map (quotientPairMap (wedgePair X Y)).op
            (e (DirectSum.lof K _ _ i (a ⊗ₜ[K] b)))) =
          i.property ▸ cohomologyCross K X.space Y.space i.val.1 i.val.2
            (Specs.forget K (pointPair X) i.val.1 a) (Specs.forget K (pointPair Y) i.val.2 b) := by
  have hfinite := hfin.imp
    (finiteOpenPointNeighborhood K D X hD) (finiteOpenPointNeighborhood K E Y hE)
  let Claim (P Q : Pair.{w}) : Prop :=
    ∃ e : Top03Specs.RelativeCohomologyKunneth.CohomologySum K P Q n ≃ₗ[K]
        HCR K (quotientPair (unionPair P Q)) n,
      ∀ (i : Diagonal n) (a : HCR K P i.val.1) (b : HCR K Q i.val.2),
        Specs.forget K (unionPair P Q) n
          (relativePullback K (quotientPairMap (unionPair P Q)) n
            (e (DirectSum.lof K (Diagonal n)
              (fun j => Top03Specs.RelativeCohomologyKunneth.CohomologySummand K P Q j.val)
              i (a ⊗ₜ[K] b)))) =
          i.property ▸ cohomologyCross K P.space Q.space i.val.1 i.val.2
            (Specs.forget K P i.val.1 a) (Specs.forget K Q i.val.2 b)
  have hc : Claim D.pair E.pair := quotientProduct_of_deformation K D E h hfinite n
  exact (congrArg₂ Claim hD hE).mp hc

section ControlledNeighborhood

private structure ControlledContraction (X : BasedSpace.{w}) where
  control : C(X.space, unitInterval)
  deform : C(unitInterval × X.space, X.space)
  control_zero : ∀ x, control x = 0 ↔ x = X.base
  initial : ∀ x, deform (0, x) = x
  fixed : ∀ t, deform (t, X.base) = X.base
  terminal : ∀ x, control x < 1 → deform (1, x) = X.base
  monotone_control : ∀ t x, control (deform (t, x)) ≤ control x

/-- A scalar that is nonincreasing on a local deformation allows a cutoff
before the boundary of the neighborhood. -/
private def controlledContractionOfLocal {X : BasedSpace.{w}}
    (u : C(X.space, ℝ)) (hu : ∀ x, 0 ≤ u x) (hu0 : ∀ x, u x = 0 ↔ x = X.base)
    (H : C(unitInterval × {x | u x < 1}, {x | u x < 1}))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x)).val = X.base)
    (hfix : ∀ t x, x.val = X.base → H (t, x) = x)
    (hmono : ∀ t x, u (H (t,x)).val ≤ u x.val) : ControlledContraction X := by
  classical
  let cutoff (x : X.space) := min 1 (max 0 (2 - 4 * u x))
  have hc0 (x : X.space) : 0 ≤ cutoff x := le_min zero_le_one (le_max_left ..)
  have hc1 (x : X.space) : cutoff x ≤ 1 := min_le_left ..
  let time (t : unitInterval) (x : X.space) : unitInterval :=
    ⟨(t : ℝ) * cutoff x, mul_nonneg t.2.1 (hc0 x),
      (mul_le_mul_of_nonneg_right t.2.2 (hc0 x)).trans (by simpa using hc1 x)⟩
  have htime : Continuous (fun p : unitInterval × X.space => time p.1 p.2) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.min (continuous_const.max (continuous_const.sub
        (continuous_const.mul (u.continuous.comp continuous_snd)))))
  let F (p : unitInterval × X.space) : X.space :=
    if h : u p.2 < 1 then (H (time p.1 p.2, ⟨p.2, h⟩)).val else p.2
  have hF : Continuous F := by
    let V : Set (unitInterval × X.space) := {p | u p.2 < 1}
    let U : Set (unitInterval × X.space) := {p | (1/2 : ℝ) < u p.2}
    have hV : IsOpen V := isOpen_lt (u.continuous.comp continuous_snd) continuous_const
    have hU : IsOpen U := isOpen_lt continuous_const (u.continuous.comp continuous_snd)
    have hcover : V ∪ U = univ := by
      ext p
      constructor
      · intro _; trivial
      · intro _
        by_cases hp : u p.2 < 1
        · exact Or.inl hp
        · exact Or.inr (by change (1/2 : ℝ) < u p.2; linarith)
    rw [← continuousOn_univ, ← hcover]
    apply ContinuousOn.union_of_isOpen _ _ hV hU
    · apply continuousOn_iff_continuous_domRestrict.mpr
      let G : V → unitInterval × {x | u x < 1} :=
        fun p => (time p.val.1 p.val.2, ⟨p.val.2, p.property⟩)
      have hG : Continuous G :=
        (htime.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      refine (continuous_subtype_val.comp (H.continuous.comp hG)).congr ?_
      intro p
      change (H (time p.val.1 p.val.2, ⟨p.val.2, p.property⟩)).val = F p.val
      have hp : u p.val.2 < 1 := p.property
      simp only [F, dite_eq_left hp]
    · apply continuous_snd.continuousOn.congr
      intro p hp
      change (1/2 : ℝ) < u p.2 at hp
      dsimp [F]
      split
      · rename_i hp'
        have htime0 : time p.1 p.2 = 0 := by
          apply Subtype.ext
          change (p.1 : ℝ) * min 1 (max 0 (2 - 4 * u p.2)) = 0
          rw [max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero]
        rw [htime0, h0]
      · rfl
  let v (x : X.space) : unitInterval := ⟨min 1 (4 * u x),
    le_min zero_le_one (mul_nonneg (by norm_num) (hu x)), min_le_left ..⟩
  refine ⟨⟨v, (continuous_const.min (continuous_const.mul u.continuous)).subtype_mk _⟩,
    ⟨F, hF⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      have hz := congrArg Subtype.val h
      change min 1 (4 * u x) = 0 at hz
      by_cases hh : 4 * u x ≤ 1
      · rw [min_eq_right hh] at hz
        exact (hu0 x).mp (by linarith)
      · rw [min_eq_left (by linarith)] at hz
        norm_num at hz
    · intro hx
      apply Subtype.ext
      change min 1 (4 * u x) = 0
      rw [(hu0 x).mpr hx]
      norm_num
  · intro x
    dsimp [F]
    split
    · have ht : time 0 x = 0 := by apply Subtype.ext; simp [time]
      rw [ht, h0]
    · rfl
  · intro t
    have h : u X.base < 1 := by rw [(hu0 _).mpr rfl]; norm_num
    change F (t,X.base) = X.base
    simp only [F, dite_eq_left h]
    exact congrArg Subtype.val (hfix (time t X.base) ⟨X.base, h⟩ rfl)
  · intro x hx
    change min 1 (4 * u x) < 1 at hx
    have hsmall : 4 * u x < 1 := by
      by_contra! hh
      rw [min_eq_left hh] at hx
      exact lt_irrefl _ hx
    have ht : time 1 x = 1 := by
      apply Subtype.ext
      change (1 : ℝ) * min 1 (max 0 (2 - 4 * u x)) = 1
      rw [min_eq_left (le_trans (by linarith) (le_max_right ..)), mul_one]
    change F (1,x) = X.base
    have hxU : u x < 1 := by linarith
    simp only [F, dite_eq_left hxU, ht]
    exact h1 ⟨x, hxU⟩
  · intro t x
    change min 1 (4 * u (F (t,x))) ≤ min 1 (4 * u x)
    apply min_le_min_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    dsimp [F]
    split
    · exact hmono _ _
    · exact le_rfl

private def controlledPointData {X : BasedSpace.{w}} (D : ControlledContraction X) : Data.{w} where
  pair := pointPair X
  nonempty := singleton_nonempty _
  closed := by
    have h := isClosed_eq D.control.continuous (continuous_const (y := (0 : unitInterval)))
    convert h using 1
    ext x
    exact (D.control_zero x).symm
  neighborhood := {x | D.control x < 1}
  open_neighborhood := isOpen_lt D.control.continuous continuous_const
  subset_neighborhood := by
    intro x hx
    change D.control x < 1
    rw [(D.control_zero x).mpr (mem_singleton_iff.mp hx)]
    norm_num
  deformation := ⟨fun p => ⟨D.deform (p.1, p.2.1),
    lt_of_le_of_lt (D.monotone_control _ _) p.2.2⟩,
    (D.deform.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  at_zero x := Subtype.ext (D.initial x)
  at_one x := D.terminal x x.2
  fixes t x hx := Subtype.ext (by
    change D.deform (t, x.1) = x.1
    rw [mem_singleton_iff.mp hx, D.fixed])

/-- The time assigned to a coordinate is the full time if its control is the
smaller one. The comparison is continuous wherever its denominator is positive. -/
private def productTime (t a b : unitInterval) : unitInterval :=
  ⟨(t : ℝ) * min 1 ((b : ℝ) / (a : ℝ)),
    mul_nonneg t.2.1 (le_min zero_le_one (div_nonneg b.2.1 a.2.1)),
    (mul_le_mul_of_nonneg_right t.2.2
      (le_min zero_le_one (div_nonneg b.2.1 a.2.1))).trans (by simp)⟩

private theorem productTime_zero_left (a b : unitInterval) : productTime 0 a b = 0 := by
  apply Subtype.ext
  simp [productTime]

private theorem productTime_zero_right (t a : unitInterval) : productTime t a 0 = 0 := by
  apply Subtype.ext
  simp [productTime]

private theorem productTime_eq_full (t a b : unitInterval) (ha : 0 < a) (hab : a ≤ b) :
    productTime t a b = t := by
  apply Subtype.ext
  change (t : ℝ) * min 1 ((b : ℝ) / (a : ℝ)) = t
  rw [min_eq_left ((le_div_iff₀ ha).2 (by simpa using hab)), mul_one]

private theorem continuous_controlledCoordinate {X Y : BasedSpace.{w}}
    (D : ControlledContraction X) (E : ControlledContraction Y) :
    Continuous (fun p : unitInterval × (X.space × Y.space) =>
      D.deform (productTime p.1 (D.control p.2.1) (E.control p.2.2), p.2.1)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hx : p.2.1 = X.base
  · rw [ContinuousAt]
    have hvalue : D.deform (productTime p.1 (D.control p.2.1) (E.control p.2.2), p.2.1) =
        X.base := by rw [hx, D.fixed]
    rw [hvalue]
    apply Filter.tendsto_def.mpr
    intro S hS
    obtain ⟨O, hOS, hO, hbase⟩ := mem_nhds_iff.mp hS
    obtain ⟨U, V, -, hV, hU, hbaseV, huv⟩ := generalized_tube_lemma
      isCompact_univ (isCompact_singleton (x := X.base)) (hO.preimage D.deform.continuous)
      (by rintro ⟨t,x⟩ ⟨_, h⟩; change x = X.base at h; simpa [h, D.fixed])
    have hpV : p.2.1 ∈ V := by rw [hx]; exact hbaseV (mem_singleton _)
    have hnear : ∀ᶠ z in 𝓝 p, z.2.1 ∈ V :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually (hV.mem_nhds hpV)
    filter_upwards [hnear] with z hz
    exact hOS (huv ⟨hU (mem_univ _), hz⟩)
  · have hn : (D.control p.2.1 : ℝ) ≠ 0 :=
      fun he => hx ((D.control_zero _).mp (Subtype.ext he))
    apply D.deform.continuous.continuousAt.comp
    apply ContinuousAt.prodMk _ (continuous_fst.comp continuous_snd).continuousAt
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (continuous_subtype_val.comp continuous_fst).continuousAt.mul
      (continuousAt_const.min ((continuous_subtype_val.comp
         (E.control.continuous.comp (continuous_snd.comp continuous_snd))).continuousAt.div
        ((continuous_subtype_val.comp
         (D.control.continuous.comp (continuous_fst.comp continuous_snd))).continuousAt) hn))

private theorem controlledProductNeighborhood {X Y : BasedSpace.{w}}
    (D : ControlledContraction X) (E : ControlledContraction Y) :
    StrongDeformationRetracts (wedgePair X Y).subspace
      (productNeighborhood (controlledPointData D) (controlledPointData E)) := by
  let W : Set (X.space × Y.space) :=
    productNeighborhood (controlledPointData D) (controlledPointData E)
  change StrongDeformationRetracts (wedgePair X Y).subspace W
  let f (t : unitInterval) (x : X.space × Y.space) :=
    (D.deform (productTime t (D.control x.1) (E.control x.2), x.1),
      E.deform (productTime t (E.control x.2) (D.control x.1), x.2))
  have hf : Continuous (fun p : unitInterval × (X.space × Y.space) => f p.1 p.2) :=
    (continuous_controlledCoordinate D E).prodMk ((continuous_controlledCoordinate E D).comp
      (continuous_fst.prodMk (continuous_swap.comp continuous_snd)))
  have hW (t : unitInterval) (x : W) : f t x.1 ∈ W :=
    x.2.elim (fun hx => Or.inl (lt_of_le_of_lt (D.monotone_control _ _) hx))
      (fun hy => Or.inr (lt_of_le_of_lt (E.monotone_control _ _) hy))
  have fix (t : unitInterval) (x : X.space × Y.space)
      (hx : x ∈ (wedgePair X Y).subspace) : f t x = x := by
    rcases hx with hx | hx
    · change x.1 = X.base at hx
      apply Prod.ext
      · exact (by simp [f, hx, D.fixed])
      · have hz := (D.control_zero _).2 hx
        simp only [f, hz, productTime_zero_right, E.initial]
    · change x.2 = Y.base at hx
      apply Prod.ext
      · have hz := (E.control_zero _).2 hx
        simp only [f, hz, productTime_zero_right, D.initial]
      · exact (by simp [f, hx, E.fixed])
  let H : C(W × unitInterval, W) :=
    ⟨fun p => ⟨f p.2 p.1.1, hW p.2 p.1⟩,
      (hf.comp (continuous_snd.prodMk ((continuous_subtype_val : Continuous
        (Subtype.val : W → X.space × Y.space)).comp continuous_fst))).subtype_mk _⟩
  refine ⟨?_, ⟨H, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact hx.imp (fun hx => (controlledPointData D).subset_neighborhood hx)
      (fun hx => (controlledPointData E).subset_neighborhood hx)
  · intro x
    apply Subtype.ext
    change f 0 x.1 = x.1
    exact Prod.ext (by simp [f, productTime_zero_left, D.initial])
      (by simp [f, productTime_zero_left, E.initial])
  · intro x
    by_cases hb : x.1 ∈ (wedgePair X Y).subspace
    · change f 1 x.1 ∈ _
      rwa [fix _ _ hb]
    have hx : 0 < D.control x.1.1 := by
      refine lt_of_le_of_ne bot_le (Ne.symm ?_)
      exact fun hz => hb (Or.inl ((D.control_zero _).mp hz))
    have hy : 0 < E.control x.1.2 := by
      refine lt_of_le_of_ne bot_le (Ne.symm ?_)
      exact fun hz => hb (Or.inr ((E.control_zero _).mp hz))
    rcases le_total (D.control x.1.1) (E.control x.1.2) with hxy | hyx
    · left
      change D.deform (productTime 1 _ _, _) = X.base
      rw [productTime_eq_full _ _ _ hx hxy]
      exact D.terminal _ (x.2.elim id (fun h => lt_of_le_of_lt hxy h))
    · right
      change E.deform (productTime 1 _ _, _) = Y.base
      rw [productTime_eq_full _ _ _ hy hyx]
      exact E.terminal _ (x.2.elim (fun h => lt_of_le_of_lt hyx h) id)
  · intro x t hx
    exact Subtype.ext (fix t x.1 hx)

end ControlledNeighborhood

section CellularCollars

open P202.Cellular
open P202.Topology
open P202.Topology.Collar
open scoped unitInterval

/-- Extend the attaching-direction control radially. At the inner edge of
the collar every direction has control tending to one. -/
private def diskControlValue {n : ℕ} (g : C(Sphere n, ℝ)) (x : Disk n) : ℝ :=
  if h : 1 / 2 < ‖x.1‖ then max (g (diskDirection n ⟨x, h⟩)) (2 * (1 - ‖x.1‖)) else 1

private theorem diskControl_bounds {n : ℕ} (g : C(Sphere n, ℝ))
    (hg : ∀ z, g z ≤ 1) (x : Disk n) :
    min 1 (2 * (1 - ‖x.1‖)) ≤ diskControlValue g x ∧ diskControlValue g x ≤ 1 := by
  unfold diskControlValue
  split
  · rename_i h
    exact ⟨(min_le_right ..).trans (le_max_right ..), max_le (hg _) (by linarith)⟩
  · exact ⟨min_le_left .., le_rfl⟩

private def diskControl {n : ℕ} (g : C(Sphere n, ℝ)) (hg : ∀ z, g z ≤ 1) :
    C(Disk n, ℝ) := ⟨diskControlValue g, by
  let r : Disk n → ℝ := fun x => ‖x.1‖
  have hr : Continuous r := continuous_subtype_val.norm
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : 1 / 2 < r x
  · have hs : IsOpen {y : Disk n | 1 / 2 < r y} := isOpen_lt continuous_const hr
    refine ContinuousOn.continuousAt ?_ (hs.mem_nhds hx)
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun y : OuterDisk n => diskControlValue g y.1)
    have hc : Continuous (fun y : OuterDisk n =>
        max (g (diskDirection n y)) (2 * (1 - r y.1))) :=
      (g.continuous.comp (continuous_diskDirection n)).max
        (continuous_const.mul (continuous_const.sub (hr.comp continuous_subtype_val)))
    apply hc.congr
    intro y
    rw [diskControlValue, dite_eq_left y.2]
  · have h1 : min 1 (2 * (1 - r x)) = 1 := min_eq_left (by linarith)
    have hl : Filter.Tendsto (fun y => min 1 (2 * (1 - r y))) (𝓝 x) (𝓝 (1 : ℝ)) := by
      have hc : Continuous (fun y => min 1 (2 * (1 - r y))) :=
        continuous_const.min (continuous_const.mul (continuous_const.sub hr))
      have hc' := hc.continuousAt (x := x)
      change Filter.Tendsto _ _ (𝓝 (min 1 (2 * (1 - r x)))) at hc'
      rw [h1] at hc'
      exact hc' 
    have hf : diskControlValue g x = 1 := dite_eq_right hx
    rw [ContinuousAt, hf]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun y => (diskControl_bounds g hg y).1) (fun y => (diskControl_bounds g hg y).2)⟩

private theorem diskControl_atPoint {n : ℕ} (g : C(Sphere n, ℝ)) (hg : ∀ z, g z ≤ 1)
    (r : Radius) (z : Sphere n) :
    diskControl g hg (diskPoint n (r, z)) = max (g z) (2 * (1 - (r : ℝ))) := by
  suffices hd : diskDirection n ⟨diskPoint n (r, z), diskPoint_mem_outer n (r,z)⟩ = z by
    change diskControlValue g _ = _
    rw [diskControlValue, dite_eq_left (diskPoint_mem_outer n (r,z)), hd, norm_diskPoint]
  exact congrArg Prod.snd ((diskCoordinates n).apply_symm_apply (r,z))

private theorem diskControl_boundary {n : ℕ} (g : C(Sphere n, ℝ)) (hg : ∀ z, g z ≤ 1)
    (hg0 : ∀ z, 0 ≤ g z) (z : Sphere n) :
    diskControl g hg (boundaryInclusion n z) = g z := by
  rw [← diskPoint_boundary, diskControl_atPoint]
  change max (g z) (2 * (1 - 1)) = _
  rw [sub_self, mul_zero, max_eq_left (hg0 z)]

private theorem diskControl_collar {n : ℕ} (g : C(Sphere n, ℝ)) (hg : ∀ z, g z ≤ 1)
    (x : Disk n) : diskControl g hg x < 1 ↔ x ∈ diskCollar n {z | g z < 1} := by
  change diskControlValue g x < 1 ↔ _
  by_cases h : 1 / 2 < ‖x.1‖
  · rw [diskControlValue, dite_eq_left h, max_lt_iff]
    refine ⟨fun hh => ⟨⟨x,h⟩, hh.1, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨hy, by linarith [y.2]⟩
  · rw [diskControlValue, dite_eq_right h]
    exact ⟨fun hh => (lt_irrefl _ hh).elim, fun ⟨y, _, hy⟩ => (h (hy ▸ y.2)).elim⟩

variable {Z : Type w} [TopologicalSpace Z] [CWStructure Z]

private abbrev controlRegion {T : Type*} [TopologicalSpace T] (f : C(T, ℝ)) : Set T :=
  {x | f x < 1}

private structure CollarStage (A : Subcomplex Z) (n : ℕ) where
  control : C(skeletonLT Z n, ℝ)
  bounds : ∀ x, 0 ≤ control x ∧ control x ≤ 1
  zeros : ∀ x, control x = 0 ↔ x.1 ∈ A.carrier
  move : C(controlRegion control × unitInterval, controlRegion control)
  initial : ∀ x, move (x, 0) = x
  terminal : ∀ x, (move (x, 1)).1.1 ∈ A.carrier
  fixed : ∀ x t, x.1.1 ∈ A.carrier → move (x, t) = x
  decreases : ∀ x t, control (move (x, t)).1 ≤ control x.1

private def collarStageZero (A : Subcomplex Z) : CollarStage A 0 where
  control := ContinuousMap.const _ 0
  bounds _ := ⟨le_rfl, zero_le_one⟩
  zeros x := by
    have hx := x.2
    simp [skeletonLT] at hx
  move := ⟨Prod.fst, continuous_fst⟩
  initial _ := rfl
  terminal x := by
    have hx := x.1.2
    simp [skeletonLT] at hx
  fixed _ _ _ := rfl
  decreases _ _ := le_rfl

private def collarDisk {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n) (c : Cell Z n) :
    C(Disk n, ℝ) := by
  classical
  exact if c ∈ A.cells n then ContinuousMap.const _ 0
    else diskControl (S.control.comp (attachingMap n c)) (fun z => (S.bounds (attachingMap n c z)).2)

private theorem collarDisk_boundary {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n)
    (c : Cell Z n) (z : Sphere n) :
    collarDisk S c (boundaryInclusion n z) = S.control (attachingMap n c z) := by
  classical
  unfold collarDisk
  split
  · rename_i hc
    symm
    apply (S.zeros _).2
    exact characteristic_mem_subcomplex closureOpenCell A hc (boundaryInclusion n z)
  · exact diskControl_boundary _ _ (fun z => (S.bounds (attachingMap n c z)).1) z

private theorem collarDisk_bounds {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n)
    (c : Cell Z n) (x : Disk n) :
    0 ≤ collarDisk S c x ∧ collarDisk S c x ≤ 1 := by
  classical
  unfold collarDisk
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · have hr : ‖x.1‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
    have h := diskControl_bounds (S.control.comp (attachingMap n c))
      (fun z => (S.bounds (attachingMap n c z)).2) x
    exact ⟨(le_min zero_le_one (by linarith)).trans h.1, h.2⟩

private theorem collarDisk_zeros {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n)
    (c : Cell Z n) (x : Disk n) :
    collarDisk S c x = 0 ↔ characteristic Z n c x ∈ A.carrier := by
  classical
  rcases disk_interior_or_boundary n x with ⟨y,rfl⟩ | ⟨z,rfl⟩
  · rw [mem_subcomplex_of_mem_openCell_iff A (show
      characteristic Z n c (interiorInclusion n y) ∈ openCell Z n c from mem_range_self y)]
    unfold collarDisk
    split
    · simp [*]
    · rename_i hc
      have hr : ‖(interiorInclusion n y).1‖ < 1 := by
        change ‖y.1‖ < 1
        simpa only [Metric.mem_ball, dist_zero_right] using y.2
      have hv := (diskControl_bounds (S.control.comp (attachingMap n c))
        (fun z => (S.bounds (attachingMap n c z)).2) (interiorInclusion n y)).1
      refine ⟨fun h => ?_, fun h => (hc h).elim⟩
      change diskControlValue (S.control.comp (attachingMap n c)) (interiorInclusion n y) = 0 at h
      rw [h] at hv
      exact (not_le_of_gt (lt_min zero_lt_one (by linarith)) hv).elim
  · rw [collarDisk_boundary]
    exact S.zeros _

private theorem collarDisk_region {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n)
    (c : Cell Z n) (x : Disk n) :
    collarDisk S c x < 1 ↔ c ∈ A.cells n ∨ x ∈ diskCollar n
      (attachingMap n c ⁻¹' controlRegion S.control) := by
  classical
  unfold collarDisk
  split
  · simp [*]
  · rename_i hc
    simp only [hc, false_or]
    exact diskControl_collar _ _ _

private def nextControl {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n) :
    {f : C(skeletonLT Z (n+1), ℝ) //
       (∀ x, f (oldSkeletonInclusion Z n x) = S.control x) ∧
       (∀ c x, f (diskToSkeleton Z CWStructure.boundary_lands n c x) = collarDisk S c x)} :=
  ⟨Classical.choose (exists_attachment_pasting n S.control (collarDisk S) (collarDisk_boundary S)),
    Classical.choose_spec (exists_attachment_pasting n S.control (collarDisk S) (collarDisk_boundary S))⟩

private theorem nextControl_onAttachment {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n)
    (p : skeletonLT Z n ⊕ (Σ _ : Cell Z n, Disk n)) :
    (nextControl S).val (attachmentProjection Z CWStructure.boundary_lands n p) =
      p.elim S.control (fun z => collarDisk S z.1 z.2) := by
  cases p with
  | inl x => exact (nextControl S).property.1 x
  | inr x => exact (nextControl S).property.2 x.1 x.2

private theorem nextControl_preimage {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n)
    (p : skeletonLT Z n ⊕ (Σ _ : Cell Z n, Disk n)) :
    attachmentProjection Z CWStructure.boundary_lands n p ∈ controlRegion (nextControl S).val ↔
      p ∈ neighborhoodAttachmentSource A n (controlRegion S.control) := by
  change (nextControl S).val _ < 1 ↔ _
  rw [nextControl_onAttachment]
  cases p with
  | inl x => rfl
  | inr x => exact collarDisk_region S x.1 x.2

/-- Radial motion decreases the radial term, and the subsequent motion
in the older skeleton decreases the attaching-direction term. -/
private theorem nextMove_decreases {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n)
    (p : neighborhoodAttachmentSource A n (controlRegion S.control)) (t : unitInterval)
    (y : skeletonLT Z (n+1))
    (hy : y.val = attachmentHomotopy A n S.move S.initial (p.val,t)) :
    (nextControl S).val y ≤
      (nextControl S).val (attachmentProjection Z CWStructure.boundary_lands n p.val) := by
  classical
  have hold (x : skeletonLT Z n) (he : y.val = x.val) :
      (nextControl S).val y = S.control x := by
    rw [show y = oldSkeletonInclusion Z n x from Subtype.ext he, (nextControl S).property.1]
  rw [nextControl_onAttachment]
  obtain ⟨p, hp⟩ := p
  cases p with
  | inl x =>
    change x ∈ controlRegion S.control at hp
    simp only [attachmentHomotopy, dite_eq_left hp] at hy
    rw [hold _ hy]
    exact S.decreases ⟨x,hp⟩ t
  | inr p =>
    rcases p with ⟨c,x⟩
    change c ∈ A.cells n ∨ x ∈ diskCollar n
      (attachingMap n c ⁻¹' controlRegion S.control) at hp
    by_cases hc : c ∈ A.cells n
    · simp only [attachmentHomotopy, ite_eq_left hc] at hy
      rw [show y = diskToSkeleton Z CWStructure.boundary_lands n c x from Subtype.ext hy,
        (nextControl S).property.2]
      exact le_rfl
    · have hx := hp.resolve_left hc
      let q := collarCoordinates n (attachingMap n c ⁻¹' controlRegion S.control) ⟨x,hx⟩
      let g := S.control.comp (attachingMap n c)
      have hg (z) : g z ≤ 1 := (S.bounds _).2
      have hval (r : Radius) :
          collarDisk S c (diskPoint n (r,q.2.val)) =
            max (g q.2.val) (2 * (1 - (r : ℝ))) := by
        unfold collarDisk
        rw [ite_eq_right hc]
        exact diskControl_atPoint g hg r q.2.val
      have hinput : collarDisk S c x = max (g q.2.val) (2 * (1 - (q.1 : ℝ))) := by
        exact (congrArg (collarDisk S c)
          (diskPoint_collarCoordinates n _ ⟨x,hx⟩)).symm.trans (hval q.1)
      simp only [attachmentHomotopy, ite_eq_right hc, dite_eq_left hx] at hy
      change y.val = P202.Topology.Collar.extend (radialMap c) (boundaryHomotopy c S.move) (q,t) at hy
      change _ ≤ collarDisk S c x
      rw [hinput]
      unfold P202.Topology.Collar.extend at hy
      split at hy
      · let r := advance q.1 t
        change y.val = characteristic Z n c (diskPoint n (r,q.2.val)) at hy
        rw [show y = diskToSkeleton Z CWStructure.boundary_lands n c
          (diskPoint n (r,q.2.val)) from Subtype.ext hy, (nextControl S).property.2, hval]
        have hr : (q.1 : ℝ) ≤ (r : ℝ) :=
          le_min (le_add_of_nonneg_right t.2.1) q.1.2.2
        exact max_le_max le_rfl (by linarith)
      · let z : controlRegion S.control := ⟨attachingMap n c q.2.val, q.2.property⟩
        let x' := S.move (z, remaining q.1 t)
        rw [hold x'.val hy]
        exact (S.decreases z (remaining q.1 t)).trans (le_max_left ..)

private structure CollarStep {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n) where
  stage : CollarStage A (n+1)
  control_old : ∀ x, stage.control (oldSkeletonInclusion Z n x) = S.control x
  move_old : ∀ (x : controlRegion S.control) (t : unitInterval),
    (stage.move (⟨oldSkeletonInclusion Z n x.val, by
      change stage.control (oldSkeletonInclusion Z n x.val) < 1
      rw [control_old]
      exact x.property⟩, t)).1.1 = (S.move (x,t)).1.1

/-- Glue the explicit radial homotopy, retaining its formula on each
attachment so that the glued homotopy inherits the control inequality. -/
private def collarStep {A : Subcomplex Z} {n : ℕ} (S : CollarStage A n) : CollarStep S := by
  classical
  let f := (nextControl S).val
  let V := controlRegion f
  let q := attachmentProjection Z CWStructure.boundary_lands n
  let W := controlRegion S.control
  have hW : IsOpen W := isOpen_lt S.control.continuous continuous_const
  have hV : IsOpen V := isOpen_lt f.continuous continuous_const
  have hAW (x : skeletonLT Z n) (hx : x.val ∈ A.carrier) : x ∈ W := by
    change S.control x < 1
    rw [(S.zeros x).2 hx]
    exact zero_lt_one
  let G := attachmentHomotopy A n S.move S.initial
  have hg (p : q ⁻¹' V) (t : unitInterval) :
      ∃ y : skeletonLT Z (n+1), y.1 = G (p.1,t) := by
    obtain ⟨y, _, hy⟩ := attachmentHomotopy_mem closureOpenCell A n hAW S.move S.initial
      ⟨p.val, (nextControl_preimage S p.val).mp p.property⟩ t
    exact ⟨y,hy⟩
  let g (p : (q ⁻¹' V) × unitInterval) := Classical.choose (hg p.1 p.2)
  have hg_eq (p : (q ⁻¹' V) × unitInterval) : (g p).val = G (p.1.1,p.2) :=
    Classical.choose_spec (hg p.1 p.2)
  have hg_mem (p : (q ⁻¹' V) × unitInterval) : g p ∈ V :=
    lt_of_le_of_lt
      (nextMove_decreases S ⟨p.1.1, (nextControl_preimage S _).mp p.1.2⟩ p.2 _ (hg_eq p)) p.1.2
  have hg_cont : Continuous g := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    refine ((continuousOn_attachmentHomotopy A n hW S.move S.initial).comp_continuous
      (continuous_subtype_val.prodMap continuous_id) ?_).congr ?_
    · intro p
      exact ⟨(nextControl_preimage S _).mp p.1.2, mem_univ _⟩
    · intro p
      exact (hg_eq p).symm
  let G' : C((q ⁻¹' V) × unitInterval, V) := ⟨fun p => ⟨g p, hg_mem p⟩, hg_cont.subtype_mk _⟩
  have hfiber (x y : q ⁻¹' V) (t : unitInterval) (e : q x.1 = q y.1) :
      G' (x,t) = G' (y,t) := by
    apply Subtype.ext
    apply Subtype.ext
    change (g (x,t)).val = (g (y,t)).val
    rw [hg_eq, hg_eq]
    exact attachmentHomotopy_factorsThrough closureOpenCell A n hAW S.move S.initial S.fixed t e
  let hex := exists_quotient_homotopy (CWStructure.attachment_quotient n) hV G' hfiber
  let H := Classical.choose hex
  have H_eq (x : q ⁻¹' V) (t : unitInterval) :
      (H (⟨q x.1,x.2⟩, t)).1.1 = G (x.1,t) :=
    (congrArg (fun y : V => y.1.1) (Classical.choose_spec hex x t)).trans (hg_eq (x,t))
  have lift (x : V) : ∃ p : q ⁻¹' V, (⟨q p.1,p.2⟩ : V) = x := by
    obtain ⟨p,hp⟩ := (CWStructure.attachment_quotient n).surjective x.val
    have hmem : p ∈ q ⁻¹' V := by
      change q p ∈ V
      change q p = x.val at hp
      rw [hp]
      exact x.property
    exact ⟨⟨p, hmem⟩, Subtype.ext hp⟩
  refine ⟨⟨f, ?_, ?_, H, ?_, ?_, ?_, ?_⟩, (nextControl S).property.1, ?_⟩
  · intro x
    obtain ⟨p,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
    change (0 ≤ (nextControl S).val (q p)) ∧ (nextControl S).val (q p) ≤ 1
    dsimp only [q]
    rw [nextControl_onAttachment]
    cases p with
    | inl y => exact S.bounds y
    | inr y => exact collarDisk_bounds S y.1 y.2
  · intro x
    obtain ⟨p,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
    cases p with
    | inl y =>
      change (nextControl S).val (oldSkeletonInclusion Z n y) = 0 ↔ y.val ∈ A.carrier
      rw [(nextControl S).property.1]
      exact S.zeros y
    | inr y =>
      change (nextControl S).val (diskToSkeleton Z CWStructure.boundary_lands n y.1 y.2) = 0 ↔ _
      rw [(nextControl S).property.2]
      exact collarDisk_zeros S y.1 y.2
  · intro x
    obtain ⟨p,rfl⟩ := lift x
    exact Subtype.ext (Subtype.ext ((H_eq p 0).trans (attachmentHomotopy_zero A n S.move S.initial p.1)))
  · intro x
    obtain ⟨p,rfl⟩ := lift x
    rw [H_eq]
    exact attachmentHomotopy_terminal closureOpenCell A n S.move S.initial S.terminal
      ⟨p.val, (nextControl_preimage S _).mp p.property⟩
  · intro x t hx
    obtain ⟨p,rfl⟩ := lift x
    exact Subtype.ext (Subtype.ext ((H_eq p t).trans
      (attachmentHomotopy_fixed closureOpenCell A n hAW S.move S.initial S.fixed p.1 t hx)))
  · intro x t
    obtain ⟨p,rfl⟩ := lift x
    exact nextMove_decreases S ⟨p.val, (nextControl_preimage S _).mp p.property⟩ t _ (H_eq p t)
  · intro x t
    have hp : q (.inl x.val) ∈ V := (nextControl_preimage S _).mpr x.property
    have he := H_eq ⟨.inl x.val, hp⟩ t
    change (H (⟨oldSkeletonInclusion Z n x.val, hp⟩, t)).1.1 =
      attachmentHomotopy A n S.move S.initial (.inl x.val,t) at he
    simp only [attachmentHomotopy, dite_eq_left x.property] at he
    exact he

private def collarStages (A : Subcomplex Z) : ∀ n, CollarStage A n
  | 0 => collarStageZero A
  | n+1 => (collarStep (collarStages A n)).stage

private def stageInclusion {m n : ℕ} (hmn : m ≤ n) (x : skeletonLT Z m) : skeletonLT Z n :=
  ⟨x.1, skeletonLT_mono hmn x.2⟩

private theorem collarControl_compatible (A : Subcomplex Z) {m n : ℕ} (hmn : m ≤ n)
    (x : skeletonLT Z m) :
    (collarStages A n).control (stageInclusion hmn x) = (collarStages A m).control x := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    exact ((collarStep (collarStages A n)).control_old (stageInclusion h x)).trans ih

private def stageRegionInclusion (A : Subcomplex Z) {m n : ℕ} (hmn : m ≤ n)
    (x : controlRegion (collarStages A m).control) :
    controlRegion (collarStages A n).control :=
  ⟨stageInclusion hmn x.1, by
    change (collarStages A n).control (stageInclusion hmn x.1) < 1
    rw [collarControl_compatible]
    exact x.2⟩

private theorem collarMove_compatible (A : Subcomplex Z) {m n : ℕ} (hmn : m ≤ n)
    (x : controlRegion (collarStages A m).control) (t : unitInterval) :
    ((collarStages A n).move (stageRegionInclusion A hmn x,t)).1.1 =
      ((collarStages A m).move (x,t)).1.1 := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    exact ((collarStep (collarStages A n)).move_old (stageRegionInclusion A h x) t).trans ih

private def collarControlValue (A : Subcomplex Z) (x : Z) : ℝ :=
  (collarStages A (Classical.choose (exists_mem_skeletonLT x))).control
    ⟨x, Classical.choose_spec (exists_mem_skeletonLT x)⟩

private theorem collarControlValue_at (A : Subcomplex Z) (n : ℕ) (x : skeletonLT Z n) :
    collarControlValue A x.val = (collarStages A n).control x := by
  let m := Classical.choose (exists_mem_skeletonLT x.val)
  let z : skeletonLT Z m := ⟨x.val, Classical.choose_spec (exists_mem_skeletonLT x.val)⟩
  change (collarStages A m).control z = _
  rcases le_total m n with h | h
  · exact (collarControl_compatible A h z).symm
  · exact collarControl_compatible A h x

private def collarControl (A : Subcomplex Z) : C(Z, ℝ) := ⟨collarControlValue A, by
  apply continuous_def.2
  intro U hU
  apply (isOpen_iff_characteristic _).2
  intro n c
  have hf : Continuous (fun x : Disk n =>
      collarControlValue A (characteristic Z n c x)) := by
    refine ((collarStages A (n+1)).control.continuous.comp
      (continuous_diskToSkeleton n c)).congr ?_
    intro x
    exact (collarControlValue_at A (n+1) (diskToSkeleton Z CWStructure.boundary_lands n c x)).symm
  exact hU.preimage hf⟩

private abbrev collarRegion (A : Subcomplex Z) := controlRegion (collarControl A)

private def stageOfPoint (A : Subcomplex Z) (n : ℕ) (x : ↥(collarRegion A ∩ skeletonLT Z n)) :
    controlRegion (collarStages A n).control :=
  ⟨⟨x.1,x.2.2⟩, by
    change (collarStages A n).control ⟨x.1,x.2.2⟩ < 1
    rw [← collarControlValue_at]
    exact x.2.1⟩

private def collarMovement (A : Subcomplex Z) (n : ℕ) :
    C(↥(collarRegion A ∩ skeletonLT Z n) × unitInterval, collarRegion A) := by
  let J : controlRegion (collarStages A n).control → collarRegion A := fun x =>
    ⟨x.1.1, by
      change collarControlValue A x.1.1 < 1
      rw [collarControlValue_at]
      exact x.2⟩
  have hJ : Continuous J := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hs : Continuous (stageOfPoint A n) :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact ⟨fun p => J ((collarStages A n).move (stageOfPoint A n p.1,p.2)),
    hJ.comp ((collarStages A n).move.continuous.comp (hs.prodMap continuous_id))⟩

private def assembledCollar (A : Subcomplex Z) :
    SkeletalNeighborhoodData A.carrier (collarRegion A) where
  contains x hx := by
    obtain ⟨n, hn⟩ := exists_mem_skeletonLT x
    change collarControlValue A x < 1
    rw [collarControlValue_at A n ⟨x,hn⟩, ((collarStages A n).zeros ⟨x,hn⟩).2 hx]
    exact zero_lt_one
  open_on_skeleton _ := (isOpen_lt (collarControl A).continuous continuous_const).preimage continuous_subtype_val
  homotopy := collarMovement A
  compatible m n x hm hn t := by
    apply Subtype.ext
    rcases le_total m n with h | h
    · exact (collarMove_compatible A h (stageOfPoint A m ⟨x,hm⟩) t).symm
    · exact collarMove_compatible A h (stageOfPoint A n ⟨x,hn⟩) t
  initial n x := congrArg (fun y : controlRegion (collarStages A n).control => y.1.1)
    ((collarStages A n).initial (stageOfPoint A n x))
  terminal n x := (collarStages A n).terminal (stageOfPoint A n x)
  fixed n x t hx := congrArg (fun y : controlRegion (collarStages A n).control => y.1.1)
    ((collarStages A n).fixed (stageOfPoint A n x) t hx)

private def contractionAtVertex (X : BasedSpace.{w}) [CWStructure X.space]
    (h : P202Specs.WedgeHomology.IsVertex X) : ControlledContraction X := by
  let A := P202.WedgeHomology.vertexSubcomplex X h
  have hA := P202.WedgeHomology.vertexSubcomplex_carrier X h
  let S := assembledCollar A
  let H : C(unitInterval × collarRegion A, collarRegion A) :=
    ⟨fun p => S.assembled (p.2,p.1),
      (S.continuous_assembled characteristicProjectionQuotient).comp continuous_swap⟩
  have hH (x : collarRegion A) (t : unitInterval) (n : ℕ) (hn : x.val ∈ skeletonLT X.space n) :
      H (t,x) = collarMovement A n (⟨x.1,x.2,hn⟩,t) :=
    S.assembled_eq n ⟨x.1,x.2,hn⟩ t
  refine controlledContractionOfLocal (collarControl A) ?_ ?_ H ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨n, hn⟩ := exists_mem_skeletonLT x
    change 0 ≤ collarControlValue A x
    rw [collarControlValue_at A n ⟨x,hn⟩]
    exact ((collarStages A n).bounds ⟨x,hn⟩).1
  · intro x
    obtain ⟨n, hn⟩ := exists_mem_skeletonLT x
    change collarControlValue A x = 0 ↔ _
    rw [collarControlValue_at A n ⟨x,hn⟩, (collarStages A n).zeros, hA]
    rfl
  · intro x
    obtain ⟨n, hn⟩ := exists_mem_skeletonLT x.val
    rw [hH x 0 n hn]
    exact Subtype.ext (S.initial n ⟨x.1,x.2,hn⟩)
  · intro x
    obtain ⟨n, hn⟩ := exists_mem_skeletonLT x.val
    rw [hH x 1 n hn]
    have hx := S.terminal n ⟨x.1,x.2,hn⟩
    exact mem_singleton_iff.mp
      ((congrArg (fun U : Set X.space => (collarMovement A n (⟨x.1,x.2,hn⟩,1)).val ∈ U)
        hA).mp hx)
  · intro t x hx
    obtain ⟨n, hn⟩ := exists_mem_skeletonLT x.val
    rw [hH x t n hn]
    have hxA : x.1 ∈ A.carrier := by rw [hA]; exact hx
    exact Subtype.ext (S.fixed n ⟨x.1,x.2,hn⟩ t hxA)
  · intro t x
    obtain ⟨n, hn⟩ := exists_mem_skeletonLT x.val
    rw [hH x t n hn]
    let y := stageOfPoint A n ⟨x.1,x.2,hn⟩
    let z := (collarStages A n).move (y,t)
    change collarControlValue A z.1.1 ≤ collarControlValue A y.1.1
    rw [collarControlValue_at A n z.1, collarControlValue_at A n y.1]
    exact (collarStages A n).decreases y t

end CellularCollars

theorem smashKunneth : Specs.smashKunneth_type.{u,w} := by
  intro K _ X Y _ _ hX hY hfin n
  let D := contractionAtVertex X hX
  let E := contractionAtVertex Y hY
  exact smashKunneth_of_neighborhoods K X Y (controlledPointData D) (controlledPointData E)
    rfl rfl (controlledProductNeighborhood D E) hfin n


end JointGeometry.FieldProducts
