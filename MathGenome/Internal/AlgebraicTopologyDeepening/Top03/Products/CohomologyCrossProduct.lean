import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.CohomologyCrossProduct
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.ProductPairs

/-! Relative cohomology cross products from the native cup product. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.RelativeCupProduct P202Specs.CupProduct P202Specs.AlexanderWhitney
open P202.ThomClass (Chain TensorTotal totalTensorComplex tensorTotalBoundary
  tensorLeftBoundary tensorRightBoundary tensorTotalMap)
open Top03Specs.CohomologyCrossProduct
open Top03Specs.TensorQuotient (relativeTotal tensorProjection)

namespace Top03.Products

universe u v
variable (R : Type u) [CommRing R]

def cohomologyCrossProduct_conditional : Top03Specs.CohomologyCrossProduct.product_type.{u,v} :=
  product_value.{u,v}

def tensorCochain_conditional : tensorCochain_type.{u,v} :=
  tensorCochain_value.{u,v}

private lemma pullback_comp {P Q T : Pair.{v}} (f : P ⟶ Q) (g : Q ⟶ T)
    (n : ℕ) (x : HR R T n) :
    relativePullback R (f ≫ g) n x = relativePullback R f n (relativePullback R g n x) := by
  change ((relativeCohomologyFunctor R R (n : ℤ)).map (f ≫ g).op) x = _
  rw [op_comp, Functor.map_comp]
  rfl

theorem cohomologyCrossProduct_natural_conditional : Top03Specs.CohomologyCrossProduct.naturality_type.{u,v} := by
  intro R _ P P' Q Q' f g hP hQ hP' hQ' p q a b
  simp only [Top03Specs.CohomologyCrossProduct.product, LinearMap.comp_apply,
    TensorProduct.map_tmul]
  rw [(P202.RelativeCupProduct.cupProductOfComparison R
    P202.RelativeCupProduct.comparison).naturality]
  have hleft : (Expected.productPairMap f g).leftMap ≫ Expected.fstPairMap P' Q' =
      Expected.fstPairMap P Q ≫ f := fstPairMap_natural f g
  have hright : (Expected.productPairMap f g).rightMap ≫ Expected.sndPairMap P' Q' =
      Expected.sndPairMap P Q ≫ g := sndPairMap_natural f g
  rw [← pullback_comp, ← pullback_comp, hleft, hright, pullback_comp, pullback_comp]

private lemma forget_pullback {P Q : Pair.{v}} (f : P ⟶ Q) (n : ℕ) (x : HR R Q n) :
    forget R P n (relativePullback R f n x) = hPullback R f.map n (forget R Q n x) := by
  have h := congrArg (fun m => homologyMap m (n : ℤ)) (cochainSequenceMap R R f).comm₁₂
  change homologyMap ((relativeCochainFunctor R R).map f.op ≫ relativeToAbsolute R R P) (n : ℤ) =
    homologyMap (relativeToAbsolute R R Q ≫ (ordinaryCochainFunctor R R).map f.map.op) (n : ℤ) at h
  rw [homologyMap_comp, homologyMap_comp] at h
  exact congrArg (fun k => k x) h

theorem cohomologyCrossProduct_absolute_conditional : absolute_type.{u,v} := by
  intro R _ P Q hP hQ p q a b ordinaryRing
  simp only [Top03Specs.CohomologyCrossProduct.product, LinearMap.comp_apply,
    TensorProduct.map_tmul]
  rw [(P202.RelativeCupProduct.cupProductOfComparison R
    P202.RelativeCupProduct.comparison).absolute _ _ _ _ _ _ ordinaryRing]
  rw [forget_pullback, forget_pullback]
  rfl

theorem tensorCochain_coboundary_conditional : tensorCochain_coboundary_type.{u,v} := by
  intro R _ K L p q n h a b
  let ev := (LinearMap.mul' R R).comp (TensorProduct.map a b)
  have hl (z : K.X (p+1) ⊗[R] L.X q) :
      ev (tensorLeftBoundary R K L p q z) =
        (LinearMap.mul' R R).comp (TensorProduct.map (a.comp (K.d (p+1) p).hom) b) z := by
    simp only [ev, tensorLeftBoundary, LinearMap.rTensor_def, LinearMap.comp_apply,
      TensorProduct.map_map, LinearMap.comp_id]
  have hr (z : K.X p ⊗[R] L.X (q+1)) :
      ev (tensorRightBoundary R K L p q z) =
        (LinearMap.mul' R R).comp (TensorProduct.map a (b.comp (L.d (q+1) q).hom)) z := by
    simp only [ev, tensorRightBoundary, LinearMap.lTensor_def, LinearMap.comp_apply,
      TensorProduct.map_map, LinearMap.comp_id]
  apply LinearMap.ext
  intro z
  have hd : (totalTensorComplex R K L).d (n+1) n =
      ModuleCat.ofHom (tensorTotalBoundary R K L n) := by
    simp only [totalTensorComplex, ChainComplex.of_d]
  rw [hd]
  change ev (tensorLeftBoundary R K L p q (z ⟨(p+1,q), by omega⟩) +
    (-1 : ℤ)^p • tensorRightBoundary R K L p q (z ⟨(p,q+1), by omega⟩)) = _
  simp only [map_add, map_zsmul, hl, hr]
  rfl

private lemma degreeEmbedding_nat (n : ℕ) : (degreeEmbedding 0).f n = (n : ℤ) := by
  change (0 : ℤ) + (n : ℤ) = n
  simp

private lemma extend_degree_map {K L : Chain.{u,v} R} (f : K ⟶ L) (n : ℕ) :
    (extendMap f (degreeEmbedding 0)).f (n : ℤ) ≫ (degreeIso R L n).hom =
      (degreeIso R K n).hom ≫ f.f n := by
  rw [extendMap_f f _ (degreeEmbedding_nat n)]
  change (degreeIso R K n).hom ≫ f.f n ≫ (degreeIso R L n).inv ≫
    (degreeIso R L n).hom = _
  simp

private lemma extend_degree_boundary (K : Chain.{u,v} R) (n : ℕ) :
    (K.extend (degreeEmbedding 0)).d ((n+1 : ℕ) : ℤ) (n : ℤ) =
      (degreeIso R K (n+1)).hom ≫ K.d (n+1) n ≫ (degreeIso R K n).inv :=
  extend_d_eq _ _ (degreeEmbedding_nat (n+1)) (degreeEmbedding_nat n)

open P202.CohomologyExcisionMV (relativeExtensionIso)

private lemma lowerCochain_cocycle (P : Pair.{v}) (n : ℕ)
    (a : (relativeCochains R R P).cycles (n : ℤ)) :
    (lowerCochain R P n ((relativeCochains R R P).iCycles (n : ℤ) a)).comp
      ((nonnegative R R P).d (n+1) n).hom = 0 := by
  let K := nonnegative R R P
  let i := (relativeExtensionIso R P).hom
  have hcomm := i.comm ((n+1 : ℕ) : ℤ) (n : ℤ)
  change i.f _ ≫ (ordinary R R P).d _ _ = (K.extend (degreeEmbedding 0)).d _ _ ≫ i.f _ at hcomm
  rw [extend_degree_boundary R K n] at hcomm
  have h := congrArg (fun f => (degreeIso R K (n+1)).inv ≫ f) hcomm
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  have hz := congrArg (fun k => k a)
    ((relativeCochains R R P).iCycles_d (n : ℤ) ((n+1 : ℕ) : ℤ))
  apply LinearMap.ext
  intro x
  change (show (ordinary R R P).X (n : ℤ) →ₗ[R] R from (relativeCochains R R P).iCycles (n : ℤ) a)
    ((K.d (n+1) n ≫ (degreeIso R K n).inv ≫ i.f (n : ℤ)) x) = 0
  rw [← h]
  exact congrArg (fun b : (ordinary R R P).X ((n+1 : ℕ) : ℤ) →ₗ[R] R =>
    b (((degreeIso R K (n+1)).inv ≫ i.f ((n+1 : ℕ) : ℤ)) x)) hz

open P202.RelativeCupProduct (relativeValueLinear)

private lemma lowerCochain_projection (P : Pair.{v}) (n : ℕ)
    (a : (relativeCochains R R P).X (n : ℤ)) (x : Chains R P.space n) :
    lowerCochain R P n a ((projection (chainFunctor R R) P).f n x) =
      relativeValueLinear R P n a x := by
  let π := projection (chainFunctor R R) P
  let e := degreeEmbedding 0
  let i := (relativeExtensionIso R P).hom
  let : Limits.PreservesColimitsOfShape Limits.WalkingParallelPair (e.extendFunctor (ModuleCat.{max u v} R)) :=
    P202.CohomologyExcisionMV.extend_preserves_colimits e _
  have he : extendMap π e ≫ i = projection (ordinaryFunctor R R) P :=
    Limits.PreservesCokernel.π_iso_hom (e.extendFunctor _) (inclusion (chainFunctor R R) P)
  have hm := extend_degree_map R π n
  have h := congrArg (fun f => (degreeIso R (complex R R P.space) n).inv ≫ f ≫
      (degreeIso R (nonnegative R R P) n).inv ≫ i.f (n : ℤ)) hm
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc] at h
  have hπ := congrArg (fun f => f.f (n : ℤ)) he
  change (extendMap π e).f (n : ℤ) ≫ i.f (n : ℤ) = _ at hπ
  rw [hπ] at h
  exact congrArg (fun f => (show (ordinary R R P).X (n : ℤ) →ₗ[R] R from a) (f x)) h.symm

private lemma relativeTensorCochain_cocycle (P Q : Pair.{v}) (p q : ℕ)
    (a : (relativeCochains R R P).cycles (p : ℤ))
    (b : (relativeCochains R R Q).cycles (q : ℤ)) :
    (tensorDual R P Q).d ((p+q : ℕ) : ℤ) ((p+q+1 : ℕ) : ℤ)
      (relativeTensorCochain R P Q p q ((relativeCochains R R P).iCycles (p : ℤ) a)
        ((relativeCochains R R Q).iCycles (q : ℤ) b)) = 0 := by
  let K := nonnegative R R P
  let L := nonnegative R R Q
  let T := relativeTotal R P Q
  let α := lowerCochain R P p ((relativeCochains R R P).iCycles (p : ℤ) a)
  let β := lowerCochain R Q q ((relativeCochains R R Q).iCycles (q : ℤ) b)
  let E := tensorCochain R K L p q (p+q) rfl α β
  have hd : E.comp (T.d (p+q+1) (p+q)).hom = 0 := by
    unfold E
    rw [tensorCochain_coboundary_conditional R K L p q (p+q) rfl,
      lowerCochain_cocycle R P p a, lowerCochain_cocycle R Q q b]
    simp [tensorCochain, TensorProduct.map_zero_left, TensorProduct.map_zero_right]
  apply LinearMap.ext
  intro x
  change E (((T.extend (degreeEmbedding 0)).d ((p+q+1 : ℕ) : ℤ) ((p+q : ℕ) : ℤ) ≫
    (degreeIso R T (p+q)).hom) x) = 0
  rw [extend_degree_boundary R T (p+q)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ModuleCat.comp_apply]
  exact LinearMap.congr_fun hd ((degreeIso R T (p+q+1)).hom x)

open Top03.Products.Expected (productSubspaces)
open P202.RelativeCupProduct (sumValueLinear)

private lemma aw_projection_degree (e : Top03Specs.QuotientEZ.Comparison.{u,v} R)
    (P Q : Pair.{v}) (n : ℕ) (x : Chains R (Expected.productSubspaces P Q).space n) :
    (degreeIso R (relativeTotal R P Q) n).hom
      ((e.aw P Q).f (n : ℤ) ((sumProjection R (Expected.productSubspaces P Q)).f (n : ℤ)
        ((ordinaryNonnegativeIso R R (Expected.productSubspaces P Q).space n).inv x))) =
    (tensorProjection R P Q).f n ((P202.EilenbergZilber.comparison R P.space Q.space).toTensor.f n x) := by
  let A := (P202.EilenbergZilber.comparison R P.space Q.space).toTensor
  let t := tensorProjection R P Q
  let D := relativeTotal R P Q
  let S := Expected.productSubspaces P Q
  have h : sumProjection R S ≫ e.aw P Q = extendMap (A ≫ t) (degreeEmbedding 0) := by
    rw [extendMap_comp]
    exact e.aw_projection P Q
  have h' := congrArg (fun f => (ordinaryNonnegativeIso R R S.space n).inv ≫
    f.f (n : ℤ) ≫ (degreeIso R D n).hom) h
  rw [extend_degree_map R (A ≫ t) n] at h'
  change _ = (ordinaryNonnegativeIso R R S.space n).inv ≫
    (ordinaryNonnegativeIso R R S.space n).hom ≫ (A ≫ t).f n at h'
  simp only [Iso.inv_hom_id_assoc] at h'
  exact congrArg (fun f => f x) h'

private lemma aw_tensorCochain_value (e : Top03Specs.QuotientEZ.Comparison.{u,v} R)
    (P Q : Pair.{v}) (p q : ℕ)
    (a : (relativeCochains R R P).X (p : ℤ)) (b : (relativeCochains R R Q).X (q : ℤ)) :
    sumValueLinear R (Expected.productSubspaces P Q) (p+q)
      (((dualComplexFunctor R R (ComplexShape.down ℤ)).map (e.aw P Q).op).f
        ((p+q : ℕ) : ℤ) (relativeTensorCochain R P Q p q a b)) =
    cup R (Expected.productSubspaces P Q).space p q
      (pullback R (firstProjection P.space Q.space) p (relativeValueLinear R P p a))
      (pullback R (secondProjection P.space Q.space) q (relativeValueLinear R Q q b)) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ R
    (Chains R (Expected.productSubspaces P Q).space (p+q))).ext
  intro s
  let x : Chains R (Expected.productSubspaces P Q).space (p+q) := Finsupp.single s 1
  let K := nonnegative R R P
  let L := nonnegative R R Q
  let α := lowerCochain R P p a
  let β := lowerCochain R Q q b
  change tensorCochain R K L p q (p+q) rfl α β
      ((degreeIso R (relativeTotal R P Q) (p+q)).hom
        ((e.aw P Q).f ((p+q : ℕ) : ℤ)
          ((sumProjection R (Expected.productSubspaces P Q)).f ((p+q : ℕ) : ℤ)
            ((ordinaryNonnegativeIso R R (Expected.productSubspaces P Q).space (p+q)).inv x)))) =
    cup R _ p q _ _ x
  rw [aw_projection_degree R e P Q (p+q) x]
  change (LinearMap.mul' R R) (TensorProduct.map α β
      (TensorProduct.map ((projection (chainFunctor R R) P).f p).hom
        ((projection (chainFunctor R R) Q).f q).hom
        (aw R P.space Q.space (p+q) (Finsupp.single s 1) ⟨(p,q), rfl⟩))) =
    cup R _ p q _ _ (Finsupp.single s 1)
  rw [P202.AlexanderWhitney.formula, one_smul]
  simp only [awComponent, TensorProduct.map_tmul, LinearMap.mul'_apply,
    P202.CupProduct.cup_single, one_mul]
  rw [show α = lowerCochain R P p a from rfl, show β = lowerCochain R Q q b from rfl,
    lowerCochain_projection, lowerCochain_projection]
  change _ = relativeValueLinear R P p a
    (((chainMap R R (firstProjection P.space Q.space)).f p).hom
      (Finsupp.single (interval s 0 p (by omega)) 1)) *
    relativeValueLinear R Q q b (((chainMap R R (secondProjection P.space Q.space)).f q).hom
      (Finsupp.single (interval s p q (by omega)) 1))
  rw [P202.SingularChains.chainMap_single, P202.SingularChains.chainMap_single]
  change _ = relativeValueLinear R P p a (Finsupp.single
      (postSimplex (firstProjection P.space Q.space) p (interval s 0 p (by omega))) 1) *
    relativeValueLinear R Q q b (Finsupp.single
      (postSimplex (secondProjection P.space Q.space) q (interval s p q (by omega))) 1)
  rw [P202.AlexanderWhitney.post_interval, P202.AlexanderWhitney.post_interval]

theorem cohomologyCrossProduct_represents_conditional : represents_type.{u,v} := by
  intro R _ e P Q hP hQ p q a b
  let S := Expected.productSubspaces P Q
  let hS : S.IsOpen := ⟨hP.preimage continuous_fst, hQ.preimage continuous_snd⟩
  let f := Expected.fstPairMap P Q
  let g := Expected.sndPairMap P Q
  let α := cyclesMap ((relativeCochainFunctor R R).map f.op) (p : ℤ) a
  let β := cyclesMap ((relativeCochainFunctor R R).map g.op) (q : ℤ) b
  let d := (dualComplexFunctor R R (ComplexShape.down ℤ)).map (e.aw P Q).op
  let n : ℕ := p+q
  let E := relativeTensorCochain R P Q p q ((relativeCochains R R P).iCycles (p : ℤ) a)
      ((relativeCochains R R Q).iCycles (q : ℤ) b)
  let z := P202.RelativeCupProduct.cycleOfElement R (tensorDual R P Q) n E
    (relativeTensorCochain_cocycle R P Q p q a b)
  have hz : (tensorDual R P Q).iCycles (n : ℤ) z = E :=
    P202.RelativeCupProduct.iCycles_cycleOfElement R _ _ _ _
  obtain ⟨c, hc, hclass⟩ := (P202.RelativeCupProduct.cupProductOfComparison R
    P202.RelativeCupProduct.comparison).represents S hS p q α β
  refine ⟨z, hz, ?_⟩
  have ha : relativePullback R f p ((relativeCochains R R P).homologyπ (p : ℤ) a) =
      (relativeCochains R R S.leftPair).homologyπ (p : ℤ) α :=
    P202.RelativeCupProduct.relativePullback_class R f p a
  have hb : relativePullback R g q ((relativeCochains R R Q).homologyπ (q : ℤ) b) =
      (relativeCochains R R S.rightPair).homologyπ (q : ℤ) β :=
    P202.RelativeCupProduct.relativePullback_class R g q b
  have hc' : homologyMap d (n : ℤ) ((tensorDual R P Q).homologyπ (n : ℤ) z) =
      (sumCochains R S).homologyπ (n : ℤ) (cyclesMap d (n : ℤ) z) :=
    congrArg (fun k => k z) (homologyπ_naturality d (n : ℤ))
  simp only [Top03Specs.CohomologyCrossProduct.product, LinearMap.comp_apply, TensorProduct.map_tmul]
  change homologyMap (unionComparison R S) (n : ℤ)
      ((P202.RelativeCupProduct.cupProductOfComparison R P202.RelativeCupProduct.comparison).product
        S hS p q (relativePullback R f p ((relativeCochains R R P).homologyπ (p : ℤ) a) ⊗ₜ[R]
          relativePullback R g q ((relativeCochains R R Q).homologyπ (q : ℤ) b))) = _
  rw [ha, hb, hclass, hc']
  apply congrArg ((sumCochains R S).homologyπ (n : ℤ))
  apply P202.RelativeCupProduct.sumCocycleValue_injective R S n
  rw [hc]
  have hα := P202.RelativeCupProduct.relativeCocycleValue_pullback R f p a
  have hβ := P202.RelativeCupProduct.relativeCocycleValue_pullback R g q b
  change relativeCocycleValue R S.leftPair p α =
    pullback R (firstProjection P.space Q.space) p (relativeCocycleValue R P p a) at hα
  change relativeCocycleValue R S.rightPair q β =
    pullback R (secondProjection P.space Q.space) q (relativeCocycleValue R Q q b) at hβ
  rw [hα, hβ]
  have hi : (sumCochains R S).iCycles (n : ℤ) (cyclesMap d (n : ℤ) z) =
      d.f (n : ℤ) ((tensorDual R P Q).iCycles (n : ℤ) z) :=
    congrArg (fun k => k z) (cyclesMap_i d (n : ℤ))
  change _ = sumValueLinear R S n ((sumCochains R S).iCycles (n : ℤ) (cyclesMap d (n : ℤ) z))
  rw [hi, hz]
  exact (aw_tensorCochain_value R e P Q p q _ _).symm

end Top03.Products

universe v8_closure_fa2a0e980b52efac_u0 v8_closure_fa2a0e980b52efac_u1
noncomputable def _root_.«Top03».«Products».«cohomologyCrossProduct» : _root_.«Top03Specs».«CohomologyCrossProduct».«product_type».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1} :=
  @_root_.«Top03».«Products».«cohomologyCrossProduct_conditional».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1}
theorem _root_.«Top03».«Products».«cohomologyCrossProduct_absolute» : _root_.«Top03Specs».«CohomologyCrossProduct».«absolute_type».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1} :=
  @_root_.«Top03».«Products».«cohomologyCrossProduct_absolute_conditional».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1}
theorem _root_.«Top03».«Products».«cohomologyCrossProduct_natural» : _root_.«Top03Specs».«CohomologyCrossProduct».«naturality_type».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1} :=
  @_root_.«Top03».«Products».«cohomologyCrossProduct_natural_conditional».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1}
theorem _root_.«Top03».«Products».«cohomologyCrossProduct_represents» : _root_.«Top03Specs».«CohomologyCrossProduct».«represents_type».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1} :=
  @_root_.«Top03».«Products».«cohomologyCrossProduct_represents_conditional».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1}
noncomputable def _root_.«Top03».«Products».«tensorCochain» : _root_.«Top03Specs».«CohomologyCrossProduct».«tensorCochain_type».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1} :=
  @_root_.«Top03».«Products».«tensorCochain_conditional».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1}
theorem _root_.«Top03».«Products».«tensorCochain_coboundary» : _root_.«Top03Specs».«CohomologyCrossProduct».«tensorCochain_coboundary_type».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1} :=
  @_root_.«Top03».«Products».«tensorCochain_coboundary_conditional».{v8_closure_fa2a0e980b52efac_u0, v8_closure_fa2a0e980b52efac_u1}
