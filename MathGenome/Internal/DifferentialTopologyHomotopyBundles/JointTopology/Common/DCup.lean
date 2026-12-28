import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCup
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.CupProduct P202Specs.RelativeCupProduct P202Specs.CapProducts
open P202Specs.UniversalCoefficientsCohomology (evaluation quotientHomologyEquiv)
open P202.RelativeCupProduct
namespace JointTopology.DCup
open DCupSpec
universe u w
variable (R : Type u) [CommRing R]

abbrev singleL (P : Pair.{w}) : TwoSubspaces := ⟨P.space,P.subspace,∅⟩
abbrev singleR (P : Pair.{w}) : TwoSubspaces := ⟨P.space,∅,P.subspace⟩

abbrev dual := dualComplexFunctor R R (ComplexShape.down ℤ)

def restrictSum (T : TwoSubspaces.{w}) (B : Set T.space)
    (h : inclusion (ordinaryFunctor R R) ⟨T.space,B⟩ ≫ sumProjection R T = 0) :=
  cokernel.desc _ _ h

def mixedOp (T : TwoSubspaces.{w}) (B : Set T.space)
    (h : inclusion (ordinaryFunctor R R) ⟨T.space,B⟩ ≫ sumProjection R T = 0)
    (p k : ℕ) : HR R T.leftPair p →ₗ[R] HR R T.rightPair k →ₗ[R] HR R ⟨T.space,B⟩ (p+k) :=
  (LinearMap.llcomp R _ _ _
    (homologyMap ((dual R).map (restrictSum R T B h).op) ((p+k : ℕ) : ℤ)).hom).comp
      (sumHCup R T p k)

lemma rep (T : TwoSubspaces.{w}) (B : Set T.space)
    (h : inclusion (ordinaryFunctor R R) ⟨T.space,B⟩ ≫ sumProjection R T = 0)
    (p k : ℕ) (a : (relativeCochains R R T.leftPair).cycles (p : ℤ))
    (b : (relativeCochains R R T.rightPair).cycles (k : ℤ)) :
    ∃ c : (relativeCochains R R ⟨T.space,B⟩).cycles ((p+k : ℕ) : ℤ),
      relativeCocycleValue R ⟨T.space,B⟩ (p+k) c = cup R T.space p k
        (relativeCocycleValue R T.leftPair p a) (relativeCocycleValue R T.rightPair k b) ∧
      mixedOp R T B h p k (relativeClassMap R T.leftPair p a)
        (relativeClassMap R T.rightPair k b) = relativeClassMap R ⟨T.space,B⟩ (p+k) c := by
  let g := (dual R).map (restrictSum R T B h).op
  let c := relativeCycleCup R T p k a b
  let n : ℤ := ((p+k : ℕ) : ℤ)
  refine ⟨cyclesMap g n c, ?_, ?_⟩
  · have hg : g ≫ relativeToAbsolute R R ⟨T.space,B⟩ = sumToAbsolute R T := by
      unfold g relativeToAbsolute sumToAbsolute dual
      rw [← Functor.map_comp, ← op_comp]
      simp [projection, restrictSum]
    rw [← relativeCycleCup_value]
    unfold relativeCocycleValue sumCocycleValue
    congr 1
    have e := cyclesMap_i_assoc g n ((relativeToAbsolute R R ⟨T.space,B⟩).f n)
    rw [← comp_f, hg] at e
    exact congrArg (fun f => f c) e
  · change homologyMap g n (sumHCup R T p k _ _) = _
    rw [sumHCup_rep]
    exact congrArg (fun f => f c) (homologyπ_naturality g n)

lemma killL (T : TwoSubspaces.{w}) :
    inclusion (ordinaryFunctor R R) T.leftPair ≫ sumProjection R T = 0 := by
  have e := congrArg (fun f => biprod.inl ≫ f) (cokernel.condition (sumInclusion R T))
  simpa only [sumInclusion, sumProjection, biprod.inl_desc_assoc, biprod.inr_desc_assoc, comp_zero] using e
lemma killR (T : TwoSubspaces.{w}) :
    inclusion (ordinaryFunctor R R) T.rightPair ≫ sumProjection R T = 0 := by
  have e := congrArg (fun f => biprod.inr ≫ f) (cokernel.condition (sumInclusion R T))
  simpa only [sumInclusion, sumProjection, biprod.inl_desc_assoc, biprod.inr_desc_assoc, comp_zero] using e

def mixed : Mixed.{u,w} R where
  emptyIso X n := by
    have : IsIso (projection (ordinaryFunctor R R) (DCupSpec.empty X)) :=
      cokernel.π_of_zero (P202.GoodPairQuotient.empty_inclusion_eq_zero R X)
    exact (asIso (homologyMap (relativeToAbsolute R R (DCupSpec.empty X)) (n : ℤ))).toLinearEquiv.bijective
  left P := mixedOp R (singleL P) P.subspace (killL R _)
  right P := mixedOp R (singleR P) P.subspace (killR R _)
  leftRep P := rep R (singleL P) P.subspace (killL R _)
  rightRep P := rep R (singleR P) P.subspace (killR R _)

lemma comparison_rep (t : NaturalRelativeCupProduct.{u,w} R)
    (Q : TwoSubspaces.{w}) (hQ : Q.IsOpen) (p k : ℕ)
    (a : HR R Q.leftPair p) (b : HR R Q.rightPair k) :
    homologyMap (unionComparison R Q) ((p+k : ℕ) : ℤ)
      (t.product Q hQ p k (a ⊗ₜ[R] b)) = sumHCup R Q p k a b := by
  obtain ⟨a,rfl⟩ := relativeClassMap_surjective R _ _ a
  obtain ⟨b,rfl⟩ := relativeClassMap_surjective R _ _ b
  obtain ⟨c,hc,e⟩ := t.represents Q hQ p k a b
  rw [sumHCup_rep, ← sumCocycleValue_injective R Q (p+k)
    (hc.trans (relativeCycleCup_value R Q p k a b).symm)]
  exact e

lemma restrict_product (t : NaturalRelativeCupProduct.{u,w} R)
    (Q : TwoSubspaces.{w}) (hQ : Q.IsOpen) (p k : ℕ)
    (a : HR R Q.leftPair p) (b : HR R Q.rightPair k)
    (T : TwoSubspaces.{w}) (B : Set T.space)
    (h : inclusion (ordinaryFunctor R R) ⟨T.space,B⟩ ≫ sumProjection R T = 0)
    (f : T.Map Q) (hf : Set.MapsTo f.map B (Q.left ∪ Q.right)) :
    relativePullback R (show (⟨T.space,B⟩ : Pair) ⟶ Q.unionPair from ⟨f.map,hf⟩)
      (p+k) (t.product Q hQ p k (a ⊗ₜ[R] b)) =
    mixedOp R T B h p k (relativePullback R f.leftMap p a) (relativePullback R f.rightMap k b) := by
  let i : (⟨T.space,B⟩ : Pair) ⟶ Q.unionPair := ⟨f.map,hf⟩
  have e : relativeMap (ordinaryFunctor R R) i =
      restrictSum R T B h ≫ sumChainMap R f ≫ sumToUnion R Q := by
    apply (cancel_epi (projection (ordinaryFunctor R R) ⟨T.space,B⟩)).mp
    rw [projection_map, ← Category.assoc, show projection (ordinaryFunctor R R) _ ≫
        restrictSum R T B h = sumProjection R T from cokernel.π_desc _ _ _,
      sumProjection_map_assoc]
    simp only [sumProjection, sumToUnion, cokernel.π_desc, i]
  let n : ℤ := ((p+k : ℕ) : ℤ)
  change homologyMap ((dual R).map (relativeMap (ordinaryFunctor R R) i).op) n
    (t.product Q hQ p k (a ⊗ₜ[R] b)) =
    homologyMap ((dual R).map (restrictSum R T B h).op) n (sumHCup R T p k _ _)
  rw [← sumHCup_natural, ← comparison_rep R t Q hQ, e]
  simp only [op_comp, Functor.map_comp, homologyMap_comp, ModuleCat.comp_apply]
  rfl

lemma compatible (t : NaturalRelativeCupProduct.{u,w} R) : Compatible R (mixed R) t := by
  intro Q hQ p k a b
  have idpull (P : Pair.{w}) (n : ℕ) (x : HR R P n) : relativePullback R (𝟙 P) n x = x := by
    unfold relativePullback
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  constructor
  · let f : (singleL Q.leftPair).Map Q := ⟨𝟙 _,fun _ h => h,fun _ h => False.elim h⟩
    have e := restrict_product R t Q hQ p k a b _ _ (killL R _) f (fun _ h => Or.inl h)
    rw [show f.leftMap = 𝟙 Q.leftPair from rfl, idpull] at e
    exact e
  · let f : (singleR Q.rightPair).Map Q := ⟨𝟙 _,fun _ h => False.elim h,fun _ h => h⟩
    have e := restrict_product R t Q hQ p k a b _ _ (killR R _) f (fun _ h => Or.inr h)
    rw [show f.rightMap = 𝟙 Q.rightPair from rfl, idpull] at e
    exact e

section
variable {R} {s : ComplexShape ℤ}
  {K L : HomologicalComplex (ModuleCat.{max u w} R) s}
lemma push (g : K ⟶ L) (n : ℤ) (x : K.cycles n) :
    homologyMap g n (K.homologyπ n x) = L.homologyπ n (cyclesMap g n x) :=
  congrArg (fun f => f x) (homologyπ_naturality g n)

lemma push_i (g : K ⟶ L) (n : ℤ) (x : K.cycles n) :
    L.iCycles n (cyclesMap g n x) = g.f n (K.iCycles n x) :=
  congrArg (fun f => f x) (cyclesMap_i g n)

lemma lift_class (K : HomologicalComplex (ModuleCat.{max u w} R) s) (n : ℤ) :
    Function.Surjective (K.homologyπ n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

lemma class_equiv (K : HomologicalComplex (ModuleCat.{max u w} R) s) (n : ℤ)
    (x : K.cycles n) :
    quotientHomologyEquiv R K n (K.homologyπ n x) =
      (Submodule.quotEquivOfEq _ _ (by
        ext z
        constructor
        · rintro ⟨y,rfl⟩
          exact ⟨y,rfl⟩
        · rintro ⟨y,hy⟩
          exact ⟨y,Subtype.ext hy⟩) :
        _ ≃ₗ[R] _) ((K.sc n).moduleCatLeftHomologyData.π ((K.sc n).moduleCatCyclesIso.hom x)) := by
  unfold quotientHomologyEquiv
  rw [LinearEquiv.trans_apply]
  exact congrArg _ (congrArg (fun f => f x) (K.sc n).π_moduleCatCyclesIso_hom)
end

lemma natural (d : PairProducts.{u,w} R) : Natural R d := by
  intro P Q f p q z
  obtain ⟨z,rfl⟩ := lift_class (ordinary R R P) q z
  obtain ⟨c,hc⟩ := P202.CapProducts.projection_surjective R P q ((ordinary R R P).iCycles q z)
  let g := relativeMap (ordinaryFunctor R R) f
  let F := (ordinaryFunctor R R).map f.map
  have sq (n : ℤ) (x : (ordinaryComplex R R P.space).X n) :
      g.f n ((projection (ordinaryFunctor R R) P).f n x) =
      (projection (ordinaryFunctor R R) Q).f n (F.f n x) :=
    congrArg (fun e => e.f n x) (projection_map (ordinaryFunctor R R) f)
  have hc' : (projection (ordinaryFunctor R R) Q).f q (F.f q c) =
      (ordinary R R Q).iCycles q (cyclesMap g q z) := by rw [push_i, ← sq, hc]
  rw [push g]
  constructor
  · intro a
    obtain ⟨a,rfl⟩ := relativeClassMap_surjective R Q p a
    rw [relativePullback_class]
    obtain ⟨v,hv,ev⟩ := d.relative_represents P p q
      (cyclesMap ((relativeCochainFunctor R R).map f.op) _ a) z c hc
    obtain ⟨w,hw,ew⟩ := d.relative_represents Q p q a _ _ hc'
    unfold relativeClassMap
    rw [ev, ew]
    refine (push F _ v).trans (congrArg _ (P202.CapProducts.cycles_injective _ _ ?_))
    refine (push_i F _ v).trans ?_
    change (F.f _ ((ordinaryComplex R R P.space).iCycles _ v)) = (ordinaryComplex R R Q.space).iCycles _ w
    rw [hv, hw]
    have e := relativeCocycleValue_pullback R f p a
    unfold relativeCocycleValue at e
    rw [e]
    exact P202.CapProducts.ordinaryNatural R f.map p q _ c
  · intro a
    obtain ⟨a,rfl⟩ := lift_class (ordinaryCochains R R Q.space) (p : ℤ) a
    rw [P202.CupProduct.hPullback_homologyπ]
    obtain ⟨v,hv,ev⟩ := d.absolute_represents P p q
      (cyclesMap ((ordinaryCochainFunctor R R).map f.map.op) _ a) z c hc
    obtain ⟨w,hw,ew⟩ := d.absolute_represents Q p q a _ _ hc'
    rw [ev, ew, push]
    apply congrArg
    apply P202.CapProducts.cycles_injective
    rw [push_i, hv, hw, sq, P202.CupProduct.cocycleValue_pullback,
      P202.CapProducts.ordinaryNatural]

open P202Specs.UniversalCoefficientsCohomology (dualChain)
lemma eval_rep (K : ChainComplex (ModuleCat.{max u w} R) ℤ) (n : ℤ)
    (a : (dualChain R R K).cycles n) (z : K.cycles n) :
    evaluation R R K n ((dualChain R R K).homologyπ n a) (K.homologyπ n z) =
      (show K.X n →ₗ[R] R from (dualChain R R K).iCycles n a) (K.iCycles n z) := by
  simp only [P202Specs.UniversalCoefficientsCohomology.evaluation, LinearMap.comp_apply, LinearMap.lcomp_apply, LinearEquiv.coe_coe]
  rw [class_equiv (dualChain R R K) n a, class_equiv K n z]
  have ea := congrArg (fun f => f a) ((dualChain R R K).sc n).moduleCatCyclesIso_hom_i
  have ez := congrArg (fun f => f z) (K.sc n).moduleCatCyclesIso_hom_i
  change ((dualChain R R K).sc n).moduleCatLeftHomologyData.i
    (((dualChain R R K).sc n).moduleCatCyclesIso.hom a) = (dualChain R R K).iCycles n a at ea
  change (K.sc n).moduleCatLeftHomologyData.i ((K.sc n).moduleCatCyclesIso.hom z) =
    K.iCycles n z at ez
  rw [← ea, ← ez]
  rfl

def shiftX (K : ChainComplex (ModuleCat.{max u w} R) ℤ) {i j : ℤ} (h : i = j) :
    K.X i →ₗ[R] K.X j := (eqToIso (congrArg K.X h)).hom.hom

lemma eval_shift (K : ChainComplex (ModuleCat.{max u w} R) ℤ) {i j : ℤ} (h : i = j)
    (a : (dualChain R R K).cycles j) (z : K.cycles i) :
    evaluation R R K j ((dualChain R R K).homologyπ j a) (shiftH R K h (K.homologyπ i z)) =
      (show K.X j →ₗ[R] R from (dualChain R R K).iCycles j a) (shiftX R K h (K.iCycles i z)) := by
  subst j
  exact eval_rep R K i a z

lemma eval_lift (P : Pair.{w}) (n : ℕ)
    (a : (relativeCochains R R P).cycles (n : ℤ))
    (z : (ordinary R R P).cycles (n : ℤ)) (c : (ordinaryComplex R R P.space).X (n : ℤ))
    (hc : (projection (ordinaryFunctor R R) P).f (n : ℤ) c = (ordinary R R P).iCycles _ z) :
    evaluation R R (ordinary R R P) (n : ℤ) ((relativeCochains R R P).homologyπ _ a)
      ((ordinary R R P).homologyπ _ z) =
    relativeCocycleValue R P n a ((ordinaryNonnegativeIso R R P.space n).hom c) := by
  refine (eval_rep R (ordinary R R P) _ a z).trans ?_
  rw [← hc]
  change _ = (show (ordinaryComplex R R P.space).X (n : ℤ) →ₗ[R] R from
    (relativeToAbsolute R R P).f _ ((relativeCochains R R P).iCycles _ a))
    ((ordinaryNonnegativeIso R R P.space n).inv ((ordinaryNonnegativeIso R R P.space n).hom c))
  rw [Iso.hom_inv_id_apply]
  rfl

lemma shift_map {K L : ChainComplex (ModuleCat.{max u w} R) ℤ} (g : K ⟶ L)
    {i j : ℤ} (h : i = j) (x : K.X i) :
    shiftX R L h (g.f i x) = g.f j (shiftX R K h x) := by subst j; rfl

lemma shifted_cap (X : TopCat.{w}) (p k : ℕ) (a : Cochain R X p)
    (c : (ordinaryComplex R R X).X ((p+k : ℕ) : ℤ)) :
    shiftX R (ordinaryComplex R R X) (by omega : ((p+k : ℕ) : ℤ)-p=(k : ℤ))
      (cap R X p ((p+k : ℕ) : ℤ) a c) =
    (ordinaryNonnegativeIso R R X k).inv
      (capAt R X p (p+k) k rfl a ((ordinaryNonnegativeIso R R X (p+k)).hom c)) :=
  P202.CapProducts.cap_nonnegative R X p (p+k) k rfl a c

lemma forget_rep (P : Pair.{w}) (n : ℕ) (a : (relativeCochains R R P).cycles (n : ℤ)) :
    forget R P n ((relativeCochains R R P).homologyπ _ a) =
    (ordinaryCochains R R P.space).homologyπ _ (cyclesMap (relativeToAbsolute R R P) _ a) :=
  push (relativeToAbsolute R R P) _ a

lemma forget_value (P : Pair.{w}) (n : ℕ) (a : (relativeCochains R R P).cycles (n : ℤ)) :
    cocycleValue R P.space n (cyclesMap (relativeToAbsolute R R P) _ a) =
    relativeCocycleValue R P n a := by
  unfold cocycleValue relativeCocycleValue
  rw [push_i]

lemma adjunction (m : Mixed.{u,w} R) (d : PairProducts.{u,w} R) :
    Adjunction R m d := by
  intro P p k z
  let n : ℤ := ((p+k : ℕ) : ℤ)
  have h : n-p = (k : ℤ) := by unfold n; omega
  obtain ⟨z,rfl⟩ := lift_class (ordinary R R P) n z
  obtain ⟨c,hc⟩ := P202.CapProducts.projection_surjective R P n ((ordinary R R P).iCycles n z)
  let E := DCupSpec.empty P.space
  constructor
  · intro a b
    obtain ⟨a,rfl⟩ := lift_class (relativeCochains R R P) (p : ℤ) a
    obtain ⟨b,rfl⟩ := lift_class (relativeCochains R R E) (k : ℤ) b
    obtain ⟨u,hu,eu⟩ := m.leftRep P p k a b
    obtain ⟨v,hv,ev⟩ := d.relative_represents P p n a z c hc
    rw [eu, eval_lift R P (p+k) u z c hc, hu, ev, forget_rep R E]
    refine (eval_shift R (ordinaryComplex R R P.space) h
      (cyclesMap (relativeToAbsolute R R E) _ b) v).trans ?_
    rw [hv, shifted_cap]
    change cocycleValue R E.space k (cyclesMap (relativeToAbsolute R R E) _ b)
      (capAt R P.space p (p+k) k rfl (relativeCocycleValue R P p a)
        ((ordinaryNonnegativeIso R R P.space (p+k)).hom c)) = _
    rw [forget_value]
    exact P202.CapProducts.pairing R P.space p (p+k) k rfl _ _ _
  · intro a b
    obtain ⟨a,rfl⟩ := lift_class (relativeCochains R R E) (p : ℤ) a
    obtain ⟨b,rfl⟩ := lift_class (relativeCochains R R P) (k : ℤ) b
    obtain ⟨u,hu,eu⟩ := m.rightRep P p k a b
    obtain ⟨v,hv,ev⟩ := d.absolute_represents P p n
      (cyclesMap (relativeToAbsolute R R E) _ a) z c hc
    rw [eu, eval_lift R P (p+k) u z c hc, hu, forget_rep R E, ev]
    refine (eval_shift R (ordinary R R P) h b v).trans ?_
    rw [hv, shift_map]
    erw [shifted_cap R P.space p k, forget_value R E p a]
    change relativeCocycleValue R P k b
      (capAt R P.space p (p+k) k rfl (relativeCocycleValue R E p a)
        ((ordinaryNonnegativeIso R R P.space (p+k)).hom c)) = _
    exact P202.CapProducts.pairing R P.space p (p+k) k rfl _ _ _

theorem products : products_type.{u,w} := by
  refine ⟨P202.CupProduct.cochainLaws, P202.CupProduct.cohomologyRing,
    P202.RelativeCupProduct.comparison, P202.CapProducts.pairing,
    P202.CapProducts.ordinaryNaturality, ?_⟩
  intro R _
  obtain ⟨t⟩ := P202.RelativeCupProduct.product.{u,w} R
  obtain ⟨d⟩ := P202.CapProducts.pairProducts.{u,w} R
  exact ⟨mixed R, t, d, compatible R t, natural R d, adjunction R _ _⟩


/-- With empty support the quotient map also identifies ordinary homology. -/
theorem emptyProjection (X : TopCat.{w}) (q : ℤ) :
    IsIso (homologyMap (projection (ordinaryFunctor R R) (DCupSpec.empty X)) q) := by
  have : IsIso (projection (ordinaryFunctor R R) (DCupSpec.empty X)) :=
    cokernel.π_of_zero (P202.GoodPairQuotient.empty_inclusion_eq_zero R X)
  infer_instance

/-- The two cap conventions agree after projection and forgetting support. -/
theorem project_cap (d : PairProducts.{u,w} R) (P : Pair.{w}) (p : ℕ) (q : ℤ)
    (a : HR R P p) (z : relativeHomology R R P q) :
    homologyMap (projection (ordinaryFunctor R R) P) (q-p) (d.relative P p q (a ⊗ₜ[R] z)) =
      d.absolute P p q (forget R P p a ⊗ₜ[R] z) := by
  obtain ⟨a,rfl⟩ := lift_class (relativeCochains R R P) (p : ℤ) a
  obtain ⟨z,rfl⟩ := lift_class (ordinary R R P) q z
  obtain ⟨c,hc⟩ := P202.CapProducts.projection_surjective R P q ((ordinary R R P).iCycles q z)
  obtain ⟨v,hv,ev⟩ := d.relative_represents P p q a z c hc
  obtain ⟨w,hw,ew⟩ := d.absolute_represents P p q
    (cyclesMap (relativeToAbsolute R R P) _ a) z c hc
  rw [ev, forget_rep, ew]
  let g := projection (ordinaryFunctor R R) P
  refine (push g _ v).trans (congrArg _ (P202.CapProducts.cycles_injective _ _ ?_))
  refine (push_i g _ v).trans ?_
  erw [hv, hw, forget_value]
  rfl

/-- Ordinary evaluation. The class a ranges over all ordinary classes via
the bijective forgetful map of the empty pair. -/
theorem ordinary_pairing (d : PairProducts.{u,w} R) (X : TopCat.{w})
    (A : CohomologyRing R X) (p k : ℕ) (a : HR R (DCupSpec.empty X) p) (b : H R X k)
    (z : P202Specs.SingularChains.homology R R X ((p+k : ℕ) : ℤ)) :
    let E := DCupSpec.empty X
    let n : ℤ := ((p+k : ℕ) : ℤ)
    evaluation R R (ordinaryComplex R R X) (k : ℤ) b
      (shiftH R _ (by unfold n; omega : n-p=(k : ℤ))
        (d.relative E p n (a ⊗ₜ[R] homologyMap (projection (ordinaryFunctor R R) E) n z))) =
    evaluation R R (ordinaryComplex R R X) n (A.product p k (forget R E p a) b) z := by
  intro E n
  obtain ⟨a,rfl⟩ := lift_class (relativeCochains R R E) (p : ℤ) a
  obtain ⟨b,rfl⟩ := lift_class (ordinaryCochains R R X) (k : ℤ) b
  obtain ⟨z,rfl⟩ := lift_class (ordinaryComplex R R X) n z
  let g := projection (ordinaryFunctor R R) E
  let c := (ordinaryComplex R R X).iCycles n z
  obtain ⟨v,hv,ev⟩ := d.relative_represents E p n a (cyclesMap g n z) c (push_i g n z).symm
  obtain ⟨u,hu,eu⟩ := A.represents p k (cyclesMap (relativeToAbsolute R R E) _ a) b
  rw [forget_rep R E, eu]
  erw [push g n z, ev]
  refine (eval_shift R (ordinaryComplex R R X) (by unfold n; omega : n-p=(k : ℤ)) b v).trans ?_
  refine Eq.trans ?_ (eval_rep R (ordinaryComplex R R X) n u z).symm
  erw [hv, shifted_cap]
  have hval : cocycleValue R X (p+k) u ((ordinaryNonnegativeIso R R X (p+k)).hom c) =
      (show (ordinaryComplex R R X).X n →ₗ[R] R from (ordinaryCochains R R X).iCycles n u) c := by
    unfold cocycleValue
    change (show (ordinaryComplex R R X).X n →ₗ[R] R from (ordinaryCochains R R X).iCycles n u) ((ordinaryNonnegativeIso R R X (p+k)).inv
      ((ordinaryNonnegativeIso R R X (p+k)).hom c)) = _
    rw [Iso.hom_inv_id_apply]
  refine Eq.trans ?_ hval
  rw [hu]
  erw [forget_value R E p a]
  exact P202.CapProducts.pairing R X p (p+k) k rfl (relativeCocycleValue R E p a)
    (cocycleValue R X k b) ((ordinaryNonnegativeIso R R X (p+k)).hom c)

end JointTopology.DCup
