import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.ThomLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.TubularLocalGeometry
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DThomCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCup
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

set_option backward.defeqAttrib.useBackward true
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.AlexanderWhitney P202Specs.EilenbergZilber
open P202Specs.RelativeCupProduct P202Specs.CapProducts
open P202Specs.UniversalCoefficientsCohomology (evaluation dualChain)
namespace JointTopology.ThomCap
universe u
variable (R : Type u) [CommRing R]
open P202Specs.CupProduct P202.RelativeCupProduct
open JointTopology.DCup
open P202.CupProduct (tensorPairing_tmul cup_single)

lemma natural_eval {C D : ChainComplex (ModuleCat.{u} R) ℤ} (f : C ⟶ D) (n : ℤ)
    (a : (dualChain R R D).homology n) (z : C.homology n) :
    evaluation R R C n (homologyMap ((DCup.dual R).map f.op) n a) z =
    evaluation R R D n a (homologyMap f n z) := by
  obtain ⟨a,rfl⟩ := lift_class _ _ a
  obtain ⟨z,rfl⟩ := lift_class _ _ z
  rw [push,push,eval_rep,eval_rep,push_i,push_i]
  rfl

lemma eval_pull {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℕ) (a : HR R Q k) (z : Hrel R P k) :
    ev R P k (relativePullback R f k a) z =
    ev R Q k a ((relativeHomologyFunctor R R (k : ℤ)).map f z) :=
  natural_eval R (relativeMap (ordinaryFunctor R R) f) _ a z

lemma pull_comp {P Q T : Pair.{0}} (f : P ⟶ Q) (g : Q ⟶ T) (k : ℕ) (a : HR R T k) :
    relativePullback R f k (relativePullback R g k a) =
    relativePullback R (f ≫ g) k a := by
  unfold relativePullback
  rw [op_comp,Functor.map_comp]
  rfl

variable {r k : ℕ} {P Q : Pair.{0}}

lemma tensor_pull {X Y X' Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (a : Cochain R X' r) (b : Cochain R Y' k) (z : Summand R X Y r k) :
    tensorPairing R a b (TensorProduct.map ((chainMap R R f).f r).hom
      ((chainMap R R g).f k).hom z) =
    tensorPairing R (pullback R f r a) (pullback R g k b) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

lemma sides_zero (a : Cochain R P.space r) (b : Cochain R Q.space k)
    (ha : a ∈ vanishingCochains R R P r) (hb : b ∈ vanishingCochains R R Q k)
    (e : Total R P.space Q.space (r+k))
    (he : e ∈ tensorPair R P.space Q.space P.subspace Q.subspace (r+k)) :
    tensorPairing R a b (e ⟨(r,k),rfl⟩) = 0 := by
  change pullback R P.inclusion r a = 0 at ha
  change pullback R Q.inclusion k b = 0 at hb
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp he
  let i : Diagonal (r+k) := ⟨(r,k),rfl⟩
  rw [Pi.add_apply,map_add]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : R))
  · refine (tensor_pull R P.inclusion (𝟙 Q.space) a b (x i)).trans ?_
    rw [ha]
    generalize x i = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp
    | add _ _ h h' => rw [map_add,h,h',add_zero]
  · refine (tensor_pull R (𝟙 P.space) Q.inclusion a b (y i)).trans ?_
    rw [hb]
    generalize y i = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp
    | add _ _ h h' => rw [map_add,h,h',add_zero]

lemma bd_zero {X Y : TopCat.{0}} (a : Cochain R X r) (b : Cochain R Y k)
    (ha : delta R X r a = 0) (hb : delta R Y k b = 0)
    (d : Total R X Y (r+k+1)) :
    tensorPairing R a b (totalBoundary R X Y (r+k) d ⟨(r,k),rfl⟩) = 0 := by
  have hl (z : Summand R X Y (r+1) k) :
      tensorPairing R a b (leftBoundary R X Y r k z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul c e =>
      have h : a (chainBoundary R X r c) = 0 := LinearMap.congr_fun ha c
      change a (chainBoundary R X r c) * b e = 0
      rw [h,zero_mul]
    | add _ _ h h' => rw [map_add,map_add,h,h',add_zero]
  have hr (z : Summand R X Y r (k+1)) :
      tensorPairing R a b (rightBoundary R X Y r k z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul c e =>
      have h : b (chainBoundary R Y k e) = 0 := LinearMap.congr_fun hb e
      change a c * b (chainBoundary R Y k e) = 0
      rw [h,mul_zero]
    | add _ _ h h' => rw [map_add,map_add,h,h',add_zero]
  change tensorPairing R a b
    (leftBoundary R X Y r k (d ⟨(r+1,k),by omega⟩) +
      (-1 : ℤ)^r • rightBoundary R X Y r k (d ⟨(r,k+1),by omega⟩)) = 0
  rw [map_add,map_zsmul,hl,hr,smul_zero,add_zero]

lemma cup_aw (X Y : TopCat.{0}) (a : Cochain R X r) (b : Cochain R Y k)
    (c : Chains R (productSpace X Y) (r+k)) :
    cup R _ r k (pullback R (firstProjection X Y) r a)
      (pullback R (secondProjection X Y) k b) c =
    tensorPairing R a b (aw R X Y (r+k) c ⟨(r,k),rfl⟩) := by
  let pr : Total R X Y (r+k) →ₗ[R] Summand R X Y r k :=
    LinearMap.proj (⟨(r,k),rfl⟩ : Diagonal (r+k))
  suffices h : cup R _ r k (pullback R (firstProjection X Y) r a)
      (pullback R (secondProjection X Y) k b) =
      (tensorPairing R a b).comp (pr.comp (aw R X Y (r+k))) from LinearMap.congr_fun h c
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (productSpace X Y) (r+k))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne,LinearMap.comp_apply,cup_single,one_mul]
  change a ((chainMap R R (firstProjection X Y)).f r _) *
    b ((chainMap R R (secondProjection X Y)).f k _) =
    tensorPairing R a b (aw R X Y (r+k) (Finsupp.single s 1) ⟨(r,k),rfl⟩)
  rw [P202.SingularChains.chainMap_single,P202.SingularChains.chainMap_single,
    P202.AlexanderWhitney.formula,one_smul]
  rfl

lemma rep_eval (a : (relativeCochains R R P).cycles (r : ℤ))
    {x : Hrel R P r} {c : Chains R P.space r} (h : Rep R P r c x) :
    ev R P r (relativeClassMap R P r a) x = relativeCocycleValue R P r a c := by
  obtain ⟨z,hz,rfl⟩ := h
  have e := eval_lift R P r a z ((ordinaryNonnegativeIso R R P.space r).inv c) hz.symm
  rw [Iso.inv_hom_id_apply] at e
  exact e

lemma sum_eval (T : TwoSubspaces.{0}) (n : ℕ)
    (a : (sumCochains R T).cycles (n : ℤ))
    (z : (sumQuotient R T).cycles (n : ℤ)) (c : Chains R T.space n)
    (hz : (sumQuotient R T).iCycles _ z = (sumProjection R T).f _
      ((ordinaryNonnegativeIso R R T.space n).inv c)) :
    evaluation R R (sumQuotient R T) (n : ℤ) ((sumCochains R T).homologyπ _ a)
      ((sumQuotient R T).homologyπ _ z) = sumCocycleValue R T n a c := by
  rw [eval_rep,hz]
  rfl

lemma ordered_eval (t : NaturalRelativeCupProduct.{u,0} R)
    (h : (box P Q).IsOpen) {x : Hrel R P r} {y : Hrel R Q k}
    {w : Hrel R (box P Q).unionPair (r+k)} (hw : Ordered R P Q r k x y w)
    (a : HR R P r) (b : HR R Q k) :
    ev R (box P Q).unionPair (r+k)
      (t.product (box P Q) h r k (relativePullback R (fst P Q) r a ⊗ₜ[R]
        relativePullback R (snd P Q) k b)) w = ev R P r a x * ev R Q k b y := by
  obtain ⟨a,rfl⟩ := relativeClassMap_surjective R P r a
  obtain ⟨b,rfl⟩ := relativeClassMap_surjective R Q k b
  obtain ⟨l,m,c,z,hl,hm,hz,rfl,d,e,he,haw⟩ := hw
  rw [rep_eval R a hl,rep_eval R b hm,relativePullback_class,relativePullback_class]
  obtain ⟨v,hv,hπ⟩ := t.represents (box P Q) h r k
    (cyclesMap ((relativeCochainFunctor R R).map (fst P Q).op) _ a)
    (cyclesMap ((relativeCochainFunctor R R).map (snd P Q).op) _ b)
  rw [relativeCocycleValue_pullback,relativeCocycleValue_pullback] at hv
  unfold ev relativeClassMap
  rw [← natural_eval R (sumToUnion R (box P Q))]
  change evaluation R R _ _ (homologyMap (unionComparison R (box P Q)) _ _) _ = _
  rw [hπ,sum_eval R _ _ v z c hz,hv]
  refine (cup_aw R P.space Q.space _ _ c).trans ?_
  rw [haw,Pi.add_apply,Pi.add_apply,Pi.single_eq_same,map_add,map_add,
    sides_zero R (P := P) (Q := Q) (relativeCocycleValue R P r a) (relativeCocycleValue R Q k b)
      (relativeValue_vanishes R P r ((relativeCochains R R P).iCycles _ a))
      (relativeValue_vanishes R Q k ((relativeCochains R R Q).iCycles _ b)) e he,
    bd_zero R _ _ (relativeCocycleValue_delta R P r a) (relativeCocycleValue_delta R Q k b),
    add_zero,add_zero]
  rfl

lemma contract_base (q : Q.space)
    (hq : ContinuousMap.Homotopic (ContinuousMap.id Q.space) (ContinuousMap.const _ q))
    {T : Pair.{0}} (j : (box P Q).leftPair ⟶ T) (u : HR R T r) :
    relativePullback R j r u =
      relativePullback R (fst P Q) r (relativePullback R (slice P Q q ≫ j) r u) := by
  obtain ⟨H⟩ := hq
  have h : P202Specs.PrismHomotopy.PairHomotopy j (fst P Q ≫ slice P Q q ≫ j) :=
    { homotopy := {
        toFun := fun z => j.map (z.2.1,H (z.1,z.2.2))
        continuous_toFun := j.map.hom.continuous.comp
          (continuous_snd.fst.prodMk (H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))
        map_zero_left := fun z => congrArg (fun y : Q.space => j.map (z.1,y)) (H.map_zero_left z.2)
        map_one_left := fun z => congrArg (fun y : Q.space => j.map (z.1,y)) (H.map_one_left z.2) }
      preserves := fun t z => j.mapsTo (show (z.val.1,H (t,z.val.2)) ∈
        (box P Q).leftPair.subspace from z.property) }
  rw [pull_comp]
  exact congrArg (fun f => f u) ((P202.CohomologyPairs.homotopy_invariant R R).2 h r)

variable {S : Type} [TopologicalSpace S] {V : TopCat.{0}}

lemma local_product (A : Set V) (π : V ⟶ TopCat.of S) (s : S)
    (o : LocalChoice R k S) (u : HR R ⟨V,Aᶜ⟩ r) (μ : Hrel R ⟨V,Aᶜ⟩ (r+k))
    (hn : NormalFirst R A π r k o u μ) (t : NaturalRelativeCupProduct.{u,0} R)
    (h : (supports A π s).IsOpen) (b : HR R (localPair S s) k) :
    let T := supports A π s
    ev R T.leftPair (r+k)
      (relativePullback R (DCupSpec.weaken V (Set.subset_union_left (s := T.left) (t := T.right)))
        (r+k) (t.product T h r k (u ⊗ₜ[R] relativePullback R (base A π s) k b))) μ =
    ev R (localPair S s) k b (o s) := by
  obtain ⟨P,Q,j,g,q,x,y,w,ho,hq,hj,hx,hy,hw,hμ⟩ := hn s
  dsimp only
  rw [eval_pull,← hμ,← eval_pull,t.naturality _ _ ho h,contract_base R q hq,
    pull_comp R j.rightMap,hj,← pull_comp R (snd P Q),ordered_eval R t ho hw,hx,
    one_mul,eval_pull,hy]

lemma forget_eval {B : Pair.{0}} (f : DCupSpec.empty V ⟶ B)
    (b : HR R B k) (z : homology R R V (k : ℤ)) :
    evaluation R R (ordinaryComplex R R V) (k : ℤ)
      (forget R (DCupSpec.empty V) k (relativePullback R f k b)) z =
    ev R B k b (homologyMap (projection (ordinaryFunctor R R) B) (k : ℤ)
      ((homologyFunctor R R (k : ℤ)).map f.map z)) := by
  refine (natural_eval R (projection (ordinaryFunctor R R) (DCupSpec.empty V)) _
    (relativePullback R f k b) z).trans ?_
  refine (eval_pull R f k b (homologyMap (projection (ordinaryFunctor R R) (DCupSpec.empty V)) _ z)).trans ?_
  change ev R B k b (homologyMap (relativeMap (ordinaryFunctor R R) f) _
      (homologyMap (projection (ordinaryFunctor R R) (DCupSpec.empty V)) _ z)) =
    ev R B k b (homologyMap (projection (ordinaryFunctor R R) B) _
      (homologyMap ((ordinaryFunctor R R).map f.map) _ z))
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    ← homologyMap_comp,← homologyMap_comp,projection_map]

lemma point_value (s : S) (z : homology R R (TopCat.of S) (k : ℤ)) :
    restrictPoint R (Set.mem_univ s) k (absoluteToSupported R S k z) =
    homologyMap (projection (ordinaryFunctor R R) (localPair S s)) (k : ℤ) z := by
  let f := pointMap (Set.mem_univ s)
  change homologyMap (relativeMap (ordinaryFunctor R R) f) (k : ℤ)
    (homologyMap (projection (ordinaryFunctor R R) (supportedPair S Set.univ)) (k : ℤ) z) = _
  have hf : (ordinaryFunctor R R).map f.map ≫ projection (ordinaryFunctor R R) (localPair S s) =
      projection (ordinaryFunctor R R) (localPair S s) := by
    change (ordinaryFunctor R R).map (𝟙 (TopCat.of S)) ≫ _ = _
    rw [CategoryTheory.Functor.map_id,Category.id_comp]
  rw [← ConcreteCategory.comp_apply,← homologyMap_comp,projection_map,hf]
  rfl

lemma cap_test [T1Space S] (A : Set V) (hA : IsClosed A)
    (π : V ⟶ TopCat.of S) (s : S) (o : LocalChoice R k S)
    (u : HR R ⟨V,Aᶜ⟩ r) (μ : Hrel R ⟨V,Aᶜ⟩ (r+k))
    (hn : NormalFirst R A π r k o u μ) (d : PairProducts.{u,0} R)
    (b : HR R (localPair S s) k) :
    ev R (localPair S s) k b
      (restrictPoint R (Set.mem_univ s) k (absoluteToSupported R S k
        ((homologyFunctor R R (k : ℤ)).map π
          (DCupSpec.shiftH R _ (by omega : ((r+k : ℕ) : ℤ)-r=(k : ℤ))
            (d.relative ⟨V,Aᶜ⟩ r ((r+k : ℕ) : ℤ) (u ⊗ₜ[R] μ)))))) =
    ev R (localPair S s) k b (o s) := by
  obtain ⟨t⟩ := P202.RelativeCupProduct.product.{u,0} R
  let T := supports A π s
  have h : T.IsOpen := ⟨hA.isOpen_compl,
    isClosed_singleton.isOpen_compl.preimage π.hom.continuous⟩
  have e := local_product R A π s o u μ hn t h b
  dsimp only at e
  rw [(compatible R t T h r k u (relativePullback R (base A π s) k b)).1] at e
  refine Eq.trans ?_ e
  rw [point_value]
  let f := DCupSpec.weaken V (Set.empty_subset T.right)
  rw [← (adjunction R (mixed R) d T.leftPair r k μ).1 u
    (relativePullback R f k (relativePullback R (base A π s) k b)),
    pull_comp,forget_eval]
  rfl

theorem projection : projectionType.{u} := by
  intro R _ _ _ r k S _ _ M o F hF V A hA π u μ hn d
  let _ := M.hausdorff
  apply (JointTopology.Orientation.ordinary R k S M o isCompact_univ).1.1
  apply JointTopology.Orientation.detection R k S M Set.univ isCompact_univ
  funext s
  let z := DCupSpec.shiftH R _ (by omega : ((r+k : ℕ) : ℤ)-r=(k : ℤ))
    (d.relative ⟨V,Aᶜ⟩ r ((r+k : ℕ) : ℤ) (u ⊗ₜ[R] μ))
  let v := restrictPoint R (Set.mem_univ s.val) k (absoluteToSupported R S k
    ((homologyFunctor R R (k : ℤ)).map π z))
  refine Eq.trans (show v = o.val s.val from ?_) (hF s.val s.property).symm
  obtain ⟨l,hl⟩ := (FiniteSupport.generator_dual R _ (o.property.1 s.val)).2 1
  obtain ⟨b,hb⟩ := (FiniteSupport.eval_bijective R k M {s.val} (Set.finite_singleton _)).2 l
  have h : l v = l (o.val s.val) := by
    rw [← hb]
    exact cap_test R A hA π s.val o.val u μ hn d b
  obtain ⟨a,ha⟩ := (o.property.1 s.val).2 v
  change a • o.val s.val = v at ha
  change l (o.val s.val) = 1 at hl
  rw [← ha,map_smul,hl,smul_eq_mul,mul_one] at h
  rw [← ha,h,one_smul]


section Shuffle
open DiskProduct P202Specs.ShuffleModel P202.ShuffleBoundary
open private act act_id supported cycle_bd RelCycle abs_boundary absChain
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

private abbrev sidesTensor (P Q : Pair.{0}) :=
  tensorPair R P.space Q.space P.subspace Q.subspace

private lemma left_mem {n : ℕ} (h : r+k=n) (a : Chains R P.space r)
    (b : Chains R Q.space k) (ha : supported R P a) :
    Pi.single (⟨(r,k),h⟩ : Diagonal n) (a ⊗ₜ[R] b) ∈ sidesTensor R P Q n := by
  obtain ⟨a,rfl⟩ := ha
  apply Submodule.mem_sup_left
  refine ⟨Pi.single ⟨(r,k),h⟩ (a ⊗ₜ[R] b),?_⟩
  rw [P202.EZTensorHomotopy.totalMap_single,TensorProduct.map_tmul]
  change (show Total R P.space Q.space n from Pi.single (⟨(r,k),h⟩ : Diagonal n)
    (act R P.inclusion r a ⊗ₜ[R] act R (𝟙 Q.space) k b)) = _
  rw [act_id]

private lemma right_mem {n : ℕ} (h : r+k=n) (a : Chains R P.space r)
    (b : Chains R Q.space k) (hb : supported R Q b) :
    Pi.single (⟨(r,k),h⟩ : Diagonal n) (a ⊗ₜ[R] b) ∈ sidesTensor R P Q n := by
  obtain ⟨b,rfl⟩ := hb
  apply Submodule.mem_sup_right
  refine ⟨Pi.single ⟨(r,k),h⟩ (a ⊗ₜ[R] b),?_⟩
  rw [P202.EZTensorHomotopy.totalMap_single,TensorProduct.map_tmul]
  change (show Total R P.space Q.space n from Pi.single (⟨(r,k),h⟩ : Diagonal n)
    (act R (𝟙 P.space) r a ⊗ₜ[R] act R Q.inclusion k b)) = _
  rw [act_id]

private lemma tensor_cycle {n : ℕ} (h : r+k=n+1) (a : Chains R P.space r)
    (b : Chains R Q.space k) (ha : RelCycle R P a) (hb : RelCycle R Q b) :
    totalBoundary R P.space Q.space n
      (Pi.single ⟨(r,k),h⟩ (a ⊗ₜ[R] b)) ∈ sidesTensor R P Q n := by
  cases r <;> cases k
  · omega
  · rename_i k
    obtain rfl : k = n := by omega
    rw [totalBoundary_single_zero_left]
    exact right_mem R (P := P) (Q := Q) (by omega : 0+k=k) a _ (cycle_bd R hb)
  · rename_i r
    obtain rfl : r = n := by omega
    rw [totalBoundary_single_zero_right]
    exact left_mem R (P := P) (Q := Q) (by omega : r+0=r) _ b (cycle_bd R ha)
  · rename_i r k
    obtain rfl : r+k+1 = n := by omega
    rw [totalBoundary_single_positive]
    exact Submodule.add_mem _ (left_mem R (P := P) (Q := Q) (by omega : r+(k+1)=r+k+1)
      _ b (cycle_bd R ha)) (Submodule.smul_of_tower_mem _ _ (right_mem R (P := P) (Q := Q)
      (by omega : r+1+k=r+k+1) a _ (cycle_bd R hb)))

private def sumChain (P Q : Pair.{0}) {n : ℕ} (c : Chains R (box P Q).space n) :=
  (sumProjection R (box P Q)).f _ ((ordinaryNonnegativeIso R R (box P Q).space n).inv c)

private lemma shuffle_data (P Q : Pair.{0}) (n : ℕ) (v : Total R P.space Q.space n)
    (hv : ∀ m (h : n=m+1), totalBoundary R P.space Q.space m (h ▸ v) ∈ sidesTensor R P Q m) :
    let c := shuffle R P.space Q.space n v
    (sumQuotient R (box P Q)).d n ((n : ℤ)-1) (sumChain R P Q c) = 0 ∧
    ∃ d e, e ∈ sidesTensor R P Q n ∧
      aw R P.space Q.space n c = v + totalBoundary R P.space Q.space n d + e := by
  obtain ⟨l,H,_⟩ := EZ.naturalHomotopies.{u,0} R
  cases n with
  | zero =>
    refine ⟨?_,H.hom _ _ 0 v,0,Submodule.zero_mem _,?_⟩
    · exact (ModuleCat.subsingleton_of_isZero (sumQuotient_negative R (box P Q)
        ((0 : ℕ) - 1 : ℤ) (by norm_num))).elim _ _
    · rw [add_zero,add_comm,← sub_eq_iff_eq_add]
      exact LinearMap.congr_fun (H.zero _ _) v
  | succ n =>
    have hm := hv n rfl
    have ht := EZ.relativeCompatibility R l H P.space Q.space P.subspace Q.subspace n
    refine ⟨?_,H.hom _ _ _ v,H.hom _ _ n (totalBoundary R _ _ n v),
      ht.2.2.2 ⟨_,hm,rfl⟩,?_⟩
    · let T := box P Q
      let c := shuffle R P.space Q.space (n+1) v
      have hb : P202Specs.SingularChains.boundary R R T.space n c ∈
          productPair R P.space Q.space P.subspace Q.subspace n :=
        ht.2.1 ⟨_,hm,(LinearMap.congr_fun
          (P202.ShuffleChains.chain_identity R P.space Q.space n) v).symm⟩
      rw [← EZ.productRange] at hb
      obtain ⟨b,hb⟩ := hb
      have he : absChain R (X := T.space) (P202Specs.SingularChains.boundary R R T.space n c) =
          (sumInclusion R T).f (n : ℤ) b := by
        rw [← hb]
        exact (ordinaryNonnegativeIso R R T.space n).hom_inv_id_apply _
      have hz : (sumInclusion R T).f (n : ℤ) ≫ (sumProjection R T).f (n : ℤ) = 0 :=
        congrArg (fun f => f.f (n : ℤ)) (Limits.cokernel.condition (sumInclusion R T))
      change (sumQuotient R T).d _ _
        ((sumProjection R T).f _ (absChain R c)) = 0
      rw [show ((n+1 : ℕ) : ℤ)-1 = n by omega,← ModuleCat.comp_apply,
        (sumProjection R T).comm,ModuleCat.comp_apply]
      change (sumProjection R T).f _ ((ordinaryComplex R R T.space).d ((n+1 : ℕ) : ℤ) n (absChain R (X := T.space) c)) = 0
      rw [abs_boundary R (X := T.space) n c,he,← ModuleCat.comp_apply,hz]
      rfl
    · rw [add_assoc,add_comm v,← sub_eq_iff_eq_add]
      exact LinearMap.congr_fun (H.succ _ _ n) v

private lemma rep_of_disk {a : Chains R P.space r} {x : Hrel R P r}
    (h : DiskSpec.Represents R P a x) : Rep R P r a x := by
  obtain ⟨ha,rfl⟩ := h
  let K := ordinary R R P
  exact ⟨K.cyclesMk (DiskSpec.rel R P a) ((r : ℤ)-1)
    ((ComplexShape.down ℤ).next_eq' (by simp)) ha,K.i_cyclesMk _ _ _ _,rfl⟩

/-- The shuffle convention of DiskProduct gives precisely the ordered
coordinates used here, also when one or both dimensions are zero. -/
theorem ordered_of_shuffle {a : Chains R P.space r} {b : Chains R Q.space k}
    {x : Hrel R P r} {y : Hrel R Q k} {w : Hrel R (box P Q).unionPair (r+k)}
    (ha : DiskSpec.Represents R P a x) (hb : DiskSpec.Represents R Q b y)
    (hw : DiskSpec.Represents R (box P Q).unionPair (DiskSpec.cross R a b) w) :
    Ordered R P Q r k x y w := by
  let v : Total R P.space Q.space (r+k) := Pi.single ⟨(r,k),rfl⟩ (a ⊗ₜ[R] b)
  have hv (m : ℕ) (h : r+k=m+1) :
      totalBoundary R P.space Q.space m (h ▸ v) ∈ sidesTensor R P Q m := by
    have e (n : ℕ) (h : r+k=n) :
        (h ▸ v : Total R P.space Q.space n) = (show Total R P.space Q.space n from Pi.single ⟨(r,k),h⟩ (a ⊗ₜ[R] b)) := by
      subst n
      rfl
    rw [e _ h]
    exact tensor_cycle R h a b ha.choose hb.choose
  have h := shuffle_data R P Q (r+k) v hv
  have es : shuffle R P.space Q.space (r+k) v = DiskSpec.cross R a b := by
    unfold v
    rw [shuffle_single]
    rfl
  dsimp only at h
  rw [es] at h
  let T := box P Q
  let K := sumQuotient R T
  let c := DiskSpec.cross R a b
  let n : ℤ := ((r+k : ℕ) : ℤ)
  let z := K.cyclesMk (sumChain R P Q c) (n-1)
    ((ComplexShape.down ℤ).next_eq' (by simp [n])) h.1
  refine ⟨a,b,c,z,rep_of_disk R ha,rep_of_disk R hb,K.i_cyclesMk _ _ _ _,?_,h.2⟩
  obtain ⟨t,ht,rfl⟩ := rep_of_disk R hw
  rw [push]
  apply congrArg (fun t => (ordinary R R T.unionPair).homologyπ n t)
  apply (ModuleCat.mono_iff_injective ((ordinary R R T.unionPair).iCycles n)).mp inferInstance
  rw [push_i,ht,show K.iCycles n z = sumChain R P Q c from K.i_cyclesMk _ _ _ _]
  unfold sumChain DiskSpec.rel
  rw [← ModuleCat.comp_apply,← comp_f]
  simp only [sumToUnion,sumProjection,Limits.cokernel.π_desc]
  rfl

end Shuffle
end JointTopology.ThomCap

namespace JointTopology.ThomCap
open Filter Topology DiskSpec DiskProduct LinearSignSpec DLinearSign OrientationSpec
open SmoothManifolds.ModelData
open private represents_unique rep_zsmul from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
universe u
variable (R : Type u) [CommRing R] {r k : ℕ}

/-- The signed product class is the split of the model generator, scaled by both signs. -/
lemma signed_ordered (r k : ℕ) (b s : ℤˣ) :
    Ordered R (punctured r) (punctured k) r k (b.val • model R r) (s.val • model R k)
      ((b.val * s.val) • (relativeHomologyFunctor R R ((r+k : ℕ) : ℤ)).map
        (splitLocal r k) (model R (r+k))) := by
  obtain ⟨f,hf⟩ := radial r
  obtain ⟨g,hg⟩ := radial k
  obtain ⟨h,hh⟩ := radial (r+k)
  obtain ⟨z,hz,hz'⟩ := ((ordered R r k).2.2 f g h hf hg hh).2.2
  have eq := represents_unique R hz' (modelRep R hh) rfl
  subst z
  have ht := represents_push R (splitLocal r k) hz
  rw [← push_comp,Category.assoc] at ht
  have e : joinLocal r k ≫ splitLocal r k = 𝟙 _ := by
    rw [← cancel_epi (splitLocal r k),← Category.assoc,local_split_join,Category.id_comp,
      Category.comp_id]
  rw [e,Category.comp_id,push_cross,← push_comp,← push_comp] at ht
  apply ordered_of_shuffle R (rep_zsmul R b.val (modelRep R hf))
    (rep_zsmul R s.val (modelRep R hg))
  have hz := rep_zsmul R (b.val*s.val) ht
  convert hz using 1 <;> try rfl
  unfold cross localCube
  rw [← smul_smul]
  rcases Int.units_eq_one_or b with h|h <;> rcases Int.units_eq_one_or s with l|l <;>
    simp [h,l,TensorProduct.neg_tmul,TensorProduct.tmul_neg]

lemma chart_image {n : ℕ} {X : Type} [TopologicalSpace X] {c : Chart n X}
    {p : c.source} {t : ℤˣ} {z : LocalGroup R X p.val n}
    (ht : chartValue R c p t z) (j : punctured n ⟶ chartLocalPair c p)
    (A : E n ≃L[ℝ] Euclidean n)
    (hg : ChartSignSpec.Germ (fun v : E n => (c (j.map v).val).val - (c p.val).val) A)
    (a : ℤ) (ha : a * sign (A.trans (frame n).symm) = t.val) :
    (relativeHomologyFunctor R R n).map (j ≫ chartInclusion c p) (a • model R n) = z := by
  obtain ⟨y,rfl,hy⟩ := ht
  let H := relativeHomologyFunctor R R n
  rw [Functor.map_comp,ModuleCat.comp_apply]
  apply congrArg (H.map (chartInclusion c p))
  apply (ModuleCat.mono_iff_injective (H.map (centered c p))).mp
    (by have := Orientation.centered_iso c p R; infer_instance)
  let U : ChartSignSpec.Patch (E n) := ⟨Set.univ,isOpen_univ,Set.mem_univ _⟩
  obtain ⟨hi,he⟩ := DChartSign.linearization R _ _ _ A hg U
    (U.cut.inclusion ≫ j ≫ centered c p) (fun _ => rfl) n
  have h : H.map (j ≫ centered c p) = H.map (induced A) := by
    rw [← cancel_epi (H.map U.cut.inclusion),← Functor.map_comp]
    exact he
  have e : induced A = induced (A.trans (frame n).symm) ≫ induced (frame n) := by
    apply PairMap.ext
    ext x
    exact ((frame n).apply_symm_apply (A x)).symm
  rw [← ModuleCat.comp_apply,← Functor.map_comp,h,e,Functor.map_comp,
    ModuleCat.comp_apply,map_zsmul]
  dsimp only [H]
  erw [linearAction R (A.trans (frame n).symm),smul_smul,ha,map_zsmul,
    oriented_eq R _ _ hy]
  rfl

/-- Map a Euclidean space into a prescribed neighborhood, fixing a smaller ball. -/
lemma compress (n : ℕ) {U : Set (E n)} (h : U ∈ 𝓝 0) :
    ∃ f : E n → E n, Continuous f ∧ (∀ x, f x ∈ U) ∧ (∀ x, f x = 0 → x = 0) ∧
      f =ᶠ[𝓝 0] id := by
  obtain ⟨a,ha,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have pos (x : E n) : 0 < max a ‖x‖ := lt_of_lt_of_le ha (le_max_left _ _)
  refine ⟨fun x => (a / max a ‖x‖) • x,
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun x => (pos x).ne')).smul continuous_id,fun x => hs ?_,fun x hx => ?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (div_pos ha (pos x)).le,div_mul_eq_mul_div,div_le_iff₀ (pos x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le
  · exact (smul_eq_zero.mp hx).resolve_left (div_pos ha (pos x)).ne'
  · filter_upwards [Metric.ball_mem_nhds (0 : E n) ha] with x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    simp only [max_eq_left hx.le,div_self ha.ne',one_smul,id_eq]

lemma map_germ {n : ℕ} (f : punctured n ⟶ punctured n)
    (h : ∀ᶠ v : E n in 𝓝 0, f.map v = v) :
    (relativeHomologyFunctor R R (n : ℤ)).map f = 𝟙 _ := by
  let A := ContinuousLinearEquiv.refl ℝ (E n)
  have he : (fun v : E n => (f.map v : E n)) =ᶠ[𝓝 0] A := h
  let f₀ : E n → E n := fun v => f.map v
  have hg : ChartSignSpec.Germ f₀ A :=
    ⟨h.self_of_nhds,A.contDiff.contDiffAt.congr_of_eventuallyEq he,
      A.hasFDerivAt.congr_of_eventuallyEq he⟩
  let U : ChartSignSpec.Patch (E n) := ⟨Set.univ,isOpen_univ,Set.mem_univ _⟩
  obtain ⟨hi,eq⟩ := DChartSign.linearization R _ _ _ A hg U
    (U.cut.inclusion ≫ f) (fun _ => rfl) n
  erw [Functor.map_comp,show induced A = 𝟙 _ from PairMap.ext _ _ rfl,CategoryTheory.Functor.map_id] at eq
  exact (cancel_epi ((relativeHomologyFunctor R R (n : ℤ)).map U.cut.inclusion)).mp eq
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.AbstractTubularData
  P202Specs.ThomClass
attribute [local instance] normalTopology
variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {T : SmoothManifold k .euclidean S} {U : SmoothManifold (r+k) .euclidean Y}
  {i : S → Y} (N : NormalBundle T U i) (K : TubularNeighborhood N)
  (p a : S) (ha : p ∈ (normalBundle N).baseSet a)
  (c : Chart k S) (hc : c ∈ T.smoothStructure.val) (hp : p ∈ c.source)
  (d : Chart (r+k) Y) (hd : d ∈ U.smoothStructure.val) (hi : i p ∈ d.source)

include ha hc hp hd hi in
lemma smooth_expression :
    let e := (normalBundle N).trivialization a
    ∃ F : Euclidean k × Euclidean (r+k-k) → Euclidean (r+k),
      ContDiffAt ℝ 1 F ((c p).val,0) ∧
      ∀ᶠ z : K.domain in 𝓝 ⟨normalZero N p,K.zero_mem p⟩,
        F ((c z.val.proj).val,(e z.val).2) = (d (K.homeomorph z).val).val := by
  let D := normalBundle N
  let e := D.trivialization a
  let b := bundleChart D.coordinates e c
  let z : K.domain := ⟨normalZero N p,K.zero_mem p⟩
  have he : p ∈ e.baseSet := (D.trivialization_baseSet a).symm ▸ ha
  have hz : z.val ∈ b.source := (mem_bundleChart_source _ _ _ _).mpr ⟨he,hp⟩
  have hy : (K.homeomorph z).val ∈ d.source := by
    change (K.homeomorph ⟨normalZero N p,_⟩).val ∈ d.source
    rwa [K.zero_eq]
  obtain ⟨V,hV,hb,f,hf,hg⟩ := (K.smooth z).2 _
    ⟨⟨z⟩,b,D.chart_mem a c hc,rfl⟩ _ ⟨⟨K.homeomorph z⟩,d,hd,rfl⟩ (by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hz)
    (by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hy)
  let C := D.coordinates.linearEquiv
  change (b z.val).val ∈ V at hb
  have h0 : (b z.val).val = C ((c p).val,0) := by
    rw [bundleChart_val _ _ _ _ he]
    change C ((c p).val,D.fiberCoordinates a p ha 0) = _
    rw [map_zero]
  rw [h0] at hb
  refine ⟨fun x => f (C x), ((hf.contDiffAt (hV.mem_nhds hb)).of_le (by simp :
    (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).comp _ C.contDiff.contDiffAt,?_⟩
  have hz' : ∀ᶠ w : K.domain in 𝓝 z, w.val ∈ b.source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (b.open_source.mem_nhds hz)
  filter_upwards [hg,hz'] with w hw hw'
  change f (b w.val).val = (d (K.homeomorph w).val).val at hw
  rw [bundleChart_val _ _ _ _ ((mem_bundleChart_source _ _ _ _).mp hw').1] at hw
  exact hw

abbrev raw (q : S) (v : Euclidean (r+k-k)) : NormalTotal N :=
  ⟨q, ((normalBundle N).trivialization a).symm q v⟩

lemma raw_zero (q : S) (hq : q ∈ (normalBundle N).baseSet a) :
    raw N a q 0 = normalZero N q := by
  change (⟨q,(fiberLinearCoordinates N a q hq).symm 0⟩ : NormalTotal N) = _
  rw [map_zero]
  rfl

include ha hc hp hd hi in
lemma expression :
    ∃ F : Euclidean k × Euclidean (r+k-k) → Euclidean (r+k),
      ContDiffAt ℝ 1 F ((c p).val,0) ∧
      ∀ᶠ w : S × Euclidean (r+k-k) in 𝓝 (p,0),
        w.1 ∈ (normalBundle N).baseSet a ∧ ∃ h : raw N a w.1 w.2 ∈ K.domain,
        (K.homeomorph ⟨_,h⟩).val ∈ d.source ∧
        F ((c w.1).val,w.2) = (d (K.homeomorph ⟨_,h⟩).val).val := by
  obtain ⟨F,hF,h⟩ := smooth_expression N K p a ha c hc hp d hd hi
  refine ⟨F,hF,?_⟩
  let e := (normalBundle N).trivialization a
  let z : K.domain := ⟨normalZero N p,K.zero_mem p⟩
  have he : p ∈ e.baseSet := ((normalBundle N).trivialization_baseSet a).symm ▸ ha
  have hm : (K.homeomorph z).val ∈ d.source := by
    change (K.homeomorph ⟨normalZero N p,_⟩).val ∈ d.source
    rwa [K.zero_eq]
  have hd' : ∀ᶠ w : K.domain in 𝓝 z, (K.homeomorph w).val ∈ d.source :=
    (continuous_subtype_val.comp K.homeomorph.continuous).continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds hm)
  have hv := K.isOpen_domain.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr (hd'.and h)
  have ht : Tendsto (fun w : S × Euclidean (r+k-k) => raw N a w.1 w.2)
      (𝓝 (p,0)) (𝓝 z.val) := by
    change Tendsto _ _ (𝓝 (normalZero N p))
    rw [← raw_zero N a p ha]
    exact e.continuousOn_symm.continuousAt
      ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨he,Set.mem_univ _⟩)
  filter_upwards [ht hv, continuous_fst.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds he)] with w hw hq
  obtain ⟨⟨z',hz'⟩,⟨hd',hf⟩,eq⟩ := hw
  change z' = raw N a w.1 w.2 at eq
  subst z'
  refine ⟨((normalBundle N).trivialization_baseSet a) ▸
    (show w.1 ∈ e.baseSet from hq),hz',hd',?_⟩
  change F ((c w.1).val,(e ⟨w.1,e.symm w.1 w.2⟩).2) = _ at hf
  rw [e.apply_mk_symm hq] at hf
  exact hf

open SmoothManifolds.FiniteRegularityData
variable (L : Euclidean (r+k-k) →L[ℝ] Euclidean (r+k))
  (B : E r ≃L[ℝ] Euclidean (r+k-k)) (A : E (r+k) ≃L[ℝ] Euclidean (r+k))

include hp in
lemma block_deriv (F : Euclidean k × Euclidean (r+k-k) → Euclidean (r+k))
    (hF : ContDiffAt ℝ 1 F ((c p).val,0))
    (h : ∀ᶠ w : S × Euclidean (r+k-k) in 𝓝 (p,0),
        w.1 ∈ (normalBundle N).baseSet a ∧ ∃ h : raw N a w.1 w.2 ∈ K.domain,
        (K.homeomorph ⟨_,h⟩).val ∈ d.source ∧
        F ((c w.1).val,w.2) = (d (K.homeomorph ⟨_,h⟩).val).val)
    (hL : HasFDerivAt (fun v => (d (fiberImage N K a p ha v)).val) L 0) :
    HasFDerivAt F ((chartDerivative c d i p).coprod L) ((c p).val,0) := by
  let M := fderiv ℝ F ((c p).val,0)
  have hm : HasFDerivAt F M ((c p).val,0) := (hF.differentiableAt one_ne_zero).hasFDerivAt
  let I := ContinuousLinearMap.inl ℝ (Euclidean k) (Euclidean (r+k-k))
  let J := ContinuousLinearMap.inr ℝ (Euclidean k) (Euclidean (r+k-k))
  have h₁ : chartDerivative c d i p = M.comp I := by
    apply SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ p hp
    refine ⟨fun x => F (I x),hm.comp (f := I) (c p).val I.hasFDerivAt,?_⟩
    have ht : Tendsto (fun q : S => (q,(0 : Euclidean (r+k-k)))) (𝓝 p) (𝓝 (p,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually h] with q hq
    obtain ⟨hq,hz,_,he⟩ := hq
    have e : (⟨raw N a q 0,hz⟩ : K.domain) = ⟨_,K.zero_mem q⟩ :=
      Subtype.ext (raw_zero N a q hq)
    change F ((c q).val,0) = (d (K.homeomorph ⟨raw N a q 0,hz⟩).val).val at he
    rw [e,K.zero_eq] at he
    exact he
  have h₂ : L = M.comp J := by
    have hJ : HasFDerivAt (fun v => ((c p).val,v)) J 0 :=
      (hasFDerivAt_const (c p).val (0 : Euclidean (r+k-k))).prodMk (hasFDerivAt_id _)
    apply hL.unique
    apply (hm.comp 0 hJ).congr_of_eventuallyEq
    have ht : Tendsto (fun v : Euclidean (r+k-k) => (p,v)) (𝓝 0) (𝓝 (p,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually h] with v hv
    obtain ⟨_,hz,_,he⟩ := hv
    unfold fiberImage
    dsimp only
    erw [dite_eq_left hz]
    exact he.symm
  rw [h₁,h₂,show (M.comp I).coprod (M.comp J) = M by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.coprod_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,← map_add]
    simp [I,J]]
  exact hm

def blocks (r k : ℕ) : E (r+k) →L[ℝ] E r × E k :=
  { toFun := fun x => (WithLp.toLp 2 (fun i => x (Fin.castAdd k i)),
       WithLp.toLp 2 (fun j => x (Fin.natAdd r j)))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    cont := by fun_prop }

lemma chart_germ (F : Euclidean k × Euclidean (r+k-k) → Euclidean (r+k))
    (hF : ContDiffAt ℝ 1 F ((c p).val,0))
    (hD : HasFDerivAt F ((chartDerivative c d i p).coprod L) ((c p).val,0))
    (hA : ∀ x : E r, ∀ y : E k, A ((joinLocal r k).map (x,y)) =
      L (B x) + chartDerivative c d i p (frame k y))
    (g : E (r+k) → Euclidean (r+k)) (hg : g 0 = 0)
    (he : ∀ᶠ z in 𝓝 (0 : E (r+k)), g z =
      F (frame k (blocks r k z).2 + (c p).val,B (blocks r k z).1) - (d (i p)).val) :
    ChartSignSpec.Germ g A := by
  let M := ((frame k).toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ (E r) (E k)).comp (blocks r k))).prod
    (B.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ (E r) (E k)).comp (blocks r k)))
  let f := fun z => M z + ((c p).val,0)
  have e : f 0 = ((c p).val,0) := by simp [f]
  have h : g =ᶠ[𝓝 0] fun z => F (f z) - (d (i p)).val := by
    filter_upwards [he] with z hz
    rw [hz]
    simp only [f,Prod.mk_add_mk,add_zero, M,
      ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply]
    rfl
  have eq : ((chartDerivative c d i p).coprod L).comp M = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    have hz : (joinLocal r k).map (blocks r k z) = z :=
      congrArg (WithLp.toLp 2) (Fin.append_castAdd_natAdd (f := z.ofLp))
    exact (add_comm _ _).trans ((hA _ _).symm.trans (congrArg A hz))
  rw [← e] at hD hF
  exact ⟨hg, ((hF.comp (f := f) 0 (M.contDiff.contDiffAt.add contDiffAt_const)).sub
    contDiffAt_const).congr_of_eventuallyEq h, by
    rw [← eq]
    exact ((hD.comp (f := f) 0 (M.hasFDerivAt.add_const _)).sub_const _).congr_of_eventuallyEq h⟩
def onPoint : (supports (tubeSet N K) (tubeProj N K) p).unionPair ⟶ localPair Y (i p) where
  map := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  mapsTo := by
    intro v h e
    change v.val = i p at e
    rcases h with h|h
    · exact h ⟨p,e.symm⟩
    · apply h
      change (K.homeomorph.symm v).val.proj = p
      rw [show v = K.homeomorph ⟨_,K.zero_mem p⟩ from Subtype.ext (e.trans (K.zero_eq p).symm),
        Homeomorph.symm_apply_apply]
      rfl

lemma point_inj (n : ℕ) : Function.Injective
    ((relativeHomologyFunctor R R (n : ℤ)).map (onPoint N K p)) := by
  let x : K.target := ⟨i p,K.inclusion_mem ⟨p,rfl⟩⟩
  let T' := supports (tubeSet N K) (tubeProj N K) p
  let e : T'.unionPair ≅ localPair K.target x := {
    hom := ⟨𝟙 _,fun v hv eq => (onPoint N K p).mapsTo hv (congrArg Subtype.val eq)⟩
    inv := ⟨𝟙 _,by
      intro v hv
      by_cases h : v ∈ tubeSet N K
      · obtain ⟨q,hq⟩ := h
        have hq' : v = K.homeomorph ⟨_,K.zero_mem q⟩ :=
          Subtype.ext (hq.symm.trans (K.zero_eq q).symm)
        right
        change (K.homeomorph.symm v).val.proj ≠ p
        rw [hq',Homeomorph.symm_apply_apply]
        change q ≠ p
        exact fun eq => hv (Subtype.ext (hq.symm.trans (congrArg i eq)))
      · exact Or.inl h⟩
    hom_inv_id := PairMap.ext _ _ rfl
    inv_hom_id := PairMap.ext _ _ rfl }
  let := U.topologicalManifold.hausdorff
  have ho : IsIso ((relativeHomologyFunctor R R (n : ℤ)).map (openLocalInclusion K.target x)) :=
    P202.LocalOrientation.openLocalInclusion_isIso R _ K.isOpen_target x n
  apply (ModuleCat.mono_iff_injective _).mp
  rw [show onPoint N K p = e.hom ≫ openLocalInclusion K.target x from PairMap.ext _ _ rfl,
    Functor.map_comp]
  let H := relativeHomologyFunctor R R (n : ℤ)
  have hm : Mono (H.mapIso e).hom := inferInstance
  have hn : Mono (H.map (openLocalInclusion K.target x)) := inferInstance
  exact mono_comp' hm hn

lemma restrict_ambient (G : homology R R (TopCat.of Y) ((r+k : ℕ) : ℤ))
    (μ : Hrel R ⟨TopCat.of K.target,(tubeSet N K)ᶜ⟩ (r+k))
    (hμ : (relativeHomologyFunctor R R ((r+k : ℕ) : ℤ)).map (tubeIn N K) μ =
      (relativeHomologyFunctor R R ((r+k : ℕ) : ℤ)).map
        (supportMap (Set.subset_univ (Set.range i))) (absoluteToSupported R Y (r+k) G)) :
    let W := supports (tubeSet N K) (tubeProj N K) p
    let H := relativeHomologyFunctor R R ((r+k : ℕ) : ℤ)
    H.map (onPoint N K p) (H.map
      (DCupSpec.weaken W.space (Set.subset_union_left (s := W.left) (t := W.right))) μ) =
      restrictPoint R (Set.mem_univ (i p)) (r+k) (absoluteToSupported R Y (r+k) G) := by
  intro W H
  let j := pointMap (show i p ∈ Set.range i from ⟨p,rfl⟩)
  rw [← ModuleCat.comp_apply,← Functor.map_comp,show
    DCupSpec.weaken W.space (Set.subset_union_left (s := W.left) (t := W.right)) ≫
      onPoint N K p = tubeIn N K ≫ j from PairMap.ext _ _ rfl,
    Functor.map_comp,ModuleCat.comp_apply]
  change H.map (tubeIn N K) μ = _ at hμ
  erw [hμ,← ModuleCat.comp_apply,← Functor.map_comp]
  rfl
include hp in
lemma parameters {W : Set (S × Euclidean (r+k-k))} (hw : W ∈ 𝓝 (p,0)) :
    ∃ (f : punctured r ⟶ punctured r) (q : E k → S), Continuous q ∧ q 0 = p ∧
      (∀ y, q y = p → y = 0) ∧ (∀ y, q y ∈ c.source) ∧
      (∀ᶠ x : E r in 𝓝 0, f.map x = x) ∧
      (∀ᶠ y in 𝓝 (0 : E k), (c (q y)).val = frame k y + (c p).val) ∧
      ∀ (x : E r) (y : E k), (q y,B (f.map x)) ∈ W := by
  obtain ⟨V,hV,D,hD,hs⟩ := mem_nhds_prod_iff.mp hw
  have hb : Tendsto B (𝓝 0) (𝓝 0) := B.map_zero ▸ B.continuous.tendsto 0
  obtain ⟨f,hf,hfD,hf0,hf'⟩ := compress r (hb hD)
  let t := fun y : E k => Orientation.shift c ⟨p,hp⟩ (frame k y)
  have ht : Continuous t := ((frame k).continuous.add continuous_const).subtype_mk _
  have ht0 : t 0 = c p := Subtype.ext (by change frame k 0 + _ = _; rw [map_zero,zero_add])
  have hm : t 0 ∈ c.target := ht0.symm ▸ c.map_source hp
  have hq : c.symm (t 0) = p := by rw [ht0,c.left_inv hp]
  have hh : Tendsto (fun y => c.symm (t y)) (𝓝 0) (𝓝 p) := by
    simpa only [hq,Function.comp_def] using (c.symm.continuousAt hm).tendsto.comp (ht.tendsto 0)
  obtain ⟨g,hg,hgV,hg0,hg'⟩ := compress k
    (inter_mem (ht.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hm)) (hh hV))
  have mem (y : E k) : t (g y) ∈ c.target := (hgV y).1
  refine ⟨⟨TopCat.ofHom ⟨f,hf⟩,fun x h e => h (hf0 x e)⟩,fun y => c.symm (t (g y)),
    c.continuousOn_symm.comp_continuous (ht.comp hg) mem,?_,?_,
    fun y => c.map_target (mem y),hf',?_,fun x y => hs ⟨(hgV y).2,hfD x⟩⟩
  · dsimp only
    rw [show g 0 = 0 from hg'.self_of_nhds,hq]
  · intro y hy
    dsimp only at hy
    have e := c.right_inv (mem y)
    rw [hy] at e
    have ee : frame k (g y) + (c p).val = (c p).val := congrArg Subtype.val e.symm
    exact hg0 y ((frame k).injective ((add_right_cancel (ee.trans (zero_add _).symm)).trans (map_zero _).symm))
  · filter_upwards [hg'] with y hy
    rw [c.right_inv (mem y),hy]
    rfl

lemma raw_not_zero (q : S) (hq : q ∈ (normalBundle N).baseSet a)
    (v : Euclidean (r+k-k)) (hv : v ≠ 0) : raw N a q v ≠ normalZero N q := by
  intro h
  let e := (normalBundle N).trivialization a
  have he : q ∈ e.baseSet := ((normalBundle N).trivialization_baseSet a).symm ▸ hq
  rw [← raw_zero N a q hq] at h
  have eq := congrArg (fun z => (e z).2) h
  unfold raw at eq
  change (e ⟨q,e.symm q v⟩).2 = (e ⟨q,e.symm q 0⟩).2 at eq
  rw [e.apply_mk_symm he,e.apply_mk_symm he] at eq
  exact hv eq

lemma fiber_eval (hK : NormalCompatible N K) (ν : P202Specs.ThomClass.Orientation R N r)
    (u : HR R (ambientPair i) r) (hu : ThomSpec.embedded R N ν u)
    (g : HR R (modelPair.{0} (r+k-k)) r)
    (hg : relativePullback R (fiberCoordinates N a p ha) r g = ν.generator p)
    (b : ℤˣ)
    (hb : ∀ x, Oriented R (ContinuousLinearEquiv.refl ℝ (E r)) b x →
      ev R (punctured r) r (relativePullback R (upFrame B) r g) x = 1)
    (f : punctured r ⟶ punctured r) (hf : ∀ᶠ x : E r in 𝓝 0, f.map x = x)
    (j : punctured r ⟶ ambientPair i)
    (hj : ∀ x, ∃ h : raw N a p (B (f.map x)) ∈ K.domain,
      j.map x = (K.homeomorph ⟨_,h⟩).val) :
    ev R (punctured r) r (relativePullback R j r u) (b.val • model R r) = 1 := by
  choose hz he using hj
  let e := (normalBundle N).trivialization a
  have he' : p ∈ e.baseSet := ((normalBundle N).trivialization_baseSet a).symm ▸ ha
  let l : punctured r ⟶ slicePair N K p := {
    map := TopCat.ofHom ⟨fun x => ⟨_,rfl,hz x⟩, by
      apply Continuous.subtype_mk
      exact e.continuousOn_symm.comp_continuous
        (continuous_const.prodMk (B.continuous.comp f.map.hom.continuous))
        (fun _ => ⟨he',Set.mem_univ _⟩)⟩
    mapsTo := fun x hx => raw_not_zero N a p ha _
      (fun eq => f.mapsTo hx (B.injective (eq.trans B.map_zero.symm))) }
  have h₁ : j = l ≫ sliceToAmbient N K p :=
    PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext he))
  have h₂ : l ≫ sliceToFiber N K p ≫ fiberCoordinates N a p ha = f ≫ upFrame B := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply ULift.ext
    exact congrArg Prod.snd (e.apply_mk_symm he' (B (f.map x)))
  have hs : relativePullback R (sliceToAmbient N K p) r u =
      relativePullback R (sliceToFiber N K p) r (ν.generator p) :=
    (ThomLocal.disk R N ν u).mpr hu K hK p
  have ho : Oriented R (ContinuousLinearEquiv.refl ℝ (E r)) b (b.val • model R r) := by
    have hh := oriented R (ContinuousLinearEquiv.refl ℝ (E r)) b
    unfold framed at hh
    erw [show induced (ContinuousLinearEquiv.refl ℝ (E r)) = 𝟙 _ from PairMap.ext _ _ rfl,
      CategoryTheory.Functor.map_id,ModuleCat.id_apply] at hh
    exact hh
  rw [h₁,← pull_comp,hs,← hg,pull_comp R (sliceToFiber N K p),pull_comp,h₂,← pull_comp,
    eval_pull R f,map_germ R f hf,ModuleCat.id_apply]
  exact hb _ ho

lemma base_image {s : ℤˣ} {y : LocalGroup R S p k} (hs : chartValue R c ⟨p,hp⟩ s y)
    (q : punctured k ⟶ chartLocalPair c ⟨p,hp⟩)
    (hq : ∀ᶠ v : E k in 𝓝 0, (c (q.map v).val).val = frame k v + (c p).val) :
    (relativeHomologyFunctor R R (k : ℤ)).map
      (q ≫ chartInclusion c ⟨p,hp⟩) (s.val • model R k) = y := by
  apply chart_image R hs q (frame k)
  · have h : (fun v : E k => (c (q.map v).val).val - (c p).val) =ᶠ[𝓝 0] frame k := by
      filter_upwards [hq] with v hv
      rw [hv,add_sub_cancel_right]
    exact ⟨h.self_of_nhds.trans (map_zero _),
      (frame k).contDiff.contDiffAt.congr_of_eventuallyEq h,
      (frame k).hasFDerivAt.congr_of_eventuallyEq h⟩
  · have he : (frame k).trans (frame k).symm = ContinuousLinearEquiv.refl ℝ (E k) := by ext; simp
    rw [he,sign,ite_eq_left, mul_one]
    change 0 < (LinearEquiv.det (LinearEquiv.refl ℝ (E k))).val
    simp

lemma ambient_image (j : (box (punctured r) (punctured k)).Map
      (supports (tubeSet N K) (tubeProj N K) p))
    (hj : ∀ z, (j.map z).val ∈ d.source)
    (t : ℤˣ) (w : LocalGroup R Y (i p) (r+k)) (ht : chartValue R d ⟨i p,hi⟩ t w)
    (m : ℤ) (hm : m * sign (A.trans (frame (r+k)).symm) = t.val)
    (hg : ChartSignSpec.Germ (fun z : E (r+k) =>
      (d (j.map (blocks r k z)).val).val - (d (i p)).val) A) :
    let H := relativeHomologyFunctor R R ((r+k : ℕ) : ℤ)
    H.map (onPoint N K p) (H.map j.unionMap
      (m • H.map (splitLocal r k) (model R (r+k)))) = w := by
  intro H
  let l := splitLocal r k ≫ j.unionMap ≫ onPoint N K p
  let j' : punctured (r+k) ⟶ chartLocalPair d ⟨i p,hi⟩ := {
    map := TopCat.ofHom ⟨fun z => ⟨l.map z,hj ((splitLocal r k).map z)⟩,
      l.map.hom.continuous.subtype_mk _⟩
    mapsTo := fun _ h e => l.mapsTo h e }
  have e := chart_image R ht j' A hg m hm
  rw [show j' ≫ chartInclusion d ⟨i p,hi⟩ = l from PairMap.ext _ _ rfl] at e
  unfold l at e
  rw [Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply,map_zsmul] at e
  exact e

lemma param_map (f : punctured r ⟶ punctured r) (q : E k → S)
    (hq : Continuous q) (hq0 : ∀ y, q y = p → y = 0)
    (h : ∀ (x : E r) (y : E k), q y ∈ (normalBundle N).baseSet a ∧
      raw N a (q y) (B (f.map x)) ∈ K.domain) :
    ∃ j : (box (punctured r) (punctured k)).Map
        (supports (tubeSet N K) (tubeProj N K) p),
      (∀ x y, j.map (x,y) = K.homeomorph ⟨_,(h x y).2⟩) ∧
      ∀ x y, tubeProj N K (j.map (x,y)) = q y := by
  let e := (normalBundle N).trivialization a
  let v : E r × E k → K.domain := fun z => ⟨_,(h z.1 z.2).2⟩
  have hv : Continuous v := by
    apply Continuous.subtype_mk
    exact e.continuousOn_symm.comp_continuous
      ((hq.comp continuous_snd).prodMk
        ((B.continuous.comp f.map.hom.continuous).comp continuous_fst))
      (fun z => ⟨((normalBundle N).trivialization_baseSet a).symm ▸ (h z.1 z.2).1,
        Set.mem_univ _⟩)
  let j := TopCat.ofHom (⟨K.homeomorph ∘ v,K.homeomorph.continuous.comp hv⟩ :
    C(E r × E k,K.target))
  have e' (z : E r × E k) : tubeProj N K (j z) = q z.2 := by
    change (K.homeomorph.symm (K.homeomorph (v z))).val.proj = _
    rw [Homeomorph.symm_apply_apply]
  refine ⟨⟨j,?_,fun z hz he => hz (hq0 _ ((e' z).symm.trans he))⟩,
    fun _ _ => rfl,fun x y => e' (x,y)⟩
  intro z hz he
  let u : Slice N K (q z.2) := ⟨(v z).val,rfl,(v z).property⟩
  exact raw_not_zero N a _ (h z.1 z.2).1 _
    (fun eq => f.mapsTo hz (B.injective (eq.trans B.map_zero.symm)))
    ((tubular_mem_range_iff N K _ u).mp he)

lemma open_box (r k : ℕ) : (box (punctured r) (punctured k)).IsOpen := by
  exact ⟨isOpen_ne_fun (continuous_fst : Continuous (Prod.fst : E r × E k → E r))
    continuous_const,isOpen_ne_fun (continuous_snd : Continuous (Prod.snd : E r × E k → E k))
    continuous_const⟩

lemma contract (k : ℕ) : ContinuousMap.Homotopic (ContinuousMap.id (E k))
    (ContinuousMap.const _ (0 : E k)) := by
  apply ContinuousMap.Homotopic.symm
  exact ⟨{ toFun := fun z => (z.1 : ℝ) • z.2
           continuous_toFun := by fun_prop
           map_zero_left := fun x => zero_smul ℝ x
           map_one_left := fun x => one_smul ℝ x }⟩

set_option maxHeartbeats 2400000 in
theorem geometric : geometricType.{u} := by
  intro R _ _ _ r k S Y _ _ _ _ T U i hi N K hk o O ν hsign F G hF hG u hu μ hμ
  let := U.topologicalManifold.hausdorff
  have hclosed : IsClosed (tubeSet N K) :=
    (isCompact_range (continuous_iff_continuousAt.mpr
      (show ∀ p, ContinuousAt i p from fun p => (hi.1 p).1))).isClosed.preimage
      continuous_subtype_val
  suffices hn : NormalFirst R (tubeSet N K) (tubeProj N K) r k o.val
      (relativePullback R (tubeIn N K) r u) μ from
    ⟨hn,projection R r k S (forgetSmooth T) o F hF _ _ hclosed _ _ μ hn⟩
  intro p
  obtain ⟨a,ha,c,hc,hp,d,hd,hy,L,B,A,s,t,b,g,hL,_,hA,hs,ht,hsg,hg,hb⟩ := hsign p
  obtain ⟨D,hD,hh⟩ := expression N K p a ha c hc hp d hd hy
  have hder := block_deriv N K p a ha c hp d L D hD hh hL
  obtain ⟨f,q,hq,hq0,hq',hqc,hf,hqg,hw⟩ := parameters p c hp B hh
  have hraw :=
    (show ∀ (x : E r) (y : E k), q y ∈ (normalBundle N).baseSet a ∧
      ∃ h : raw N a (q y) (B (f.map x)) ∈ K.domain,
      (K.homeomorph ⟨_,h⟩).val ∈ d.source ∧
      D ((c (q y)).val,B (f.map x)) = (d (K.homeomorph ⟨_,h⟩).val).val from hw)
  have hbase := fun x y => (hraw x y).1
  choose hdom hd' hv using fun x y => (hraw x y).2
  obtain ⟨j,hj,hπ⟩ := param_map N K p a B f q hq hq' (fun x y => ⟨hbase x y,hdom x y⟩)
  let l : punctured k ⟶ chartLocalPair c ⟨p,hp⟩ := {
    map := TopCat.ofHom ⟨fun y => ⟨q y,hqc y⟩,hq.subtype_mk _⟩
    mapsTo := fun y h e => h (hq' y e) }
  refine ⟨punctured r,punctured k,j,l ≫ chartInclusion c ⟨p,hp⟩,(0 : E k),
    b.val • model R r,s.val • model R k,_,
    open_box r k,contract k,?_,?_,base_image R p c hp hs l hqg,
    signed_ordered R r k b s,?_⟩
  · apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact hπ z.1 z.2
  · rw [pull_comp]
    apply fiber_eval R N K p a ha B hk ν u hu g hg b hb f hf
    intro x
    change ∃ h : raw N a p (B (f.map x)) ∈ K.domain,
      (j.map (x,(0 : E k))).val = (K.homeomorph ⟨_,h⟩).val
    have aux (p' : S) (he : q 0 = p') : ∃ h : raw N a p' (B (f.map x)) ∈ K.domain,
        (j.map (x,(0 : E k))).val = (K.homeomorph ⟨_,h⟩).val := by
      subst p'
      exact ⟨hdom x 0,congrArg Subtype.val (hj x (0 : E k))⟩
    exact aux p hq0
  · apply point_inj R N K p (r+k)
    refine Eq.trans ?_ ((restrict_ambient R N K p G μ hμ).trans
      (hG (i p) (Set.mem_univ _))).symm
    have hjd (z : E r × E k) : (j.map z).val ∈ d.source := by
      obtain ⟨x,y⟩ := z
      rw [hj x y]
      exact hd' x y
    apply ambient_image R N K p d hy A j hjd t _ ht _ hsg
    apply chart_germ p c d L B A D hD hder hA
    · rw [map_zero,show (0 : E r × E k) = ((0 : E r),(0 : E k)) from rfl,hj]
      have e : (⟨_,hdom 0 0⟩ : K.domain) = ⟨_,K.zero_mem p⟩ := by
        apply Subtype.ext
        change raw N a (q 0) (B (f.map (0 : E r))) = normalZero N p
        rw [hq0,show f.map (0 : E r) = (0 : E r) from hf.self_of_nhds,map_zero,
          raw_zero N a p ha]
      rw [e,K.zero_eq,sub_self]
    · have tz : Tendsto (blocks r k) (𝓝 0) (𝓝 0) := by
        simpa using (blocks r k).continuous.tendsto 0
      filter_upwards [tz.fst_nhds.eventually hf,tz.snd_nhds.eventually hqg] with z hx hy'
      have e : ∀ w : E r × E k, j.map w = K.homeomorph ⟨_,hdom w.1 w.2⟩ :=
        fun w => hj w.1 w.2
      rw [e,← hv,hy',hx]

private lemma lift_zero {X Z : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Z] [Module ℝ Z] (d : Z →ₗ[ℝ] X) (x : X) (y : Z)
    (h : x + d y = 0) : d.range.mkQ x = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨-y,by rw [map_neg,← eq_neg_of_add_eq_zero_left h]⟩

section ModTwo
open P202.LocalOrientation P202.Cohomology.RealProjectiveRing
local notation "𝔽" => ZMod 2

lemma canonical_chart {n : ℕ} {X : Type} [TopologicalSpace X]
    (M : P202Specs.LocalOrientation.Manifold n X)
    (o : P202Specs.LocalOrientation.Orientation 𝔽 M)
    (c : Chart n X) (p : c.source) (t : ℤˣ) :
    chartValue 𝔽 c p t (o.val p.val) := by
  let H := relativeHomologyFunctor 𝔽 𝔽 n
  let f := H.map (centered c p)
  let g := H.map (chartInclusion c p)
  have : IsIso f := Orientation.centered_iso c p 𝔽
  have : IsIso g := chartExcision 𝔽 n X M c p n
  let ef := LinearEquiv.ofBijective f.hom
    ⟨(ModuleCat.mono_iff_injective f).mp inferInstance,
      (ModuleCat.epi_iff_surjective f).mp inferInstance⟩
  let eg := LinearEquiv.ofBijective g.hom
    ⟨(ModuleCat.mono_iff_injective g).mp inferInstance,
      (ModuleCat.epi_iff_surjective g).mp inferInstance⟩
  obtain ⟨x,⟨hx,hx'⟩,_⟩ := generators 𝔽 n _ (frame n) t
  obtain ⟨a,ha⟩ := ef.surjective x
  subst x
  exact ⟨a,ModTwoOrientation.generatorUnique _ (eg a) _
    ((generator_map_iff 𝔽 eg a).mpr ((generator_map_iff 𝔽 ef a).mp hx')) (o.property.1 _),hx⟩

def upIso {n m : ℕ} (C : E n ≃L[ℝ] Euclidean m) : punctured n ≅ modelPair.{0} m where
  hom := upFrame C
  inv := ⟨TopCat.ofHom ⟨fun x => C.symm x.down,C.symm.continuous.comp continuous_uliftDown⟩,
    fun _ h e => h (C.symm.injective (e.trans C.symm.map_zero.symm))⟩
  hom_inv_id := by
    apply PairMap.ext
    ext x
    exact C.symm_apply_apply x
  inv_hom_id := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact ULift.ext (C.apply_symm_apply x.down)

lemma canonical_fiber (ν : P202Specs.ThomClass.Orientation 𝔽 N r) (b : ℤˣ)
    (h : p ∈ (normalBundle N).baseSet a) :
    ∃ g : HR 𝔽 (modelPair.{0} (r+k-k)) r,
      relativePullback 𝔽 (fiberCoordinates N a p h) r g = ν.generator p ∧
      ∀ x, Oriented 𝔽 (ContinuousLinearEquiv.refl ℝ (E r)) b x →
        ev 𝔽 (punctured r) r (relativePullback 𝔽 (upFrame B) r g) x = 1 := by
  let H := relativeCohomologyFunctor 𝔽 𝔽 r
  let e := (H.mapIso (P202.ThomClass.fiberCoordinatesIso N a p h).op).toLinearEquiv
  let l := (H.mapIso (upIso B).op).toLinearEquiv
  refine ⟨e.symm (ν.generator p),e.apply_symm_apply _,?_⟩
  intro x hx
  obtain ⟨y,⟨hy,hy'⟩,_⟩ := generators 𝔽 r _ (ContinuousLinearEquiv.refl ℝ (E r)) b
  rw [show x = y from (oriented_eq 𝔽 _ _ hx).trans (oriented_eq 𝔽 _ _ hy).symm]
  exact perfectEvaluationOfGenerators _ _ _ _
    ((generator_map_iff 𝔽 l _).mpr ((generator_map_iff 𝔽 e.symm _).mpr (ν.generates p))) hy'

open SmoothManifolds.FiniteRegularityData
include hc hp in
lemma block_frame (hemb : IsSmoothMap T U i)
    (hd : d ∈ U.smoothStructure.val) (hi : i p ∈ d.source)
    (hl : ∀ v, (LinearMap.range (N.differential p)).mkQ
      ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hi).symm (L v)) =
        (fiberLinearCoordinates N a p ha).symm v) :
    ∃ A : E (r+k) ≃L[ℝ] Euclidean (r+k),
      ∀ x : E r, ∀ y : E k, A ((joinLocal r k).map (x,y)) =
        L (B x) + chartDerivative c d i p (frame k y) := by
  let C := N.sourceTangent.fiberCoordinates.equiv c hc p hp
  let D := N.ambientTangent.fiberCoordinates.equiv d hd (i p) hi
  let J := chartDerivative c d i p
  have hj (w : Euclidean k) : J w = D (N.differential p (C.symm w)) := by
    have he := SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative T U i
      hemb p (N.differential p) (N.isDifferential p) c d hc hd hp hi C D
      (N.sourceTangent.fiberCoordinates.isCoordinates c hc p hp)
      (N.ambientTangent.fiberCoordinates.isCoordinates d hd (i p) hi) (C.symm w)
    simpa only [LinearEquiv.apply_symm_apply] using he.symm
  let M := ((L.comp B.toContinuousLinearMap).coprod
    (J.comp (frame k).toContinuousLinearMap)).comp (blocks r k)
  have h (x : E r) (y : E k) : M ((joinLocal r k).map (x,y)) = L (B x) + J (frame k y) := by
    have he : blocks r k ((joinLocal r k).map (x,y)) = (x,y) := by
      apply Prod.ext
      · ext l
        exact Fin.append_left (⇑x) (⇑y) l
      · ext l
        exact Fin.append_right (⇑x) (⇑y) l
    rw [ContinuousLinearMap.comp_apply,he]
    rfl
  have hm : Function.Injective M.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    let x := (blocks r k z).1
    let y := (blocks r k z).2
    have e : (joinLocal r k).map (x,y) = z :=
      congrArg (WithLp.toLp 2) (Fin.append_castAdd_natAdd (f := z.ofLp))
    change M z = 0 at hz
    rw [← e,h,hj] at hz
    have hu := congrArg (fun w => D.symm w) hz
    simp only [map_add,LinearEquiv.symm_apply_apply,map_zero] at hu
    have hh := lift_zero (N.differential p) (D.symm (L (B x))) (C.symm (frame k y)) hu
    have hx : x = 0 := B.injective ((fiberLinearCoordinates N a p ha).symm.injective
      (((hl (B x)).symm.trans hh).trans (by simp)))
    rw [hx,map_zero,map_zero,map_zero,zero_add] at hu
    have hy : y = 0 := (frame k).injective (C.symm.injective
      (N.injective p (hu.trans (by simp))))
    rw [← e,hx,hy]
    apply PiLp.ext
    intro l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · exact Fin.append_left (⇑(0 : E r)) (⇑(0 : E k)) j
    · exact Fin.append_right (⇑(0 : E r)) (⇑(0 : E k)) j
  exact ⟨(M.toLinearMap.linearEquivOfInjective hm (frame (r+k)).toLinearEquiv.finrank_eq
    ).toContinuousLinearEquiv,h⟩

/-- The unique mod-two generators satisfy the determinant convention in every normalized tube. -/
theorem canonical_signs (hemb : SmoothManifolds.MapClassData.IsSmoothEmbedding T U i)
    (hk : NormalCompatible N K)
    (o : P202Specs.LocalOrientation.Orientation 𝔽 (forgetSmooth T))
    (O : P202Specs.LocalOrientation.Orientation 𝔽 (forgetSmooth U))
    (ν : P202Specs.ThomClass.Orientation 𝔽 N r) :
    normalSigns 𝔽 N K o.val O.val ν := by
  intro p
  obtain ⟨a,ha,d,hd,hi,L,hL,hl⟩ := hk p
  obtain ⟨c,hc,hp⟩ := T.smoothStructure.property.1.1 p
  let B : E r ≃L[ℝ] Euclidean (r+k-k) := (Nat.add_sub_cancel r k).symm ▸ frame r
  obtain ⟨A,hA⟩ := block_frame N p a ha c hc hp d L B hemb.1 hd hi hl
  obtain ⟨g,hg,hb⟩ := canonical_fiber N p a B ν 1 ha
  let t : ℤˣ := if 0 < (LinearEquiv.det (A.trans (frame (r+k)).symm).toLinearEquiv).val
    then 1 else -1
  refine ⟨a,ha,c,hc,hp,d,hd,hi,L,B,A,1,t,1,g,hL,hl,hA,
    canonical_chart _ o c _ 1,canonical_chart _ O d _ t,?_,hg,hb⟩
  unfold t sign
  split <;> simp
end ModTwo
open SmoothManifolds.FiniteRegularityData

/-- In signed charts the coorientation rule only tests linear lifts of
the quotient frame. It can be specified before a tube is chosen. -/
theorem signs_of_charts (hemb : SmoothManifolds.MapClassData.IsSmoothEmbedding T U i)
    (hk : NormalCompatible N K)
    (o : LocalChoice R k S) (O : LocalChoice R (r+k) Y)
    (ν : P202Specs.ThomClass.Orientation R N r)
    (σ : SmoothManifolds.OrientationData.SignedCharts T)
    (τ : SmoothManifolds.OrientationData.SignedCharts U)
    (ho : Matches R σ o) (hO : Matches R τ O)
    (hν : ∀ (p a : S) (ha : p ∈ (normalBundle N).baseSet a)
      (c : Chart k S) (hc : c ∈ T.smoothStructure.val) (hp : p ∈ c.source)
      (d : Chart (r+k) Y) (hd : d ∈ U.smoothStructure.val) (hi : i p ∈ d.source)
      (L : Euclidean (r+k-k) →L[ℝ] Euclidean (r+k))
      (B : E r ≃L[ℝ] Euclidean (r+k-k)) (A : E (r+k) ≃L[ℝ] Euclidean (r+k)),
      (∀ v, (LinearMap.range (N.differential p)).mkQ
        ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hi).symm (L v)) =
          (fiberLinearCoordinates N a p ha).symm v) →
      (∀ x : E r, ∀ y : E k, A ((joinLocal r k).map (x,y)) =
        L (B x) + chartDerivative c d i p (frame k y)) →
      ∀ (b : ℤˣ), b.val * (unitSign (σ.sign c hc ⟨p,hp⟩)).val *
        sign (A.trans (frame (r+k)).symm) = (unitSign (τ.sign d hd ⟨i p,hi⟩)).val →
      ∀ x, Oriented R (ContinuousLinearEquiv.refl ℝ (E r)) b x →
        ev R (punctured r) r (relativePullback R
          (upFrame B ≫ (P202.ThomClass.fiberCoordinatesIso N a p ha).inv) r
          (ν.generator p)) x = 1) :
    normalSigns R N K o O ν := by
  intro p
  obtain ⟨a,ha,d,hd,hi,L,hL,hl⟩ := hk p
  obtain ⟨c,hc,hp⟩ := T.smoothStructure.property.1.1 p
  let B : E r ≃L[ℝ] Euclidean (r+k-k) := (Nat.add_sub_cancel r k).symm ▸ frame r
  obtain ⟨A,hA⟩ := block_frame N p a ha c hc hp d L B hemb.1 hd hi hl
  let s := unitSign (σ.sign c hc ⟨p,hp⟩)
  let t := unitSign (τ.sign d hd ⟨i p,hi⟩)
  let a' : ℤˣ := if 0 < (LinearEquiv.det (A.trans (frame (r+k)).symm).toLinearEquiv).val
    then 1 else -1
  let b := t * s * a'
  have eq : b.val * s.val * sign (A.trans (frame (r+k)).symm) = t.val := by
    unfold b a' sign
    split <;> rcases Int.units_eq_one_or s with h|h <;> simp [h]
  let e := P202.ThomClass.fiberCoordinatesIso N a p ha
  let g := relativePullback R e.inv r (ν.generator p)
  refine ⟨a,ha,c,hc,hp,d,hd,hi,L,B,A,s,t,b,g,hL,hl,hA,ho c hc _,hO d hd _,eq,?_,?_⟩
  · exact ((relativeCohomologyFunctor R R r).mapIso e.op).toLinearEquiv.apply_symm_apply _
  · intro x hx
    unfold g
    rw [pull_comp]
    exact hν p a ha c hc hp d hd hi L B A hl hA b eq x hx
end JointTopology.ThomCap
