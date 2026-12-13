import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiSupports
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiCap

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex P202Specs P202Specs.RelativeSingularChains
open P202Specs.RelativeCupProduct P202Specs.CohomologyPairs P202Specs.SingularChains
open scoped TensorProduct
namespace GeoVolumeTwo.Betti.Cap

variable {P Q R : Pair.{0}} {D E : Data}

lemma push_comp (f : P ⟶ Q) (g : Q ⟶ R) (j : ℤ) (x : H P j) :
    push g j (push f j x) = push (f ≫ g) j x := by
  unfold push
  rw [Functor.map_comp]
  rfl

lemma pull_comp (f : P ⟶ Q) (g : Q ⟶ R) (p : ℕ) (a : HC R p) :
    pull f p (pull g p a) = pull (f ≫ g) p a := by
  unfold pull relativePullback
  rw [op_comp, Functor.map_comp]
  rfl

lemma openLocal (h : Good D) (W : Window D) : Excisive (localData W) :=
  openComparisonThm _ ⟨h.2.2.1.isOpen_compl.preimage continuous_subtype_val,
    W.opened.preimage continuous_subtype_val⟩

def excisionData (h : Good D) (W : Window D) : Excision.Data where
  pair := large W
  removed := W.Uᶜ
  subset := fun _ hx => Or.inl (fun ha => hx (interior_subset (W.inside ha)))
  closure_subset := by
    rw [closure_compl]
    exact subset_interior_iff_isOpen.mpr
      (h.2.2.1.isOpen_compl.union W.opened) |>.trans' (fun _ hx => Or.inl (fun ha => hx (W.inside ha)))

def excIso (h : Good D) (W : Window D) :
    (localData W).unionPair ≅ (excisionData h W).excised where
  hom := ⟨TopCat.ofHom ⟨fun x => ⟨x.val,not_not.mpr x.property⟩,
    continuous_subtype_val.subtype_mk _⟩,fun _ a => a⟩
  inv := ⟨TopCat.ofHom ⟨fun x => ⟨x.val,not_not.mp x.property⟩,
    continuous_subtype_val.subtype_mk _⟩,fun _ a => a⟩
  hom_inv_id := by apply PairMap.ext; rfl
  inv_hom_id := by apply PairMap.ext; rfl

lemma excBij (h : Good D) (W : Window D) (j : ℤ) : Function.Bijective (push (exc W) j) := by
  let T := excisionData h W
  have := (excisionThm T).1
  have : IsIso ((relativeHomologyFunctor ℚ ℚ j).map T.inclusion) :=
    inferInstanceAs (IsIso (homologyMap (relativeMap (ordinaryFunctor ℚ ℚ) T.inclusion) j))
  have he : exc W = (excIso h W).hom ≫ T.inclusion := by apply PairMap.ext; rfl
  rw [he]
  unfold push
  rw [Functor.map_comp]
  exact (ConcreteCategory.bijective_of_isIso _)

def liftClass (h : Good D) (W : Window D) (j : ℤ) :=
  (LinearEquiv.ofBijective (push (exc W) j) (excBij h W j)).symm.toLinearMap.comp (push (expand W) j)

lemma lift_eq (h : Good D) (W : Window D) (j : ℤ) (x : H D.rightPair j) :
    push (exc W) j (liftClass h W j x) = push (expand W) j x :=
  (LinearEquiv.ofBijective (push (exc W) j) (excBij h W j)).apply_symm_apply _

def localCap (M : Mixed.{0}) (h : Good D) (W : Window D) (p : ℕ) (j : ℤ) :
    HC (co D) p →ₗ[ℚ] H D.rightPair j →ₗ[ℚ] H (localData W).rightPair (j-p) :=
  ((M.cap _ (openLocal h W) p j).comp (pull (restrict W) p)).compl₂ (liftClass h W j)

lemma chart_of_formula {M : Mixed.{0}} {c : Operation} (hc : formula M c) : chart M c := by
  intro D h Y Z t ht W e p j a x y hy f
  rw [← pull_comp]
  exact ((hc D h W).2 j).2 e p _ _ _ hy


structure Over (W : Window D) (L : Window E) (g : Map D E) : Prop where
  u : Set.MapsTo g.f.map W.U L.U
  v : Set.MapsTo g.f.map W.V L.V

namespace Over
variable {W : Window D} {L : Window E} {g : Map D E} (r : Over W L g)
include r

def localMap : (localData W).Map (localData L) :=
  ⟨TopCat.ofHom ⟨fun x => ⟨g.f.map x.val,r.u x.property⟩,
     (g.f.map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ h => g.back.mapsTo h,fun _ h => r.v h⟩

def bigMap : large W ⟶ large L :=
  ⟨g.f.map,fun _ h => h.elim (fun a => Or.inl (g.back.mapsTo a)) (fun b => Or.inr (r.v b))⟩

lemma lift_natural (h : Good D) (k : Good E) (j : ℤ) (x : H D.rightPair j) :
    push r.localMap.unionMap j (liftClass h W j x) = liftClass k L j (push g.f j x) := by
  apply (excBij k L j).1
  have sq : r.localMap.unionMap ≫ exc L = exc W ≫ r.bigMap := by apply PairMap.ext; rfl
  have sq' : expand W ≫ r.bigMap = g.f ≫ expand L := by apply PairMap.ext; rfl
  rw [push_comp,sq,← push_comp,lift_eq,lift_eq,push_comp,sq',push_comp]

lemma local_natural (M : Mixed.{0}) (h : Good D) (k : Good E) (p : ℕ) (j : ℤ)
    (a : HC (co E) p) (x : H D.rightPair j) :
    push r.localMap.rightMap (j-p) (localCap M h W p j (pull g.back p a) x) =
      localCap M k L p j a (push g.f j x) := by
  change push _ _ (M.cap _ (openLocal h W) _ _ (pull (restrict W) p (pull g.back p a))
    (liftClass h W j x)) = M.cap _ (openLocal k L) _ _ (pull (restrict L) p a) _
  have sq : restrict W ≫ g.back = r.localMap.leftMap ≫ restrict L := by apply PairMap.ext; rfl
  rw [pull_comp,sq,← pull_comp,M.natural _ (openLocal k L),r.lift_natural h k]
  rfl

end Over

def ident (D : Data) : Map D D := ⟨𝟙 _,fun _ => Iff.rfl⟩

lemma smaller {W L : Window D} (u : W.U ⊆ L.U) (v : W.V ⊆ L.V) : Over W L (ident D) := ⟨u,v⟩

lemma local_mono (M : Mixed.{0}) (h : Good D) {W L : Window D}
    (r : Over W L (ident D)) (p : ℕ) (j : ℤ) (a : HC (co D) p) (x : H D.rightPair j) :
    push r.localMap.rightMap (j-p) (localCap M h W p j a x) = localCap M h L p j a x := by
  have e := r.local_natural M h h p j a x
  have e₁ : pull (ident D).back p a = a := by
    have he : (ident D).back = 𝟙 (co D) := by apply PairMap.ext; rfl
    rw [he]
    unfold pull relativePullback
    rw [op_id,CategoryTheory.Functor.map_id]
    rfl
  have e₂ : push (ident D).f j x = x := by
    change push (𝟙 D.rightPair) j x = _
    unfold push
    rw [CategoryTheory.Functor.map_id]
    rfl
  rwa [e₁,e₂] at e

open Thickening
structure Shrink (D : Data) where
  W : Window D
  opened : IsOpen W.U
  s : unitInterval → D.space → D.space
  cont : Continuous (fun z : unitInterval × D.space => s z.1 z.2)
  start : ∀ x, s 0 x = x
  left : ∀ t, Set.MapsTo (s t) D.left D.left
  right : ∀ t, Set.MapsTo (s t) D.right D.right
  finish : Set.MapsTo (s 1) W.U D.left
  ends : Set.MapsTo (s 1) W.V D.right

lemma shrink_exists (h : Good D) : Nonempty (Shrink D) := by
  obtain ⟨m,K,A,B,e,ha,hb⟩ := h.2.2.2.2
  refine ⟨⟨⟨e ⁻¹' neighborhood A,e ⁻¹' neighborhood B,?_,?_,
    (neighborhood_open B).preimage e.continuous⟩,(neighborhood_open A).preimage e.continuous,onSpace (X := D.space) e,
    continuous_onSpace e,onSpace_zero e,onSpace_mem e A ha,onSpace_mem e B hb,
    onSpace_end e A ha,onSpace_end e B hb⟩⟩
  · rw [((neighborhood_open A).preimage e.continuous).interior_eq,ha]
    exact Set.preimage_mono (neighborhood_contains A)
  · rw [hb]; exact Set.preimage_mono (neighborhood_contains B)

lemma push_homotopy {f g : P ⟶ Q} (H : PrismHomotopy.PairHomotopy f g) (j : ℤ) :
    push f j = push g j := by
  unfold push
  rw [(P202.PrismHomotopy.relativeHomology ℚ ℚ H j).1]

namespace Shrink
variable (S : Shrink D)

def back : (localData S.W).rightPair ⟶ out D :=
  ⟨TopCat.ofHom ⟨fun x => ⟨S.s 1 x.val,S.finish x.property⟩,
    (S.cont.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩,
    fun _ hx => S.ends hx⟩

lemma recovers (j : ℤ) (x : H (out D) j) :
    push S.back j (push (inc S.W) j x) = x := by
  have H : PrismHomotopy.PairHomotopy (𝟙 (out D)) (inc S.W ≫ S.back) := by
    refine ⟨⟨⟨fun z => ⟨S.s z.1 z.2.val,S.left _ z.2.property⟩,
      (S.cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
      fun x => Subtype.ext (S.start x.val),fun _ => rfl⟩,fun t x => S.right t x.property⟩
  rw [push_comp,← push_homotopy H]
  unfold push
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma injective (j : ℤ) : Function.Injective (push (inc S.W) j) :=
  Function.LeftInverse.injective (S.recovers j)

lemma tube (h : Good D) (A B : Set D.space) (ha : IsClosed A)
    (hb : A ⊆ interior B) (hs : ∀ t, Set.MapsTo (S.s t) A A) :
    ∃ U : Set D.space, IsOpen U ∧ A ⊆ U ∧ ∀ t, Set.MapsTo (S.s t) U B := by
  have := h.1
  obtain ⟨T,U,_,hu,ht,ha',he⟩ := generalized_tube_lemma
    (isCompact_univ (X := unitInterval)) ha.isCompact (isOpen_interior.preimage S.cont)
    (fun z hz => hb (hs z.1 hz.2))
  exact ⟨U,hu,ha',fun t x hx => interior_subset (he (show (t,x) ∈ T ×ˢ U from ⟨ht trivial,hx⟩))⟩

lemma refineWindow (h : Good D) (L : Window D) :
    ∃ (W : Window D) (i : Over W S.W (ident D)) (k : Over W L (ident D)),
      Nonempty (PrismHomotopy.PairHomotopy k.localMap.rightMap
        (i.localMap.rightMap ≫ S.back ≫ inc L)) := by
  obtain ⟨U,hu,hf,hU⟩ := S.tube h _ _ h.2.2.1 L.inside S.left
  obtain ⟨V,hv,hb,hV⟩ := S.tube h _ L.V h.2.2.2.1
    (by rw [L.opened.interior_eq]; exact L.boundary) S.right
  let W : Window D := ⟨S.W.U ∩ U,S.W.V ∩ V,by
    rw [interior_inter,hu.interior_eq]
    exact Set.subset_inter S.W.inside hf,Set.subset_inter S.W.boundary hb,S.W.opened.inter hv⟩
  let i : Over W S.W (ident D) := smaller Set.inter_subset_left Set.inter_subset_left
  let k : Over W L (ident D) := smaller
    (fun x hx => S.start x ▸ hU 0 hx.2) (fun x hx => S.start x ▸ hV 0 hx.2)
  refine ⟨W,i,k,⟨⟨⟨⟨fun z => ⟨S.s z.1 z.2.val,hU _ z.2.property.2⟩,
    (S.cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
    fun x => Subtype.ext (S.start x.val),fun _ => rfl⟩,fun t x => hV t x.property.2⟩⟩⟩

def value (M : Mixed.{0}) (h : Good D) (p : ℕ) (j : ℤ) :
    HC (co D) p →ₗ[ℚ] H D.rightPair j →ₗ[ℚ] H (out D) (j-p) :=
  (localCap M h S.W p j).compr₂ (push S.back (j-p))

lemma computes (M : Mixed.{0}) (h : Good D) (L : Window D) (p : ℕ) (j : ℤ)
    (a : HC (co D) p) (x : H D.rightPair j) :
    push (inc L) (j-p) (S.value M h p j a x) = localCap M h L p j a x := by
  obtain ⟨W,i,k,⟨H⟩⟩ := S.refineWindow h L
  change push _ _ (push S.back _ (localCap M h S.W p j a x)) = _
  rw [← local_mono M h i,← local_mono M h k,push_comp,push_comp,push_homotopy H]

end Shrink

def supported (M : Mixed.{0}) : Operation :=
  fun _ h => (shrink_exists h).some.value M h

theorem supported_formula (M : Mixed.{0}) : formula M (supported M) := by
  intro D h W
  refine ⟨openLocal h W,fun j => ⟨excBij h W j,?_⟩⟩
  intro e p a x y hy
  have ey := (excBij h W j).1 (hy.trans (lift_eq h W j x).symm)
  subst y
  exact (shrink_exists h).some.computes M h W p j a x

lemma fromFormula {M : Mixed.{0}} {c : Operation} (hc : formula M c) (h : Good D)
    (W : Window D) (p : ℕ) (j : ℤ) (a : HC (co D) p) (x : H D.rightPair j) :
    push (inc W) (j-p) (c D h p j a x) = localCap M h W p j a x :=
  ((hc D h W).2 j).2 (openLocal h W) p a x _ (lift_eq h W j x)

theorem formula_unique {M : Mixed.{0}} {c d : Operation} (hc : formula M c) (hd : formula M d) :
    c = d := by
  funext D h p j
  ext a x
  obtain ⟨S⟩ := shrink_exists h
  apply S.injective
  rw [fromFormula hc,fromFormula hd]

def preWindow (g : Map D E) (L : Window E) : Window D where
  U := g.f.map ⁻¹' interior L.U
  V := g.f.map ⁻¹' L.V
  inside := by
    rw [(isOpen_interior.preimage g.f.map.hom.continuous).interior_eq]
    exact fun x hx => L.inside ((g.support x).mp hx)
  boundary := fun _ hx => L.boundary (g.f.mapsTo hx)
  opened := L.opened.preimage g.f.map.hom.continuous

theorem natural_of_formula {M : Mixed.{0}} {c : Operation} (hc : formula M c) :
    natural c := by
  intro D E h k g p j a x
  obtain ⟨S⟩ := shrink_exists k
  let W := preWindow g S.W
  let r : Over W S.W g := ⟨fun _ hx => interior_subset hx,fun _ hx => hx⟩
  have sq : g.onSupport ≫ inc S.W = inc W ≫ r.localMap.rightMap := by apply PairMap.ext; rfl
  apply S.injective
  rw [push_comp,sq,← push_comp,fromFormula hc,fromFormula hc,r.local_natural]

open CategoryTheory.Limits P202.CapProducts

abbrev pr (P : Pair.{0}) := RelativeSingularChains.projection (ordinaryFunctor ℚ ℚ) P
abbrev relMap {P Q : Pair.{0}} (f : P ⟶ Q) := relativeMap (ordinaryFunctor ℚ ℚ) f
abbrev enlarge {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) :
    (⟨X,A⟩ : Pair) ⟶ (⟨X,B⟩ : Pair) := ⟨𝟙 _,h⟩

lemma pr_enlarge {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) :
    pr ⟨X,A⟩ ≫ relMap (enlarge h) = pr ⟨X,B⟩ := by
  rw [pr,relMap,projection_map]
  change (ordinaryFunctor ℚ ℚ).map (𝟙 X) ≫ _ = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp]

def toSum (T : Data) {B : Set T.space} (h : B ⊆ T.right) :
    ordinary ℚ ℚ ⟨T.space,B⟩ ⟶ sumQuotient ℚ T :=
  cokernel.desc _ (sumProjection ℚ T) (by
    have he : inclusion (ordinaryFunctor ℚ ℚ) (⟨T.space,B⟩ : Pair) =
        (ordinaryFunctor ℚ ℚ).map (enlarge h).restrict ≫ inclusion (ordinaryFunctor ℚ ℚ) T.rightPair := by
      have e := inclusion_square (ordinaryFunctor ℚ ℚ) (enlarge h)
      simpa [enlarge] using e
    rw [he,Category.assoc]
    have hr := cokernel.condition (sumInclusion ℚ T)
    have e := congrArg (fun g => biprod.inr ≫ g) hr
    simp only [sumInclusion,biprod.inr_desc_assoc,comp_zero] at e
    rw [show inclusion (ordinaryFunctor ℚ ℚ) T.rightPair ≫ sumProjection ℚ T = 0 from e,comp_zero])

lemma pr_sum (T : Data) {B : Set T.space} (h : B ⊆ T.right) :
    pr ⟨T.space,B⟩ ≫ toSum T h = sumProjection ℚ T := cokernel.π_desc _ _ _

lemma sum_union (T : Data) {B : Set T.space} (h : B ⊆ T.right) :
    toSum T h ≫ sumToUnion ℚ T = relMap (enlarge (h.trans Set.subset_union_right : B ⊆ T.left ∪ T.right)) := by
  apply (cancel_epi (pr ⟨T.space,B⟩)).mp
  rw [← Category.assoc,pr_sum,pr_enlarge]
  exact cokernel.π_desc _ _ _

lemma cycle_lift {K L : ChainComplex (ModuleCat ℚ) ℤ} (f : K ⟶ L) (j : ℤ)
    (z : K.cycles j) : L.iCycles j (cyclesMap f j z) = f.f j (K.iCycles j z) :=
  congrArg (fun g => g z) (cyclesMap_i f j)

lemma mixed_absolute (M : Mixed.{0}) (A : CapProducts.PairProducts.{0,0} ℚ)
    (T : Data) (e : Excisive T) {B : Set T.space} (h : B ⊆ T.right)
    (p : ℕ) (j : ℤ) (a : HC T.leftPair p) (x : H ⟨T.space,B⟩ j) :
    M.cap T e p j a (push (enlarge (h.trans Set.subset_union_right : B ⊆ T.left ∪ T.right)) j x) =
      push (enlarge h) (j-p) (A.absolute ⟨T.space,B⟩ p j (forget ℚ T.leftPair p a ⊗ₜ[ℚ] x)) := by
  let P : Pair := ⟨T.space,B⟩
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains ℚ ℚ T.leftPair).homologyπ (p : ℤ))).mp inferInstance a
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinary ℚ ℚ P).homologyπ j)).mp inferInstance x
  obtain ⟨c,hc⟩ := projection_surjective ℚ P j ((ordinary ℚ ℚ P).iCycles _ z)
  let f := relativeToAbsolute ℚ ℚ T.leftPair
  have hf : forget ℚ T.leftPair p ((relativeCochains ℚ ℚ T.leftPair).homologyπ _ a) =
      (ordinaryCochains ℚ ℚ T.space).homologyπ _ (cyclesMap f (p : ℤ) a) :=
    congrArg (fun g => g a) (homologyπ_naturality f _)
  have ht : (sumProjection ℚ T).f j c = (sumQuotient ℚ T).iCycles j
      (cyclesMap (toSum T h) j z) := by
    rw [cycle_lift,← hc,← pr_sum T h]
    rfl
  obtain ⟨u,hu,eu⟩ := M.represents T e p j a _ c ht
  obtain ⟨v,hv,ev⟩ := A.absolute_represents P p j (cyclesMap f _ a) z c hc
  have he := congrArg (fun g => homologyMap g j) (sum_union T h)
  rw [homologyMap_comp] at he
  have hs : push (enlarge (h.trans Set.subset_union_right : B ⊆ T.left ∪ T.right)) j
      ((ordinary ℚ ℚ P).homologyπ j z) =
      homologyMap (sumToUnion ℚ T) j ((sumQuotient ℚ T).homologyπ j (cyclesMap (toSum T h) j z)) := by
    change homologyMap (relMap _) j _ = _
    rw [← he,ModuleCat.comp_apply]
    exact congrArg (fun y => homologyMap (sumToUnion ℚ T) j y)
      (congrArg (fun g => g z) (homologyπ_naturality (toSum T h) j))
  rw [hf,hs,eu,ev]
  refine Eq.trans ?_ (congrArg (fun g => g v) (homologyπ_naturality (relMap (enlarge h)) (j-p))).symm
  apply congrArg (fun y => (ordinary ℚ ℚ T.rightPair).homologyπ _ y)
  apply cycles_injective
  refine Eq.trans hu ((Eq.trans ?_ (cycle_lift (relMap (enlarge h)) (j-p) v).symm))
  rw [hv]
  have hv' : CupProduct.cocycleValue ℚ P.space p (cyclesMap f _ a) =
      relativeCocycleValue ℚ T.leftPair p a :=
    congrArg (fun y => ordinaryCochainsEquiv ℚ ℚ T.space p y)
      (congrArg (fun g => g a) (cyclesMap_i f (p : ℤ)))
  rw [hv']
  exact congrArg (fun g => g.f (j-p)
    (CapProducts.cap ℚ T.space p j (relativeCocycleValue ℚ T.leftPair p a) c)) (pr_enlarge h).symm

lemma boundary_inj (S : Shrink D) (j : ℤ) :
    Function.Injective (push (enlarge S.W.boundary) j) := by
  let g : (⟨D.space,S.W.V⟩ : Pair) ⟶ D.rightPair :=
    ⟨TopCat.ofHom ⟨S.s 1,S.cont.comp (continuous_const.prodMk continuous_id)⟩,S.ends⟩
  have H : PrismHomotopy.PairHomotopy (𝟙 D.rightPair) (enlarge S.W.boundary ≫ g) :=
    ⟨⟨⟨fun z => S.s z.1 z.2,S.cont⟩,S.start,fun _ => rfl⟩,fun t x => S.right t x.property⟩
  apply Function.LeftInverse.injective (g := push g j)
  intro x
  rw [push_comp,← push_homotopy H]
  unfold push
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem forget_of_formula {M : Mixed.{0}} {c : Operation} (hc : formula M c) : forgetLaw c := by
  intro A D h p j a x
  obtain ⟨S⟩ := shrink_exists h
  let W := S.W
  let T : Data := ⟨D.space,D.leftᶜ,W.V⟩
  have e : Excisive T := openComparisonThm _ ⟨h.2.2.1.isOpen_compl,W.opened⟩
  let f : (localData W).Map T := ⟨(restrict W).map,fun _ hx => hx,fun _ hx => hx⟩
  have sq : includeSupport D ≫ enlarge W.boundary = inc W ≫ f.rightMap := by apply PairMap.ext; rfl
  apply boundary_inj S
  rw [push_comp,sq,← push_comp,fromFormula hc]
  change push f.rightMap _ (M.cap _ (openLocal h W) p j (pull f.leftMap p a)
    (liftClass h W j x)) = _
  rw [M.natural _ e]
  change M.cap T e p j a (push (exc W) j (liftClass h W j x)) = _
  rw [lift_eq]
  exact mixed_absolute M A T e W.boundary p j a x

namespace Three
open P202Specs.SmallChainHomology P202.SmallChainEquivalence P202.RelativeCupProduct
open scoped Simplicial
open Opposite

variable (T : Data) (V : Set T.space)
abbrev total : Pair := ⟨T.space,(T.left ∪ T.right) ∪ V⟩
abbrev whole : Data := ⟨T.space,T.left ∪ T.right,V⟩
abbrev firstStep : Data := ⟨T.space,T.left,T.right ∪ V⟩
abbrev secondStep : Data := ⟨T.space,T.right,V⟩
abbrev tripleInc := biprod.desc (sumInclusion ℚ T) (inclusion (ordinaryFunctor ℚ ℚ) (⟨T.space,V⟩ : Pair))

variable (h : T.IsOpen) (v : IsOpen V)
def cover : OpenCover (total T V).sub (Option Bool) where
  sets i := match i with
    | none => Subtype.val ⁻¹' V
    | some false => Subtype.val ⁻¹' T.left
    | some true => Subtype.val ⁻¹' T.right
  isOpen i := by
    rcases i with _ | (_|_)
    · exact v.preimage continuous_subtype_val
    · exact h.1.preimage continuous_subtype_val
    · exact h.2.preimage continuous_subtype_val
  covers x := by
    rcases x.property with (hx|hx)|hx
    · exact ⟨some false,hx⟩
    · exact ⟨some true,hx⟩
    · exact ⟨none,hx⟩

abbrev smallInc :=
  smallInclusion ℚ (cover T V h v) ≫ chainMap ℚ ℚ (total T V).inclusion

lemma small_range (n : ℕ) :
    ((smallInc T V h v).f n).hom.range ≤
      sumChains ℚ T n ⊔ ((chainMap ℚ ℚ (⟨T.space,V⟩ : Pair).inclusion).f n).hom.range := by
  let b := smallBasis ℚ (cover T V h v) n
  let f := ((smallInc T V h v).f n).hom
  change f.range ≤ _
  rw [LinearMap.range_eq_map,← b.span_eq,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
  let σ := (TopCat.toSSet.map (total T V).inclusion).app (op ⦋n⦌) s.val
  have e : f (b s) = Finsupp.single σ 1 := by
    change Finsupp.mapDomain _ (smallBasis ℚ (cover T V h v) n s).val = _
    rw [smallBasis_coe]
    exact Finsupp.mapDomain_single
  rw [e]
  have mem (A : Set T.space) (ha : InSubspace (⟨T.space,A⟩ : Pair) n σ) :
      Finsupp.single σ (1 : ℚ) ∈ ((chainMap ℚ ℚ (⟨T.space,A⟩ : Pair).inclusion).f n).hom.range := by
    obtain ⟨t,ht⟩ := (P202.RelativeSingularChains.simplex_image _ _ _).mpr ha
    refine ⟨Finsupp.single t 1,?_⟩
    exact Finsupp.mapDomain_single.trans (congrArg (fun z => Finsupp.single z (1 : ℚ)) ht)
  obtain ⟨i,hi⟩ := s.property
  rcases i with _ | (_|_)
  · exact Submodule.mem_sup_right (mem V fun x => hi ⟨x,rfl⟩)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (mem T.left fun x => hi ⟨x,rfl⟩))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (mem T.right fun x => hi ⟨x,rfl⟩))

abbrev into := HomologicalComplex.extendMap (smallInclusion ℚ (cover T V h v)) (degreeEmbedding 0)
abbrev small := into T V h v ≫ inclusion (ordinaryFunctor ℚ ℚ) (total T V)

lemma small_le (j : ℤ) :
    ((small T V h v).f j).hom.range ≤ ((tripleInc T V).f j).hom.range := by
  by_cases hj : 0 ≤ j
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    let e := ordinaryNonnegativeIso ℚ ℚ T.space n
    suffices he : (((small T V h v).f n) ≫ e.hom).hom.range ≤
        (((tripleInc T V).f n) ≫ e.hom).hom.range by
      rintro _ ⟨a,rfl⟩
      obtain ⟨b,hb⟩ := he (show ((small T V h v).f n ≫ e.hom) a ∈
        (((small T V h v).f n) ≫ e.hom).hom.range from ⟨a,rfl⟩)
      exact ⟨b,e.toLinearEquiv.injective hb⟩
    have ee : small T V h v = HomologicalComplex.extendMap (smallInc T V h v) (degreeEmbedding 0) :=
      (HomologicalComplex.extendMap_comp _ _ (degreeEmbedding 0)).symm
    unfold e tripleInc
    rw [range_biprod_desc_post_f,sumInclusion_post_range,ordinary_inclusion_post_range,ee,
      HomologicalComplex.extendMap_f _ _
        (show (degreeEmbedding 0).f n = (n : ℤ) by change (0 : ℤ) + n = n; omega)]
    change ((_ ≫ (smallInc T V h v).f n ≫ e.inv) ≫ e.hom).hom.range ≤ _
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,ModuleCat.hom_comp]
    exact (LinearMap.range_comp_le_range _ _).trans (small_range T V h v n)
  · have hz := P202.SingularChains.ordinary_negative_chains ℚ ℚ T.space j (by omega)
    rw [hz.eq_of_tgt ((small T V h v).f j) 0,ModuleCat.hom_zero,LinearMap.range_zero]
    exact bot_le

def cmp : cokernel (small T V h v) ⟶ ordinary ℚ ℚ (total T V) :=
  cokernel.desc _ (pr _) (by rw [small,Category.assoc]; simp [pr,RelativeSingularChains.projection])

lemma cmp_iso : QuasiIso (cmp T V h v) := by
  have hq : QuasiIso (smallInclusion ℚ (cover T V h v)) := by
    rw [quasiIso_iff]
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    exact P202.SmallChainHomology.absoluteComparison ℚ _ _ _ n
  have hi : QuasiIso (into T V h v) := by unfold into; infer_instance
  have hm : Mono (smallInclusion ℚ (cover T V h v)) := by
    apply HomologicalComplex.mono_of_mono_f
    intro n
    exact (ModuleCat.mono_iff_injective _).mpr fun _ _ e => Subtype.ext e
  have hm' : Mono (into T V h v) := P202.RelativeSingularChains.extend_mono _ _
  let f := small T V h v
  have hf : Mono f := by unfold f small; infer_instance
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hs : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _,mono_f := hf,epi_g := inferInstance }
  have ht : (sequence (ordinaryFunctor ℚ ℚ) (total T V)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _,
      mono_f := (by change Mono (inclusion (ordinaryFunctor ℚ ℚ) (total T V)); infer_instance),
      epi_g := inferInstance }
  let φ : S ⟶ sequence (ordinaryFunctor ℚ ℚ) (total T V) :=
    ShortComplex.Hom.mk (into T V h v) (𝟙 _) (cmp T V h v)
      (by rw [Category.comp_id]; rfl)
      (by rw [Category.id_comp]; exact (cokernel.π_desc _ _ _).symm)
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hs ht hi
    (inferInstanceAs (QuasiIso (𝟙 _)))

abbrev chains (X : TopCat.{0}) := ordinaryComplex ℚ ℚ X
abbrev sub (P : Pair.{0}) (j : ℤ) := ((inclusion (ordinaryFunctor ℚ ℚ) P).f j).hom.range
abbrev bd {X : TopCat.{0}} (j : ℤ) := (chains X).d j (j-1)
def Rep (P : Pair.{0}) (j : ℤ) (c : (chains P.space).X j) (x : H P j) : Prop :=
  ∃ z : (ordinary ℚ ℚ P).cycles j, (ordinary ℚ ℚ P).iCycles _ z = (pr P).f j c ∧
    (ordinary ℚ ℚ P).homologyπ _ z = x

def Fine (j : ℤ) (c : (chains T.space).X j) : Prop :=
  bd j c ∈ (sub T.leftPair (j-1) ⊔ sub T.rightPair (j-1)) ⊔ sub (⟨T.space,V⟩ : Pair) (j-1)

include h v in
lemma represent (j : ℤ) (x : H (total T V) j) :
    ∃ c, Fine T V j c ∧ Rep (total T V) j c x := by
  have := cmp_iso T V h v
  let f := small T V h v
  let g := cmp T V h v
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap (cmp T V h v) j)).mp inferInstance x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((cokernel f).homologyπ j)).mp inferInstance y
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective ((cokernel.π f).f j)).mp inferInstance
    ((cokernel f).iCycles j z)
  refine ⟨c,?_,cyclesMap g j z,?_,(congrArg (fun l => l z) (homologyπ_naturality g j)).symm⟩
  · have eq : (f.f (j-1)).hom.range = ((cokernel.π f).f (j-1)).hom.ker :=
      ((ShortComplex.cokernelSequence_exact f).map (HomologicalComplex.eval (ModuleCat ℚ) _ (j-1))).moduleCat_range_eq_ker
    have hm : bd j c ∈ (f.f (j-1)).hom.range := by
      rw [eq]
      change (cokernel.π f).f (j-1) ((chains T.space).d j (j-1) c) = 0
      refine (congrArg (fun g => g c) ((cokernel.π f).comm j (j-1)).symm).trans ?_
      rw [ModuleCat.comp_apply,hc,chain_cycle_closed]
    have he := small_le T V h v (j-1) hm
    rw [tripleInc,range_biprod_desc_f,sumInclusion,range_biprod_desc_f] at he
    exact he
  · rw [cycle_lift,← hc]
    have e : cokernel.π f ≫ g = pr (total T V) := cokernel.π_desc _ _ _
    exact congrArg (fun l => l.f j c) e

set_option maxHeartbeats 175000
lemma sub_mono {X : TopCat.{0}} {A B : Set X} (hs : A ⊆ B) (j : ℤ) :
    sub ⟨X,A⟩ j ≤ sub ⟨X,B⟩ j := by
  intro c hc
  apply (projection_kernel ℚ _ j _).mp
  have he := congrArg (fun g => g.f j c) (pr_enlarge hs)
  exact he.symm.trans ((congrArg (fun y => (relMap (enlarge hs)).f j y)
    ((projection_kernel ℚ _ j _).mpr hc)).trans (map_zero _))

abbrev Split (j : ℤ) (c : (chains T.space).X j) :=
  bd j c ∈ sub T.leftPair (j-1) ⊔ sub T.rightPair (j-1)

lemma split_whole (j : ℤ) (c : (chains T.space).X j) (hc : Fine T V j c) :
    Split (whole T V) j c :=
  by
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hc
    obtain ⟨l,hl,r,hr,rfl⟩ := Submodule.mem_sup.mp hu
    refine Submodule.mem_sup.mpr ⟨l+r,?_,w,hw,he⟩
    exact Submodule.add_mem _ (sub_mono (Set.subset_union_left : T.left ⊆ T.left ∪ T.right) _ hl)
      (sub_mono (Set.subset_union_right : T.right ⊆ T.left ∪ T.right) _ hr)

lemma split_first (j : ℤ) (c : (chains T.space).X j) (hc : Fine T V j c) :
    Split (firstStep T V) j c := by
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hc
  obtain ⟨l,hl,r,hr,rfl⟩ := Submodule.mem_sup.mp hu
  refine Submodule.mem_sup.mpr ⟨l,hl,r+w,?_,(add_assoc _ _ _).symm.trans he⟩
  exact Submodule.add_mem _ (sub_mono (Set.subset_union_left : T.right ⊆ T.right ∪ V) _ hr)
    (sub_mono (Set.subset_union_right : V ⊆ T.right ∪ V) _ hw)

lemma rep_cap (M : Mixed.{0}) (e : Excisive T) (p : ℕ) (j : ℤ)
    (a : (relativeCochains ℚ ℚ T.leftPair).cycles (p : ℤ))
    (c : (chains T.space).X j) (hc : Split T j c) (x : H T.unionPair j)
    (hx : Rep T.unionPair j c x) :
    Rep T.rightPair (j-p) (cap ℚ T.space p j (relativeCocycleValue ℚ T.leftPair p a) c)
      (M.cap T e p j ((relativeCochains ℚ ℚ T.leftPair).homologyπ _ a) x) := by
  have hz : (sumQuotient ℚ T).d j (j-1) ((sumProjection ℚ T).f j c) = 0 := by
    refine (congrArg (fun g => g c) ((sumProjection ℚ T).comm j (j-1))).trans ?_
    have eq : ((sumInclusion ℚ T).f (j-1)).hom.range = ((sumProjection ℚ T).f (j-1)).hom.ker :=
      ((ShortComplex.cokernelSequence_exact (sumInclusion ℚ T)).map
        (HomologicalComplex.eval (ModuleCat ℚ) _ (j-1))).moduleCat_range_eq_ker
    unfold sumInclusion at eq
    rw [range_biprod_desc_f] at eq
    rw [ModuleCat.comp_apply]
    exact (eq.le hc)
  let z := chainCycle _ j _ hz
  have he : (sumQuotient ℚ T).iCycles j z = (sumProjection ℚ T).f j c := chainCycle_i _ _ _ _
  obtain ⟨u,hu,eu⟩ := M.represents T e p j a z c he.symm
  obtain ⟨y,hy,rfl⟩ := hx
  have ey : y = cyclesMap (sumToUnion ℚ T) j z := by
    apply cycles_injective
    rw [hy,cycle_lift,he]
    exact congrArg (fun g => g.f j c) (show sumProjection ℚ T ≫ sumToUnion ℚ T = pr T.unionPair from
      cokernel.π_desc _ _ _).symm
  refine ⟨u,hu,eu.symm.trans ?_⟩
  subst y
  exact congrArg (fun t => M.cap T e p j ((relativeCochains ℚ ℚ T.leftPair).homologyπ _ a) t)
    (congrArg (fun g => g z) (homologyπ_naturality (sumToUnion ℚ T) j))

lemma cast_sub (P : Pair.{0}) {i j : ℤ} (e : i = j) (c : (chains P.space).X i)
    (hc : c ∈ sub P i) : CapProducts.castOrdinary ℚ e c ∈ sub P j := by subst j; exact hc

lemma split_second (p : ℕ) (j : ℤ) (a : (relativeCochains ℚ ℚ T.leftPair).cycles (p : ℤ))
    (c : (chains T.space).X j) (hc : Fine T V j c) :
    Split (secondStep T V) (j-p) (cap ℚ T.space p j (relativeCocycleValue ℚ T.leftPair p a) c) := by
  unfold Split bd
  erw [ordinaryBoundary ℚ T.space,relativeCocycleValue_delta ℚ T.leftPair p a,map_zero,LinearMap.zero_apply,map_zero,sub_zero]
  apply Submodule.smul_of_tower_mem
  unfold Fine bd at hc
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hc
  obtain ⟨l,hl,r,hr,rfl⟩ := Submodule.mem_sup.mp hu
  erw [← he,map_add,map_add,map_add,cap_annihilates_subspace ℚ T.leftPair p (j-1) _
    (relativeValue_vanishing ℚ T.leftPair p ((relativeCochains ℚ ℚ T.leftPair).iCycles _ a)) l hl,zero_add]
  exact Submodule.add_mem_sup (cast_sub _ _ _ (cap_preserves_subspace ℚ T.rightPair p _ _ _ hr))
    (cast_sub _ _ _ (cap_preserves_subspace ℚ (⟨T.space,V⟩ : Pair) p _ _ _ hw))

lemma sum_vanish (A : Set T.space)
    (hA : inclusion (ordinaryFunctor ℚ ℚ) (⟨T.space,A⟩ : Pair) ≫ sumProjection ℚ T = 0)
    (p : ℕ) (a : (sumCochains ℚ T).X (p : ℤ)) :
    sumValueLinear ℚ T p a ∈ vanishingCochains ℚ ℚ ⟨T.space,A⟩ p := by
  let P : Pair := ⟨T.space,A⟩
  change CupProduct.pullback ℚ P.inclusion p
    (ordinaryCochainsEquiv ℚ ℚ T.space p ((sumToAbsolute ℚ T).f (p : ℤ) a)) = 0
  rw [← P202.CupProduct.ordinaryCochainsEquiv_pullback]
  have he : ((ordinaryCochainFunctor ℚ ℚ).map P.inclusion.op).f (p : ℤ)
      ((sumToAbsolute ℚ T).f (p : ℤ) a) = 0 := by
    apply LinearMap.ext
    intro c
    change (sumQuotient ℚ T).X (p : ℤ) →ₗ[ℚ] ℚ at a
    change a
      ((sumProjection ℚ T).f (p : ℤ) ((inclusion (ordinaryFunctor ℚ ℚ) P).f (p : ℤ) c)) = 0
    have ez : (sumProjection ℚ T).f (p : ℤ) ((inclusion (ordinaryFunctor ℚ ℚ) P).f (p : ℤ) c) = 0 :=
      congrArg (fun g => g.f (p : ℤ) c) hA
    rw [ez,map_zero]
  rw [he,map_zero]

lemma sum_kill (p : ℕ) (j : ℤ) (a : (sumCochains ℚ T).X (p : ℤ))
    (c : (chains T.space).X j) (hc : Fine T V j c) :
    cap ℚ T.space p (j-1) (sumValueLinear ℚ T p a) (bd j c) ∈
      sub ⟨T.space,V⟩ (j-1-p) := by
  have hl := congrArg (fun g => biprod.inl ≫ g) (cokernel.condition (sumInclusion ℚ T))
  have hr := congrArg (fun g => biprod.inr ≫ g) (cokernel.condition (sumInclusion ℚ T))
  simp only [sumInclusion,biprod.inl_desc_assoc,biprod.inr_desc_assoc,comp_zero] at hl hr
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hc
  obtain ⟨l,hl',r,hr',rfl⟩ := Submodule.mem_sup.mp hu
  rw [← he,map_add,map_add,
    cap_annihilates_subspace ℚ T.leftPair p _ _ (sum_vanish T _ hl p a) l hl',
    cap_annihilates_subspace ℚ T.rightPair p _ _ (sum_vanish T _ hr p a) r hr',zero_add,zero_add]
  exact cap_preserves_subspace ℚ _ p _ _ _ hw

abbrev result : Pair := ⟨T.space,V⟩

lemma rep_zero (p : ℕ) (j : ℤ) (b : (sumCochains ℚ T).cycles (p : ℤ))
    (hb : (sumCochains ℚ T).homologyπ _ b = 0) (c : (chains T.space).X j) (hc : Fine T V j c)
    (x : H (result T V) (j-p)) (hx : Rep (result T V) (j-p)
      (cap ℚ T.space p j (sumCocycleValue ℚ T p b) c) x) : x = 0 := by
  obtain ⟨z,hz,rfl⟩ := hx
  let P := result T V
  cases p with
  | zero =>
    obtain ⟨u,hu⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℚ
      ((sumCochains ℚ T).sc 0) b).mp hb
    have : Subsingleton (((sumCochains ℚ T).sc 0).X₁) := by
      change Subsingleton ((sumCochains ℚ T).X ((ComplexShape.up ℤ).prev 0))
      rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)]
      exact ModuleCat.subsingleton_of_isZero
        (P202.CohomologyPairs.dual_isZero ℚ ℚ _ (sumQuotient_negative ℚ T (-1) (by omega)))
    rw [show u = 0 from Subsingleton.elim _ _,map_zero] at hu
    have be : b = 0 := (ModuleCat.mono_iff_injective ((sumCochains ℚ T).iCycles 0)).mp
      inferInstance (hu.symm.trans (map_zero _).symm)
    subst b
    simp only [sumCocycleValue,map_zero,LinearMap.zero_apply] at hz
    rw [show z = 0 from cycles_injective _ _ (hz.trans (map_zero _).symm),map_zero]
  | succ p =>
    obtain ⟨a,ha⟩ := (cochain_class_zero_positive _ p b).mp hb
    apply (chain_class_zero_iff _ _ z).mpr
    let k := j-((p+1 : ℕ) : ℤ)
    let u := sumValueLinear ℚ T p a
    have hd : CupProduct.delta ℚ T.space p u = sumCocycleValue ℚ T (p+1) b := by
      unfold u
      rw [← sumValueLinear_d,ha]; rfl
    have he : j-(p:ℤ)=k+1 := by unfold k; omega
    refine ⟨-((-1 : ℤ)^p • (pr P).f (k+1) (CapProducts.castOrdinary ℚ he (cap ℚ T.space p j u c))),?_⟩
    rw [map_neg,map_zsmul]
    have hzero := (projection_kernel ℚ P k _).mpr (cast_sub P (show j-1-(p:ℤ)=k by unfold k; omega)
      _ (sum_kill T V p j a c hc))
    have heq := congrArg (fun g => g (CapProducts.castOrdinary ℚ he (cap ℚ T.space p j u c)))
      ((pr P).comm (k+1) k)
    simp only [ModuleCat.comp_apply] at heq
    erw [heq,cap_boundary_degrees ℚ T.space p j (k+1) k he (by omega),hd,map_zsmul,map_sub,hzero,zero_sub]
    simp only [smul_neg,neg_neg,smul_smul,← mul_pow]
    norm_num
    exact hz.symm

lemma same_class (p : ℕ) (j : ℤ) (a b : (sumCochains ℚ T).cycles (p : ℤ))
    (hab : (sumCochains ℚ T).homologyπ _ a = (sumCochains ℚ T).homologyπ _ b)
    (c : (chains T.space).X j) (hc : Fine T V j c) (x y : H (result T V) (j-p))
    (hx : Rep (result T V) (j-p) (cap ℚ T.space p j (sumCocycleValue ℚ T p a) c) x)
    (hy : Rep (result T V) (j-p) (cap ℚ T.space p j (sumCocycleValue ℚ T p b) c) y) : x = y := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  apply sub_eq_zero.mp
  apply rep_zero T V p j (a-b) (by rw [map_sub,hab,sub_self]) c hc
  refine ⟨z-w,?_,map_sub _ _ _⟩
  rw [map_sub,hz,hw]
  simp only [sumCocycleValue,map_sub,LinearMap.sub_apply]

lemma rep_cast {P : Pair.{0}} {i j : ℤ} (e : i = j) {x : H P j} {c : (chains P.space).X i}
    (h : Rep P j (CapProducts.castOrdinary ℚ e c) x) :
    ∃ y, Rep P i c y ∧ HEq y x := by
  subst j
  exact ⟨x,h,HEq.rfl⟩

lemma rep_change {X : TopCat.{0}} {A B : Set X} (s : A ⊆ B) (j : ℤ) (c : (chains X).X j)
    (x : H ⟨X,A⟩ j) (hx : Rep ⟨X,A⟩ j c x) :
    Rep ⟨X,B⟩ j c (push (enlarge s) j x) := by
  obtain ⟨z,hz,rfl⟩ := hx
  let f := relMap (enlarge s)
  refine ⟨cyclesMap f j z,?_,(congrArg (fun g => g z) (homologyπ_naturality f j)).symm⟩
  rw [cycle_lift,hz]
  exact congrArg (fun g => g.f j c) (pr_enlarge s)

def assoc : (total T V) ⟶ (firstStep T V).unionPair :=
  enlarge (by rw [Set.union_assoc] : (T.left ∪ T.right) ∪ V ⊆ T.left ∪ (T.right ∪ V))

set_option maxHeartbeats 400000 in
include h v in
theorem mixed_iterate (M : Mixed.{0}) (C : RelativeCup.{0}) (e : Excisive T)
    (u : Excisive (whole T V)) (r : Excisive (firstStep T V)) (s : Excisive (secondStep T V))
    (p q : ℕ) (j : ℤ) (a : HC T.leftPair p) (b : HC T.rightPair q) (x : H (total T V) j) :
    HEq (M.cap (whole T V) u (p+q) j (C.cup T e p q a b) x)
      (M.cap (secondStep T V) s q (j-p) b
        (M.cap (firstStep T V) r p j a (push (assoc T V) j x))) := by
  obtain ⟨c,hc,hx⟩ := represent T V h v j x
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains ℚ ℚ T.leftPair).homologyπ (p : ℤ))).mp inferInstance a
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains ℚ ℚ T.rightPair).homologyπ (q : ℤ))).mp inferInstance b
  obtain ⟨d,hd,ed⟩ := C.represents T e p q a b
  let n := ((p+q : ℕ) : ℤ)
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains ℚ ℚ T.unionPair).homologyπ n)).mp inferInstance
    (C.cup T e p q ((relativeCochains ℚ ℚ T.leftPair).homologyπ _ a)
      ((relativeCochains ℚ ℚ T.rightPair).homologyπ _ b))
  rw [← hw] at ed ⊢
  let f := unionComparison ℚ T
  have he : (sumCochains ℚ T).homologyπ n (cyclesMap f n w) = (sumCochains ℚ T).homologyπ n d :=
    (congrArg (fun g => g w) (homologyπ_naturality f n)).symm.trans ed
  have hf : sumCocycleValue ℚ T (p+q) (cyclesMap f n w) = relativeCocycleValue ℚ T.unionPair (p+q) w := by
    unfold sumCocycleValue relativeCocycleValue
    rw [show (sumCochains ℚ T).iCycles n (cyclesMap f n w) = f.f n
        ((relativeCochains ℚ ℚ T.unionPair).iCycles n w) from congrArg (fun g => g w) (cyclesMap_i f n)]
    exact congrArg (fun g => ordinaryCochainsEquiv ℚ ℚ T.space (p+q)
      (g.f n ((relativeCochains ℚ ℚ T.unionPair).iCycles n w))) (comparison_absolute ℚ T)
  have ha := rep_cap (firstStep T V) M r p j a c (split_first T V j c hc)
    (push (assoc T V) j x) (rep_change _ j c x hx)
  have hb := rep_cap (secondStep T V) M s q (j-p) b _ (split_second T V p j a c hc) _ ha
  rw [← iteratedCap] at hb
  obtain ⟨y,hy,ey⟩ := rep_cast _ hb
  refine HEq.trans (heq_of_eq (same_class T V (p+q) j _ _ he c hc _ y ?_ ?_)) ey
  · rw [hf]
    exact rep_cap (whole T V) M u (p+q) j w c (split_whole T V j c hc) x hx
  · rw [hd]; exact hy

end Three

set_option maxHeartbeats 400000
namespace Intersection
open Three
variable (D : Data) (G : Set D.space) (L : Window (both D G))

abbrev T : Data := ⟨TopCat.of L.U,Subtype.val ⁻¹' D.leftᶜ,Subtype.val ⁻¹' Gᶜ⟩
abbrev V : Set (T D G L).space := Subtype.val ⁻¹' L.V

def ambient : (T D G L).Map (complements D G) :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ x => x,fun _ x => x⟩

def compare : (localData L).Map (whole (T D G L) (V D G L)) :=
  ⟨𝟙 _,fun _ h => not_not.mp h,fun _ h => h⟩

def W (hg : IsClosed G) (ho : IsOpen L.U) : Window D where
  U := L.U ∪ Gᶜ
  V := L.V
  inside := by
    rw [(ho.union hg.isOpen_compl).interior_eq]
    intro x hx
    by_cases h : x ∈ G
    · exact Or.inl (interior_subset (L.inside (fun a => a.elim (fun b => b hx) (fun b => b h))))
    · exact Or.inr h
  boundary := L.boundary
  opened := L.opened

def Z : Window (onF D G) where
  U := Subtype.val ⁻¹' L.U
  V := Subtype.val ⁻¹' L.V
  inside := fun x hx => (preimage_interior_subset_interior_preimage continuous_subtype_val)
    (L.inside (fun a => a.elim (fun b => b x.property) (fun b => b hx)))
  boundary := fun _ h => L.boundary h
  opened := L.opened.preimage continuous_subtype_val

def intoN : (localData (Z D G L)).Map (secondStep (T D G L) (V D G L)) :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ h => h,fun _ h => h⟩

variable (hg : IsClosed G) (ho : IsOpen L.U)

abbrev Y : Data := ⟨TopCat.of (W D G L hg ho).U,Subtype.val ⁻¹' D.leftᶜ,
  Subtype.val ⁻¹' (Gᶜ ∪ L.V)⟩

def fromN : (firstStep (T D G L) (V D G L)).Map (Y D G L hg ho) :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val,Or.inl x.property⟩,continuous_subtype_val.subtype_mk _⟩,
    fun _ h => h,fun _ h => h⟩

def grow : (localData (W D G L hg ho)).Map (Y D G L hg ho) :=
  ⟨𝟙 _,fun _ h => h,fun _ h => Or.inr h⟩

def cut : Excision.Data where
  pair := (Y D G L hg ho).rightPair
  removed := (Subtype.val ⁻¹' L.U)ᶜ
  subset := fun x hx => Or.inl (x.property.resolve_left hx)
  closure_subset := by
    rw [((ho.preimage continuous_subtype_val).isClosed_compl).closure_eq,
      (show IsOpen (Y D G L hg ho).rightPair.subspace from
        (hg.isOpen_compl.union L.opened).preimage continuous_subtype_val).interior_eq]
    exact fun x hx => Or.inl (x.property.resolve_left hx)

def cutIso : (firstStep (T D G L) (V D G L)).rightPair ≅ (cut D G L hg ho).excised where
  hom := ⟨TopCat.ofHom ⟨fun x => ⟨⟨x.val,Or.inl x.property⟩,not_not.mpr x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,fun _ h => h⟩
  inv := ⟨TopCat.ofHom ⟨fun x => ⟨x.val.val,not_not.mp x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ h => h⟩
  hom_inv_id := by apply PairMap.ext; rfl
  inv_hom_id := by apply PairMap.ext; rfl

lemma fromN_inj (j : ℤ) : Function.Injective (push (fromN D G L hg ho).rightMap j) := by
  let A := cut D G L hg ho
  have := (excisionThm A).1
  have : IsIso ((relativeHomologyFunctor ℚ ℚ j).map A.inclusion) :=
    inferInstanceAs (IsIso (homologyMap (relativeMap (ordinaryFunctor ℚ ℚ) A.inclusion) j))
  have he : (fromN D G L hg ho).rightMap = (cutIso D G L hg ho).hom ≫ A.inclusion := by
    apply PairMap.ext; rfl
  rw [he]
  unfold push
  rw [Functor.map_comp]
  exact (ConcreteCategory.bijective_of_isIso _).1

def wide : Window D where
  U := (W D G L hg ho).U
  V := Gᶜ ∪ L.V
  inside := (W D G L hg ho).inside
  boundary := fun _ h => Or.inr (L.boundary h)
  opened := hg.isOpen_compl.union L.opened

def widen : large L ⟶ large (wide D G L hg ho) :=
  ⟨𝟙 _,fun _ h => h.elim (fun a => (not_not.mp a).elim Or.inl (fun b => Or.inr (Or.inl b)))
    (fun b => Or.inr (Or.inr b))⟩

def input (l : Good (both D G)) (j : ℤ) (x : H D.rightPair j) :=
  push (compare D G L).unionMap j (liftClass l L j x)

lemma push_lift {A : Data} (ha : Good A) (U : Window A) {B C : Pair.{0}}
    (f : (localData U).unionPair ⟶ B) (g : B ⟶ C) (t : large U ⟶ C)
    (sq : f ≫ g = exc U ≫ t) (j : ℤ) (x : H A.rightPair j) :
    push g j (push f j (liftClass ha U j x)) = push (expand U ≫ t) j x := by
  rw [push_comp,sq,← push_comp,lift_eq,push_comp]

lemma equal_lifts (h : Good D) (l : Good (both D G)) (j : ℤ) (x : H D.rightPair j) :
    push (fromN D G L hg ho).unionMap j
      (push (assoc (T D G L) (V D G L)) j (input D G L l j x)) =
    push (grow D G L hg ho).unionMap j (liftClass h (W D G L hg ho) j x) := by
  let i : Over (W D G L hg ho) (wide D G L hg ho) (ident D) :=
    smaller (fun _ hx => hx) (fun _ hx => Or.inr hx)
  let g := fromN D G L hg ho
  let f := (compare D G L).unionMap ≫ assoc (T D G L) (V D G L) ≫ g.unionMap
  have e : f ≫ exc (wide D G L hg ho) = exc L ≫ widen D G L hg ho := by apply PairMap.ext; rfl
  have e' : (grow D G L hg ho).unionMap ≫ exc (wide D G L hg ho) =
      exc (W D G L hg ho) ≫ i.bigMap := by apply PairMap.ext; rfl
  apply (excBij h (wide D G L hg ho) j).1
  have fin : expand L ≫ widen D G L hg ho = expand (W D G L hg ho) ≫ i.bigMap := by
    apply PairMap.ext; rfl
  have left := push_lift l L f (exc (wide D G L hg ho)) (widen D G L hg ho) e j x
  have right := push_lift h (W D G L hg ho) (grow D G L hg ho).unionMap
    (exc (wide D G L hg ho)) i.bigMap e' j x
  refine Eq.trans ?_ (left.trans ((congrArg (fun m => push m j x) fin).trans right.symm))
  exact congrArg (fun y => push (exc (wide D G L hg ho)) j y)
    ((push_comp (assoc (T D G L) (V D G L)) g.unionMap j (input D G L l j x)).trans
      (push_comp (compare D G L).unionMap (assoc (T D G L) (V D G L) ≫ g.unionMap) j (liftClass l L j x)))

include hg ho in
lemma first_eq (M : Mixed.{0}) (c : Operation) (hc : formula M c)
    (h : Good D) (k : Good (onF D G)) (l : Good (both D G))
    (r : Excisive (firstStep (T D G L) (V D G L))) (p : ℕ) (j : ℤ)
    (a : HC (co D) p) (x : H D.rightPair j) :
    M.cap _ r p j (pull (ambient D G L).leftMap p a)
        (push (assoc (T D G L) (V D G L)) j (input D G L l j x)) =
      push (intoN D G L).unionMap (j-p)
        (liftClass k (Z D G L) (j-p) (c D h p j a x)) := by
  let W₁ := W D G L hg ho
  let W₂ := Z D G L
  let f := fromN D G L hg ho
  let g := grow D G L hg ho
  let i := intoN D G L
  let y := Y D G L hg ho
  have ey : Excisive y := openComparisonThm _ ⟨h.2.2.1.isOpen_compl.preimage continuous_subtype_val,
    (hg.isOpen_compl.union L.opened).preimage continuous_subtype_val⟩
  let b : y.leftPair ⟶ co D := ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩
  let t : large W₂ ⟶ y.rightPair :=
    ⟨(inc W₁).map,fun _ h => h⟩
  have e₁ : (ambient D G L).leftMap = f.leftMap ≫ b := by apply PairMap.ext; rfl
  have e₂ : i.unionMap ≫ f.rightMap = exc W₂ ≫ t := by apply PairMap.ext; rfl
  have e₃ : expand W₂ ≫ t = inc W₁ ≫ g.rightMap := by apply PairMap.ext; rfl
  apply fromN_inj D G L hg ho
  rw [e₁,← pull_comp,M.natural r ey f,equal_lifts D G L hg ho h l]
  rw [push_comp,e₂,← push_comp,lift_eq,push_comp,e₃,← push_comp,fromFormula hc]
  exact (M.natural (openLocal h W₁) ey g p j (pull b p a) (liftClass h W₁ j x)).symm.trans
    (by rw [pull_comp]; rfl)

lemma left_eq (M : Mixed.{0}) (c : Operation) (hc : formula M c)
    (C : RelativeCup.{0}) (l : Good (both D G)) (e : Excisive (complements D G))
    (t : Excisive (T D G L)) (u : Excisive (whole (T D G L) (V D G L)))
    (p q : ℕ) (j : ℤ) (a : HC (co D) p) (b : HC (co (other D G)) q) (x : H D.rightPair j) :
    push (inc L) (j-((p+q : ℕ) : ℤ)) (c (both D G) l (p+q) j
        (pull (toBoth D G) (p+q) (C.cup (complements D G) e p q a b)) x) =
      M.cap _ u (p+q) j (C.cup _ t p q (pull (ambient D G L).leftMap p a)
        (pull (ambient D G L).rightMap q b)) (input D G L l j x) := by
  let f := compare D G L
  let g := ambient D G L
  have sq : restrict L ≫ toBoth D G = f.leftMap ≫ g.unionMap := by apply PairMap.ext; rfl
  have idr : f.rightMap = 𝟙 (localData L).rightPair := by apply PairMap.ext; rfl
  rw [fromFormula hc]
  change M.cap _ (openLocal l L) _ _ (pull (restrict L) _ (pull _ _ _)) (liftClass l L j x) = _
  rw [pull_comp,sq,← pull_comp,C.natural t e g]
  have he := M.natural (openLocal l L) u f (p+q) j
    (C.cup _ t p q (pull g.leftMap p a) (pull g.rightMap q b)) (liftClass l L j x)
  erw [idr] at he
  unfold push at he
  rw [CategoryTheory.Functor.map_id] at he
  exact he

lemma right_eq (M : Mixed.{0}) (c : Operation) (hc : formula M c)
    (k : Good (onF D G)) (s : Excisive (secondStep (T D G L) (V D G L)))
    (q : ℕ) (j : ℤ) (b : HC (co (other D G)) q) (x : H (out D) j) :
    push (inc L) (j-q) (push (flatten D G) (j-q)
      (c (onF D G) k q j (pull (toOther D G) q b) x)) =
      M.cap _ s q j (pull (ambient D G L).rightMap q b)
        (push (intoN D G L).unionMap j (liftClass k (Z D G L) j x)) := by
  let f := intoN D G L
  have e : flatten D G ≫ inc L = inc (Z D G L) ≫ f.rightMap := by apply PairMap.ext; rfl
  have d : restrict (Z D G L) ≫ toOther D G = f.leftMap ≫ (ambient D G L).rightMap := by
    apply PairMap.ext; rfl
  rw [push_comp,e,← push_comp,fromFormula hc]
  change push _ _ (M.cap _ (openLocal k (Z D G L)) q j (pull (restrict (Z D G L)) q
    (pull (toOther D G) q b)) _) = _
  rw [pull_comp,d,← pull_comp,M.natural _ s f]
  rfl

end Intersection

lemma Shrink.detect (S : Shrink D) {i j : ℤ} (eq : i = j) {x : H (out D) i} {y : H (out D) j}
    (h : HEq (push (inc S.W) i x) (push (inc S.W) j y)) : HEq x y := by
  subst j
  exact heq_of_eq (S.injective i (eq_of_heq h))

open Intersection Three in
theorem iterate_of_formula {M : Mixed.{0}} {c : Operation} (hc : formula M c) : iterate c := by
  intro C D G hg h k l
  refine ⟨openComparisonThm _ ⟨h.2.2.1.isOpen_compl,hg.isOpen_compl⟩,?_⟩
  intro e p q j a b x
  obtain ⟨S⟩ := shrink_exists l
  let L := S.W
  let A := T D G L
  let B := V D G L
  have ha : A.IsOpen := ⟨h.2.2.1.isOpen_compl.preimage continuous_subtype_val,
    hg.isOpen_compl.preimage continuous_subtype_val⟩
  have hb : IsOpen B := L.opened.preimage continuous_subtype_val
  have t := openComparisonThm A ha
  have u := openComparisonThm (whole A B) ⟨ha.1.union ha.2,hb⟩
  have r := openComparisonThm (firstStep A B) ⟨ha.1,ha.2.union hb⟩
  have s := openComparisonThm (secondStep A B) ⟨ha.2,hb⟩
  apply S.detect (by omega)
  rw [left_eq D G L M c hc C l e t u,right_eq D G L M c hc k s]
  have he := mixed_iterate A B ha hb M C t u r s p q j
    (pull (ambient D G L).leftMap p a) (pull (ambient D G L).rightMap q b) (input D G L l j x)
  rw [first_eq D G L hg S.opened M c hc h k l r] at he
  exact he


abbrev emptyRight (P : Pair.{0}) : Data := ⟨P.space,P.subspace,∅⟩

open Three in
lemma mixed_relative (M : Mixed.{0}) (A : CapProducts.PairProducts.{0,0} ℚ) (P : Pair.{0})
    (e : Excisive (emptyRight P)) (p : ℕ) (j : ℤ) (a : HC P p) (x : H P j) :
    M.cap _ e p j a (push (enlarge (Set.subset_union_left : P.subspace ⊆ P.subspace ∪ ∅)) j x) =
      homologyMap (pr ⟨P.space,∅⟩) (j-p) (A.relative P p j (a ⊗ₜ[ℚ] x)) := by
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains ℚ ℚ P).homologyπ (p : ℤ))).mp inferInstance a
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinary ℚ ℚ P).homologyπ j)).mp inferInstance x
  obtain ⟨c,hc⟩ := projection_surjective ℚ P j ((ordinary ℚ ℚ P).iCycles _ z)
  have hs : Split (emptyRight P) j c := by
    apply Submodule.mem_sup_left
    apply (projection_kernel ℚ P (j-1) _).mp
    refine (congrArg (fun g => g c) ((pr P).comm j (j-1)).symm).trans ?_
    rw [ModuleCat.comp_apply,hc,chain_cycle_closed]
  have hx : Rep P j c ((ordinary ℚ ℚ P).homologyπ j z) := ⟨z,hc.symm,rfl⟩
  obtain ⟨w,hw,ew⟩ := rep_cap (emptyRight P) M e p j a c hs _
    (rep_change (Set.subset_union_left : P.subspace ⊆ P.subspace ∪ ∅) j c _ hx)
  obtain ⟨v,hv,ev⟩ := A.relative_represents P p j a z c hc
  let f := pr ⟨P.space,∅⟩
  rw [ev,← ew]
  refine Eq.trans ?_ (congrArg (fun g => g v) (homologyπ_naturality f (j-p))).symm
  apply congrArg (fun y => (ordinary ℚ ℚ (emptyRight P).rightPair).homologyπ _ y)
  apply cycles_injective
  refine hw.trans (Eq.trans ?_ (cycle_lift f (j-p) v).symm)
  exact congrArg (fun y => f.f (j-p) y) hv.symm

theorem disk_of_formula {M : Mixed.{0}} {c : Operation} (hc : formula M c) : disk c := by
  intro D h hd A p j a x i f
  have := h.1
  have := h.2.1
  obtain ⟨U,V,hu,hv,hf,hb,hd'⟩ := normal_separation h.2.2.1 h.2.2.2.1 hd
  let W : Window D := ⟨U,V,by rw [hu.interior_eq]; exact hf,hb,hv⟩
  let T := emptyRight (co D)
  have e : Excisive T := openComparisonThm _ ⟨h.2.2.1.isOpen_compl,isOpen_empty⟩
  let g : (localData W).Map T :=
    ⟨(restrict W).map,fun _ a => a,fun z hz => (Set.disjoint_left.mp hd' z.property hz).elim⟩
  let r : large W ⟶ T.unionPair :=
    ⟨𝟙 _,fun _ h => Or.inl (h.elim id (fun b y => Set.disjoint_left.mp hd' (hf y) b))⟩
  let d := enlarge (Set.subset_union_left : D.leftᶜ ⊆ D.leftᶜ ∪ ∅)
  have e₁ : i = inc W ≫ g.rightMap := by apply PairMap.ext; rfl
  have e₂ : g.unionMap = exc W ≫ r := by apply PairMap.ext; rfl
  have e₃ : expand W ≫ r = f ≫ d := by apply PairMap.ext; rfl
  rw [e₁,← push_comp,fromFormula hc]
  change push g.rightMap _ (M.cap _ (openLocal h W) p j (pull g.leftMap p a)
    (liftClass h W j x)) = _
  rw [M.natural _ e,e₂,← push_comp,lift_eq,push_comp,e₃,← push_comp]
  exact mixed_relative M A (co D) e p j a (push f j x)

theorem constructionThm : construction := by
  refine ⟨mixedProductsThm,fun M => ?_⟩
  have hc := supported_formula M
  exact ⟨supported M,⟨hc,natural_of_formula hc,forget_of_formula hc,iterate_of_formula hc,
    chart_of_formula hc,disk_of_formula hc⟩,fun _ hd => formula_unique hd.1 hc⟩

end GeoVolumeTwo.Betti.Cap
