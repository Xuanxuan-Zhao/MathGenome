import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLocalEZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.EZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalSmall
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory Opposite Classical
open scoped TensorProduct Simplicial
open JointTopology.LocalSystems
open P202Specs.SingularChains (Simplex face simplexEquiv chainMap)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.AlexanderWhitney P202Specs.ShuffleModel
open Top03Specs.LocalSingular (realize initial straightPath vertex postcompose)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.BLocalEZ
universe u v w
variable {R : Type u} [CommRing R] {X X' Y Y' : TopCat.{w}} {n m k j : ℕ}
open private domainContractible from MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSingularComplexes
variable (L : System.{u,v} R X) (A : Set Y)

lemma build : Nonempty Data.{w} := by
  obtain ⟨h,l,_⟩ := EZ.naturalHomotopies.{0,w} ℤ
  exact ⟨{
    dp := fun n => ⟨fun U V => P202Specs.SingularChains.boundary ℤ ℤ (productSpace U V) n,
      fun f g z => ConcreteCategory.congr_hom (P202.SingularChains.chainMap_boundary ℤ ℤ
        (productMap f g) n) z⟩
    dt := fun n => ⟨fun U V => totalBoundary ℤ U V n,
      fun f g z => LinearMap.congr_fun (P202.AlexanderWhitney.totalMap_boundary ℤ f g n) z⟩
    a := fun n => ⟨fun U V => aw ℤ U V n,
      fun f g z => LinearMap.congr_fun (P202.AlexanderWhitney.naturality ℤ f g n).symm z⟩
    b := fun n => ⟨fun U V => shuffle ℤ U V n,
      fun f g z => LinearMap.congr_fun (P202.ShuffleModel.naturality ℤ f g n).symm z⟩
    h := h
    l := l
    hp := fun n => ⟨fun U V => h.hom U V n,
      fun f g z => LinearMap.congr_fun (h.naturality f g n).symm z⟩
    ht := fun n => ⟨fun U V => l.hom U V n,
      fun f g z => LinearMap.congr_fun (l.naturality f g n).symm z⟩
    dp_eq := by intros; rfl
    dt_eq := by intros; rfl
    a_eq := by intros; rfl
    b_eq := by intros; rfl
    hp_eq := by intros; rfl
    ht_eq := by intros; rfl }⟩

lemma sec_ext {B : Model.{w}} {c d : Sec L A B}
    (h : ∀ k s z, c.val k s z = d.val k s z) : c = d :=
  Subtype.ext (funext fun k => funext fun s => LinearMap.ext (h k s))

lemma identities (e : Data.{w}) : laws L A e := by
  refine ⟨?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    intros
    apply sec_ext
    intro k s z
    simp only [dual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      Submodule.coe_add, Submodule.coe_sub, Submodule.coe_zero, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      e.dp_eq, e.dt_eq, e.a_eq, e.b_eq, e.hp_eq, e.ht_eq]
  · rename_i n c
    exact (congrArg (c.val k s) (LinearMap.congr_fun (P202.AlexanderWhitney.totalBoundary_squared ℤ (D k) Y n) z)).trans (map_zero _)
  · rename_i n c
    exact congrArg (c.val k s) (LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity ℤ _ _ n).symm z)
  · rename_i n c
    exact congrArg (c.val k s) (LinearMap.congr_fun (P202.ShuffleBoundary.chain_identity ℤ _ _ n).symm z)
  · rename_i c
    rw [← map_sub]; exact congrArg (c.val k s) (LinearMap.congr_fun (e.h.zero _ _) z)
  · rename_i n c
    rw [← map_sub, ← map_add]; exact congrArg (c.val k s) (LinearMap.congr_fun (e.h.succ _ _ n) z)
  · rename_i c
    rw [← map_sub]; exact congrArg (c.val k s) (LinearMap.congr_fun (e.l.zero _ _) z)
  · rename_i n c
    rw [← map_sub, ← map_add]; exact congrArg (c.val k s) (LinearMap.congr_fun (e.l.succ _ _ n) z)

def down (r : Simplex (D.{w} k) j) : Simplex (LocalSmall.D k) j :=
  (simplexEquiv _ _).symm ⟨fun x => (realize r x).down,
    continuous_uliftDown.comp (realize r).continuous⟩

lemma back (s : Simplex X k) (r : Simplex (D.{w} k) j) (t : Simplex (D.{w} j) m)
    (a : Fiber L (sub s (sub r t))) :
    (tr L s (sub r t)).symm a = (tr L s r).symm ((tr L (sub s r) t).symm a) :=
  LocalSmall.tr_back L s (down r) (down t) a

lemma unit (s : Simplex X k) (a : Fiber L s) : (tr L s (unitS k)).symm a = a :=
  (LinearEquiv.symm_apply_eq _).mpr (LocalSmall.tr_unit L s a).symm

abbrev basisT (X Y : TopCat.{w}) (p q : ℕ) :=
  (Finsupp.basisSingleOne : Module.Basis (Simplex X p) ℤ (Simplex X p →₀ ℤ)).tensorProduct
    (Finsupp.basisSingleOne : Module.Basis (Simplex Y q) ℤ (Simplex Y q →₀ ℤ))

lemma extT {G : Type*} [AddCommGroup G] {a b : Total ℤ X Y n →ₗ[ℤ] G}
    (h : ∀ i s t, a (gen i s t) = b (gen i s t)) : a = b := by
  apply LinearMap.pi_ext
  intro i z
  have e : a.comp (LinearMap.single ℤ (fun i : Diagonal n => Summand ℤ X Y i.val.1 i.val.2) i) =
      b.comp (LinearMap.single ℤ (fun i : Diagonal n => Summand ℤ X Y i.val.1 i.val.2) i) := by
    apply (basisT X Y i.val.1 i.val.2).ext
    rintro ⟨s,t⟩
    simp only [basisT, Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne,
      LinearMap.comp_apply, LinearMap.single_apply]
    exact h i s t
  exact LinearMap.congr_fun e z

lemma mapT (f : X ⟶ X') (g : Y ⟶ Y') (i : Diagonal n) (s : Simplex X i.val.1)
    (t : Simplex Y i.val.2) :
    (T n).map f g (gen i s t) = gen i (postcompose f s) (postcompose g t) :=
  P202.EZTensorHomotopy.totalMap_generator ℤ f g i s t

def formT (a : Values L Y n) (s : Simplex X k) : Total ℤ (D.{w} k) Y n →ₗ[ℤ] Fiber L s :=
  LinearMap.lsum ℤ (fun i : Diagonal n => Summand ℤ (D k) Y i.val.1 i.val.2) ℤ fun i =>
    (basisT (D k) Y i.val.1 i.val.2).constr ℤ fun z =>
      (tr L s z.1).symm (a i (sub s z.1) z.2)

lemma formT_gen (a : Values L Y n) (s : Simplex X k) (i : Diagonal n)
    (r : Simplex (D.{w} k) i.val.1) (t : Simplex Y i.val.2) :
    formT L a s (gen i r t) = (tr L s r).symm (a i (sub s r) t) := by
  unfold formT gen
  rw [LinearMap.lsum_piSingle]
  have e := (basisT (D.{w} k) Y i.val.1 i.val.2).constr_basis ℤ
    (fun z => (tr L s z.1).symm (a i (sub s z.1) z.2)) (r,t)
  simp only [basisT, Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne] at e
  exact e

abbrev inc (A : Set Y) := P202Specs.EilenbergZilber.subspaceInclusion Y A
def liftS (t : Simplex Y n) (ht : inside ⟨Y,A⟩ t) : Simplex (TopCat.of A) n :=
  (simplexEquiv _ _).symm ⟨fun x => ⟨realize t x, ht x⟩, (realize t).continuous.subtype_mk _⟩

def makeT (a : Values L Y n) (ha : relT L A a) : Sec L A (T n) :=
  ⟨fun _ s => formT L a s, by
    constructor
    · intro k s j r z
      let d := (tr L s r).symm.toLinearMap.restrictScalars ℤ
      suffices (formT L a s).comp ((T n).map (plot r) (𝟙 Y)).hom =
          d.comp (formT L a (sub s r)) from LinearMap.congr_fun this z
      apply extT
      intro i u t
      change formT L a s ((T n).map (plot r) (𝟙 Y) (gen i u t)) =
        (tr L s r).symm (formT L a (sub s r) (gen i u t))
      rw [mapT, formT_gen, formT_gen]
      exact back L s r u _
    · intro k s z
      suffices (formT L a s).comp ((T n).map (𝟙 _) (inc A)).hom = 0 from
        LinearMap.congr_fun this z
      apply extT
      intro i u t
      change formT L a s ((T n).map (𝟙 _) (inc A) (gen i u t)) = 0
      rw [mapT, formT_gen, ha i _ (postcompose (inc A) t) (fun x => (realize t x).property), map_zero]⟩

lemma eval_makeT (a : Values L Y n) (ha : relT L A a) :
    evalT L A (makeT L A a ha) = a := by
  funext i s t
  change formT L a s (gen i (unitS _) t) = _
  rw [formT_gen]
  exact unit L s (a i s t)

lemma readT (c : Sec L A (T n)) (s : Simplex X k) (i : Diagonal n)
    (r : Simplex (D.{w} k) i.val.1) (t : Simplex Y i.val.2) :
    c.val k s (gen i r t) = (tr L s r).symm (evalT L A c i (sub s r) t) := by
  have h := c.property.1 k s _ r (gen i (unitS _) t)
  rw [mapT] at h
  exact h

lemma injT : Function.Injective (evalT L A (n := n)) := by
  intro a b h
  apply sec_ext
  intro k s
  suffices (a.val k s : Total ℤ (D k) Y n →ₗ[ℤ] Fiber L s) = b.val k s from
    LinearMap.congr_fun this
  apply extT
  intros
  erw [readT, readT, h]

lemma rangeT : Set.range (evalT L A (n := n)) = {a | relT L A a} := by
  ext a
  constructor
  · rintro ⟨c,rfl⟩ i s t ht
    have h := c.property.2 _ s (gen i (unitS _) (liftS A t ht))
    rw [mapT] at h
    exact h
  · exact fun ha => ⟨makeT L A a ha, eval_makeT L A a ha⟩

abbrev pg (s : Simplex X n) (t : Simplex Y n) :=
  Finsupp.single (pairS s t) (1 : ℤ)

lemma extP {G : Type*} [AddCommGroup G]
    {a b : (P n).C X Y →ₗ[ℤ] G}
    (h : ∀ s t, a (pg s t) = b (pg s t)) : a = b := by
  apply (Finsupp.basisSingleOne : Module.Basis (Simplex (productSpace X Y) n) ℤ
    (Simplex (productSpace X Y) n →₀ ℤ)).ext
  intro s
  exact h (postcompose (firstProjection X Y) s) (postcompose (secondProjection X Y) s)

lemma mapP (f : X ⟶ X') (g : Y ⟶ Y') (s : Simplex X n) (t : Simplex Y n) :
    (P n).map f g (pg s t) = pg (postcompose f s) (postcompose g t) :=
  P202.SingularChains.chainMap_single ℤ ℤ (productMap f g) n (pairS s t) 1

def formP (a : Cochain (coeff L Y) n) (s : Simplex X k) :
    (P n).C (D k) Y →ₗ[ℤ] Fiber L s :=
  Finsupp.linearCombination ℤ fun z =>
    let r := postcompose (firstProjection (D k) Y) z
    let t := postcompose (secondProjection (D k) Y) z
    (tr L s r).symm (a (pairS (sub s r) t))

lemma formP_gen (a : Cochain (coeff L Y) n) (s : Simplex X k)
    (r : Simplex (D.{w} k) n) (t : Simplex Y n) :
    formP L a s (pg r t) = (tr L s r).symm (a (pairS (sub s r) t)) := by
  unfold formP pg
  erw [Finsupp.linearCombination_single, one_smul]
  rfl

def makeP (a : Cochain (coeff L Y) n)
    (ha : a ∈ vanishing (prodPair (X := X) A) (coeff L Y) n) : Sec L A (P n) :=
  ⟨fun _ s => formP L a s, by
    constructor
    · intro k s j r z
      let d := (tr L s r).symm.toLinearMap.restrictScalars ℤ
      suffices (formP L a s).comp ((P n).map (plot r) (𝟙 Y)).hom =
          d.comp (formP L a (sub s r)) from LinearMap.congr_fun this z
      apply extP
      intro u t
      change formP L a s ((P n).map (plot r) (𝟙 Y) (pg u t)) =
        (tr L s r).symm (formP L a (sub s r) (pg u t))
      erw [mapP, formP_gen, formP_gen]
      exact back L s r u _
    · intro k s z
      suffices (formP L a s).comp ((P n).map (𝟙 _) (inc A)).hom = 0 from
        LinearMap.congr_fun this z
      apply extP
      intro u t
      change formP L a s ((P n).map (𝟙 _) (inc A) (pg u t)) = 0
      erw [mapP, formP_gen, ha (pairS (sub s u) (postcompose (inc A) t)) (fun x => (realize t x).property), map_zero]⟩

lemma readP (c : Sec L A (P n)) (s : Simplex X k)
    (r : Simplex (D.{w} k) n) (t : Simplex Y n) :
    c.val k s (pg r t) = (tr L s r).symm (evalP L A c (pairS (sub s r) t)) := by
  have h := c.property.1 k s _ r (pg (unitS _) t)
  erw [mapP] at h
  exact h

lemma injP : Function.Injective (evalP L A (n := n)) := by
  intro a b h
  apply sec_ext
  intro k s
  suffices a.val k s = b.val k s from LinearMap.congr_fun this
  apply extP
  intros
  rw [readP, readP, h]

lemma rangeP : Set.range (evalP L A (n := n)) =
    (vanishing (prodPair (X := X) A) (coeff L Y) n : Set _) := by
  ext a
  constructor
  · rintro ⟨c,rfl⟩ s hs
    have h := c.property.2 _ (postcompose (firstProjection X Y) s)
      (pg (unitS _) (liftS A (postcompose (secondProjection X Y) s) hs))
    erw [mapP] at h
    exact h
  · intro ha
    refine ⟨makeP L A a ha, ?_⟩
    funext s
    let u := postcompose (firstProjection X Y) s
    change formP L a u (pg (unitS _) (postcompose (secondProjection X Y) s)) = _
    rw [formP_gen]
    exact unit L u (a s)

lemma dP (e : Data.{w}) (c : Sec L A (P n)) :
    evalP L A (dual L A (e.dp n) c) = coboundary (coeff L Y) n (evalP L A c) := by
  funext z
  let s := postcompose (firstProjection X Y) z
  let t := postcompose (secondProjection X Y) z
  change c.val _ s ((e.dp n).app _ _ (pg (unitS _) t)) = _
  rw [Compare.coboundary_eval, e.dp_eq]
  unfold pg
  erw [P202.SingularChains.boundary_single, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun x : Fiber L s => (-1:ℤ)^i.val • x)
    (readP L A c s (face i (unitS (n+1))) (face i t))

variable {K : System.{u,v} R X'} {A' : Set Y'}
lemma eta_tr (f : X ⟶ X') (η : pullback f K ⟶ L) (s : Simplex X k)
    (r : Simplex (D.{w} k) j) (a : Fiber K (sub (postcompose f s) r)) :
    η.app ⟨vertex s 0⟩ ((tr K (postcompose f s) r).symm a) =
      (tr L s r).symm (η.app ⟨vertex (sub s r) 0⟩ a) := by
  apply (tr L s r).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom (η.naturality (LocalSmall.arrow s (down r)))
    ((tr K (postcompose f s) r).symm a)
  exact h.symm.trans (congrArg (fun x => η.app ⟨vertex (sub s r) 0⟩ x)
    ((tr K (postcompose f s) r).apply_symm_apply a))

def pullSec (f : X ⟶ X') (g : Y ⟶ Y') (hg : Set.MapsTo g A A')
    (η : pullback f K ⟶ L) (B : Model.{w}) (h : Good B) :
    Sec K A' B →ₗ[R] Sec L A B where
  toFun c := ⟨fun k s => ((η.app ⟨vertex s 0⟩).hom.restrictScalars ℤ).comp
    ((c.val k (postcompose f s)).comp (B.map (𝟙 _) g).hom), by
    constructor
    · intro k s j r z
      change η.app ⟨vertex s 0⟩ (c.val k (postcompose f s)
        (B.map (𝟙 _) g (B.map (plot r) (𝟙 Y) z))) = _
      have eq : B.map (𝟙 _) g (B.map (plot r) (𝟙 Y) z) =
          B.map (plot r) (𝟙 Y') (B.map (𝟙 _) g z) :=
        (h _ _ _ _ _).trans (h (𝟙 _) (plot r) g (𝟙 Y') z).symm
      rw [eq, c.property.1]
      exact eta_tr L f η s r _
    · intro k s z
      let g' : TopCat.of A ⟶ TopCat.of A' := TopCat.ofHom
        ⟨fun y => ⟨g y.val, hg y.property⟩, (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
      change η.app ⟨vertex s 0⟩ (c.val k (postcompose f s)
        (B.map (𝟙 _) g (B.map (𝟙 _) (inc A) z))) = 0
      have eq : B.map (𝟙 _) g (B.map (𝟙 _) (inc A) z) =
          B.map (𝟙 _) (inc A') (B.map (𝟙 _) g' z) :=
        (h _ _ _ _ _).trans (h (𝟙 _) (𝟙 _) g' (inc A') z).symm
      rw [eq, c.property.2, map_zero]⟩
  map_add' a b := by
    apply sec_ext
    intro k s z
    let φ : Fiber K (postcompose f s) →ₗ[R] Fiber L s := (η.app ⟨vertex s 0⟩).hom
    exact map_add φ (a.val k (postcompose f s) (B.map (𝟙 _) g z))
      (b.val k (postcompose f s) (B.map (𝟙 _) g z))
  map_smul' r a := by
    apply sec_ext
    intro k s z
    let φ : Fiber K (postcompose f s) →ₗ[R] Fiber L s := (η.app ⟨vertex s 0⟩).hom
    exact map_smul φ r (a.val k (postcompose f s) (B.map (𝟙 _) g z))

theorem naturality : naturalType.{u,v,w} := by
  constructor
  · intro n
    constructor
    · intro U U' U'' V V' V'' f f' g g' z
      exact ConcreteCategory.congr_hom (congrArg (fun a => a.f n)
        (P202.SingularChains.chainMap_comp ℤ ℤ (productMap f g) (productMap f' g'))).symm z
    · intro U U' U'' V V' V'' f f' g g' z
      exact LinearMap.congr_fun (P202.AlexanderWhitney.totalMap_comp ℤ f f' g g' n).symm z
  intro R _ X X' Y Y' L K A A' f g hg η
  refine ⟨pullSec L A f g hg η, by intros; rfl, ?_⟩
  intro B E h h' o c
  apply sec_ext
  intro k s z
  exact congrArg (fun t => η.app ⟨vertex s 0⟩ (c.val k (postcompose f s) t))
    (o.nat (𝟙 _) g z)

def front (s : Simplex X n) (i : Diagonal n) :=
  interval s 0 i.val.1 (by have := i.property; omega)
def tailS (t : Simplex Y n) (i : Diagonal n) :=
  interval t i.val.1 i.val.2 i.property.le

lemma aw_pg (s : Simplex X n) (t : Simplex Y n) :
    aw ℤ X Y n (pg s t) = ∑ i : Diagonal n, gen i (front s i) (tailS t i) := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · unfold pg gen
    rw [P202.AlexanderWhitney.formula, one_smul, Pi.single_eq_same]
    rfl
  · intro j _ h
    exact Pi.single_eq_of_ne h.symm _
  · simp

lemma cup (e : Data.{w}) : cupLaw L A e := by
  intro p q a b hb
  let i : Diagonal (p+q) := ⟨(p,q),rfl⟩
  have ha : relT L A (cross L p q a b) := by
    intro j s t ht
    by_cases h : j = i
    · subst j
      unfold cross
      rw [Pi.single_eq_same, hb t ht, zero_smul]
    · unfold cross
      rw [Pi.single_eq_of_ne h]
      rfl
  obtain ⟨c,hc⟩ := (show cross L p q a b ∈ Set.range (evalT L A) from
    by rw [rangeT]; exact ha)
  refine ⟨c,hc,?_⟩
  intro z
  let s := postcompose (firstProjection X Y) z
  let t := postcompose (secondProjection X Y) z
  change c.val _ s ((e.a _).app _ _ (pg (unitS _) t)) = _
  rw [e.a_eq]
  erw [aw_pg, map_sum, Finset.sum_eq_single i]
  · erw [readT L A c, hc]
    unfold cross
    rw [Pi.single_eq_same, map_smul]
    rfl
  · intro j _ h
    erw [readT L A c, hc]
    unfold cross
    rw [Pi.single_eq_of_ne h]
    exact map_zero _
  · simp

theorem comparison : result.{u,v,w} := by
  obtain ⟨e⟩ := build.{w}
  refine ⟨e, ?_⟩
  intro R _ X Y L A
  exact ⟨fun _ => ⟨injP L A, rangeP L A, injT L A, rangeT L A, dP L A e⟩,
    identities L A e, cup L A e⟩


/-- Relative integral chains in the quotient presentation. -/
abbrev fiberSub (q : ℕ) := ((chainMap ℤ ℤ (inc A)).f q).hom.range
abbrev fiberChains (q : ℕ) := (Simplex Y q →₀ ℤ) ⧸ fiberSub A q
abbrev homValues (n : ℕ) := (i : Diagonal n) → (s : Simplex X i.val.1) →
  fiberChains A i.val.2 →ₗ[ℤ] Fiber L s
abbrev cls (t : Simplex Y n) : fiberChains A n :=
  (fiberSub A n).mkQ (Finsupp.single t 1)

lemma cls_zero (t : Simplex Y n) (ht : inside ⟨Y,A⟩ t) : cls A t = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨Finsupp.single (liftS A t ht) 1,
    P202.SingularChains.chainMap_single ℤ ℤ (inc A) n (liftS A t ht) 1⟩

def homSection (a : homValues L A n) : Sec L A (T n) :=
  makeT L A (fun i s t => a i s (cls A t)) (by
    intro i s t ht
    exact (congrArg (a i s) (cls_zero A t ht)).trans (map_zero _) )

lemma homSection_eval (a : homValues L A n) :
    evalT L A (homSection L A a) = fun i s t => a i s (cls A t) :=
  eval_makeT L A _ _

def fromHom (n : ℕ) : homValues L A n →ₗ[R] Sec L A (T n) where
  toFun := homSection L A
  map_add' a b := by
    apply injT
    funext i s t
    change evalT L A (homSection L A (a+b)) i s t =
      evalT L A (homSection L A a) i s t + evalT L A (homSection L A b) i s t
    rw [homSection_eval, homSection_eval, homSection_eval]
    rfl
  map_smul' r a := by
    apply injT
    funext i s t
    change evalT L A (homSection L A (r • a)) i s t = r • evalT L A (homSection L A a) i s t
    rw [homSection_eval, homSection_eval]
    rfl

def homIso (n : ℕ) : homValues L A n ≃ₗ[R] Sec L A (T n) :=
  LinearEquiv.ofBijective (fromHom L A n) (by
    constructor
    · intro a b h
      have e := congrArg (evalT L A) (show homSection L A a = homSection L A b from h)
      rw [homSection_eval, homSection_eval] at e
      funext i s
      suffices (a i s).comp (fiberSub A i.val.2).mkQ = (b i s).comp (fiberSub A i.val.2).mkQ by
        exact (fiberSub A i.val.2).quot_hom_ext _ _ (LinearMap.congr_fun this)
      apply (Finsupp.basisSingleOne : Module.Basis (Simplex Y i.val.2) ℤ
        (Simplex Y i.val.2 →₀ ℤ)).ext
      intro t
      exact congrFun (congrFun (congrFun e i) s) t
    · intro c
      have hc : relT L A (evalT L A c) := by
        change evalT L A c ∈ {a | relT L A a}
        rw [← rangeT]
        exact ⟨c,rfl⟩
      let f (i : Diagonal n) (s : Simplex X i.val.1) :=
        Finsupp.linearCombination ℤ (evalT L A c i s)
      have hf (i : Diagonal n) (s : Simplex X i.val.1) :
          fiberSub A i.val.2 ≤ LinearMap.ker (f i s) := by
        have e : (f i s).comp ((chainMap ℤ ℤ (inc A)).f i.val.2).hom = 0 := by
          apply (Finsupp.basisSingleOne : Module.Basis (Simplex (TopCat.of A) i.val.2) ℤ
            (Simplex (TopCat.of A) i.val.2 →₀ ℤ)).ext
          intro t
          change Finsupp.linearCombination ℤ (evalT L A c i s) (((chainMap ℤ ℤ (inc A)).f i.val.2).hom (Finsupp.single t 1)) = 0
          erw [P202.SingularChains.chainMap_single, Finsupp.linearCombination_single, one_smul]
          exact hc i s (postcompose (inc A) t) (fun x => (realize t x).property)
        rintro _ ⟨z,rfl⟩
        exact LinearMap.congr_fun e z
      let a : homValues L A n := fun i s => (fiberSub A _).liftQ (f i s) (hf i s)
      refine ⟨a, injT L A ?_⟩
      change evalT L A (homSection L A a) = _
      rw [homSection_eval]
      funext i s t
      change f i s (Finsupp.single t 1) = _
      rw [show f i s = Finsupp.linearCombination ℤ (evalT L A c i s) from rfl,
        Finsupp.linearCombination_single, one_smul])

/-- Evaluation is linear and intertwines the product differential by dP. -/
def productIso (n : ℕ) : Sec L A (P n) ≃ₗ[R]
    RelativeCochain (prodPair (X := X) A) (coeff L Y) n :=
  LinearEquiv.ofBijective
    (show Sec L A (P n) →ₗ[R] RelativeCochain (prodPair (X := X) A) (coeff L Y) n from
      { toFun := fun c => ⟨evalP L A c, by
          change evalP L A c ∈ (vanishing (prodPair (X := X) A) (coeff L Y) n : Set _)
          rw [← rangeP]
          exact ⟨c,rfl⟩⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }) (by
      constructor
      · intro a b h
        exact injP L A (congrArg Subtype.val h)
      · intro a
        have ha : a.val ∈ Set.range (evalP L A) := by rw [rangeP]; exact a.property
        obtain ⟨b,hb⟩ := ha
        exact ⟨b,Subtype.ext hb⟩)
end JointTopology.BLocalEZ
