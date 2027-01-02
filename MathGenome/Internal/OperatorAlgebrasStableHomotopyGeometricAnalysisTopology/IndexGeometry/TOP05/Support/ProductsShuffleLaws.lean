import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsShuffleLaws
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleChains
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
open CategoryTheory P202Specs.AlexanderWhitney P202Specs.SingularChains
open P202Specs.RelativeSingularChains (Pair projection relativeMap projection_map)
open HomologicalComplex
open scoped TensorProduct
universe u v w t d e g
namespace IndexGeometry.TOP05.ShuffleLaws
open ProductSpec ShuffleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {P Q : Pair.{w}} {A : Type u} {B : Type v} {C : Type t}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {p q n : ℕ}

lemma liftRep (hc : chainCoordinates.{u,w}) (x : H P A p) :
    ∃ z, Rep P A p x z := by
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective ((HC P A).homologyπ (p : ℤ))).mp inferInstance x
  obtain ⟨z,hz⟩ := (hc P A p).1 (hVal P A p a)
  exact ⟨z,a,hz,ha⟩

lemma uniqueRep {x y : H P A p} {z : WithCoeff P.space p A}
    (hx : Rep P A p x z) (hy : Rep P A p y z) : x = y := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact congrArg (hClass P A p) ((ModuleCat.mono_iff_injective ((HC P A).iCycles (p : ℤ))).mp
    inferInstance (ha.symm.trans hb))

lemma scaleRep (r : ℤ) {x : H P A p} {z : WithCoeff P.space p A}
    (hx : Rep P A p x z) : Rep P A p (r • x) (r • z) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨r • a, by rw [map_zsmul,ha,map_zsmul], map_zsmul _ _ _⟩

lemma addNull (hc : chainCoordinates.{u,w}) {x : H P A p} {z : WithCoeff P.space p A}
    (hx : Rep P A p x z) {X : TopCat.{w}} (f : X ⟶ P.space)
    (hf : ∀ x, f x ∈ P.subspace) (w : WithCoeff X p A) :
    Rep P A p x (z + pushChain f A p w) := by
  obtain ⟨a,ha,rfl⟩ := hx
  refine ⟨a,?_,rfl⟩
  rw [map_add,ha,add_eq_left]
  let k : X ⟶ P.sub := TopCat.ofHom ⟨fun x => ⟨f x,hf x⟩, f.hom.continuous.subtype_mk _⟩
  refine ((hc P A p).2.1 _).mpr ⟨pushChain k A p w, ?_⟩
  change pushChain P.inclusion A p (pushChain k A p w) = pushChain (k ≫ P.inclusion) A p w
  unfold pushChain
  rw [P202.SingularChains.chainMap_comp]
  induction w using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

lemma pushRep (f : P ⟶ Q) {x : H P A p} {z : WithCoeff P.space p A}
    (hx : Rep P A p x z) : Rep Q A p (hPush f A p x) (pushChain f.map A p z) := by
  obtain ⟨a,ha,rfl⟩ := hx
  refine ⟨cyclesMap (relPush f A) (p : ℤ) a, ?_,
    (congrArg (fun k => k a) (homologyπ_naturality (relPush f A) (p : ℤ))).symm⟩
  have he : projectChains Q A p (pushChain f.map A p z) =
      ((relPush f A).f (p : ℤ)).hom (projectChains P A p z) := by
    clear ha
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x b =>
      apply congrArg (fun v : (Chains.integralChains Q).X (p : ℤ) => v ⊗ₜ[ℤ] b)
      have h := congrArg (fun k => k.f (p : ℤ)) (projection_map OrdinarySpec.sing f)
      simp only [comp_f] at h
      change ((chainMap ℤ ℤ f.map).f p ≫ (ordinaryNonnegativeIso ℤ ℤ Q.space p).inv ≫
        (projection OrdinarySpec.sing Q).f (p : ℤ)) x =
        ((ordinaryNonnegativeIso ℤ ℤ P.space p).inv ≫
        (projection OrdinarySpec.sing P).f (p : ℤ) ≫ (relativeMap OrdinarySpec.sing f).f (p : ℤ)) x
      rw [h, ← Category.assoc ((ordinaryNonnegativeIso ℤ ℤ P.space p).inv)]
      erw [P202.ThomClass.ordinaryNonnegativeIso_inv_natural, Category.assoc]
  rw [he,ha]
  exact (congrArg (fun k => k a) (cyclesMap_i (relPush f A) (p : ℤ))).symm

lemma prodRep {m : A →ₗ[ℤ] B →ₗ[ℤ] C} {μ : HomologyOp P Q A B C p q}
    (hm : RepresentsShuffle P Q m p q μ) {x : H P A p} {y : H Q B q}
    {z : WithCoeff P.space p A} {w : WithCoeff Q.space q B}
    (hx : Rep P A p x z) (hy : Rep Q B q y w) (h : p+q=n) :
    Rep (boxPair P Q) C n (move _ C h (μ x y)) (shufflePair m h z w) := by
  subst n
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  obtain ⟨c,hc,he⟩ := hm a b z w ha hb
  exact ⟨c,hc.symm,he.symm⟩

lemma subBd (hc : chainCoordinates.{u,w}) {x : H P A (p+1)}
    {z : WithCoeff P.space (p+1) A} (hx : Rep P A (p+1) x z) :
    ∃ w, pushChain P.inclusion A p w = bd P.space A p z := by
  obtain ⟨a,ha,_⟩ := hx
  apply ((hc P A p).2.1 _).mp
  rw [← (hc P A p).2.2,ha]
  exact congrArg (fun f => f a) ((HC P A).iCycles_d ((p+1 : ℕ) : ℤ) (p : ℤ))

lemma pushId {X : TopCat.{w}} (x : WithCoeff X n A) : pushChain (𝟙 X) A n x = x := by
  unfold pushChain
  rw [P202.SingularChains.chainMap_id]
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => rw [map_add,hx,hy]

lemma pushComp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : WithCoeff X n A) :
    pushChain g A n (pushChain f A n x) = pushChain (f ≫ g) A n x := by
  unfold pushChain
  rw [P202.SingularChains.chainMap_comp]
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

lemma onLeft (hn : shuffleNatural.{u,v,w,t}) (P Q : Pair.{w})
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (x : WithCoeff P.sub p A) (y : WithCoeff Q.space q B) :
    pushChain (boxPair P Q).inclusion C n
      (pushChain (leftMap P Q).map C n (shufflePair m h x y)) =
    shufflePair m h (pushChain P.inclusion A p x) y := by
  subst n
  rw [pushComp]
  exact (hn P.inclusion (𝟙 Q.space) A B C m p q x y).trans (by rw [pushId])

lemma onRight (hn : shuffleNatural.{u,v,w,t}) (P Q : Pair.{w})
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (x : WithCoeff P.space p A) (y : WithCoeff Q.sub q B) :
    pushChain (boxPair P Q).inclusion C n
      (pushChain (rightMap P Q).map C n (shufflePair m h x y)) =
    shufflePair m h x (pushChain Q.inclusion B q y) := by
  subst n
  rw [pushComp]
  exact (hn (𝟙 P.space) Q.inclusion A B C m p q x y).trans (by rw [pushId])

lemma connectOf {S : Set P.sub} {x : H P A (p+1)} {y : H ⟨P.sub,S⟩ A p}
    {z : WithCoeff P.space (p+1) A} (hz : Rep P A (p+1) x z)
    (h : ∃ w, Rep ⟨P.sub,S⟩ A p y w ∧ bd P.space A p z = pushChain P.inclusion A p w) :
    Connect P S A p x y := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨z,w,hz,hw,he⟩

theorem boundaries : ShuffleSpec.boundaries.{u,v,w,t} := by
  intro ha hb hc hn hd P Q A B C _ _ _ m p q
  obtain ⟨hp,hr,hl⟩ := hd P.space Q.space A B C m
  constructor
  · intro μ ν hm hv x dx y h
    obtain ⟨z,w,hz,hw,he⟩ := h
    obtain ⟨b,hb'⟩ := liftRep hb y
    refine connectOf (prodRep hm hz hb' (by omega)) ?_
    have h₁ := pushRep (leftMap P Q) (prodRep hv hw hb' rfl)
    cases q with
    | zero =>
      refine ⟨_,h₁,?_⟩
      erw [hr p,he,onLeft hn P Q]
    | succ q =>
      obtain ⟨v,hv'⟩ := subBd hb hb'
      refine ⟨_,addNull hc h₁ (rightMap P Q).map (fun a => a.2.property)
        ((-1 : ℤ)^(p+1) • shufflePair m (by omega : p+1+q=p+(q+1)) z v),?_⟩
      erw [hp p q,he,← hv',map_add,map_zsmul,map_zsmul,onLeft hn P Q,onRight hn P Q]
      rfl
  · intro μ ν hm hv x y dy h
    obtain ⟨z,w,hz,hw,he⟩ := h
    obtain ⟨a,ha'⟩ := liftRep ha x
    refine connectOf (prodRep hm ha' hz rfl) ?_
    have h₂ := scaleRep ((-1 : ℤ)^p) (pushRep (rightMap P Q) (prodRep hv ha' hw rfl))
    cases p with
    | zero =>
      refine ⟨_,h₂,?_⟩
      rw [pow_zero,one_smul,onRight hn P Q,← he]
      exact (show ∀ k (e : 0+q=k), bd (productSpace P.space Q.space) C k
        (shufflePair m (by omega) a z) = shufflePair m e a (bd Q.space B q z) from by
          intro k e; have : k = q := (by omega); cases this; exact hl q a z) _ rfl
    | succ p =>
      obtain ⟨v,hv'⟩ := subBd ha ha'
      refine ⟨_,addNull hc h₂ (leftMap P Q).map (fun b => b.1.property)
        (shufflePair m (by omega : p+(q+1)=p+1+q) v z),?_⟩
      rw [map_add,map_zsmul,onRight hn P Q,onLeft hn P Q,← he, hv',add_comm _ (shufflePair _ _ _ _)]
      exact (show ∀ k (e : p+1+q=k), bd (productSpace P.space Q.space) C k
        (shufflePair m (by omega) a z) = shufflePair m (by omega) (bd P.space A p a) z +
          (-1 : ℤ)^(p+1) • shufflePair m e a (bd Q.space B q z) from by
            intro k e; have : k = p+q+1 := (by omega); cases this; exact hp p q a z) _ rfl

open P202Specs.ShuffleModel

def flipPath (s : LatticePath p q) : LatticePath q p :=
  let c := Fin.cast (show q+p+1=p+q+1 by omega)
  ⟨(⟨fun i => s.vertical (c i),fun _ _ h => s.vertical.monotone h⟩,
    ⟨fun i => s.horizontal (c i),fun _ _ h => s.horizontal.monotone h⟩),
    fun i => (Nat.add_comm _ _).trans (s.rank (c i))⟩

def flipEquiv (p q : ℕ) : LatticePath p q ≃ LatticePath q p :=
  ⟨flipPath,flipPath,fun _ => rfl,fun _ => rfl⟩

lemma rotVal (i : Fin n) (q : ℕ) :
    ((finRotate n ^ q) i).val = (i.val + q) % n := by
  have := i.neZero
  induction q with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ q ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.val_add,ih,Fin.val_one']
    simp [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

lemma flipPerm (s : LatticePath p q) :
    (flipPath s).permutation =
    (finCongr (Nat.add_comm p q)).permCongr ((finRotate (p+q) ^ q) * s.permutation) := by
  ext i
  let j := Fin.cast (Nat.add_comm q p) i
  change ((flipPath s).stepLabel i).val = ((finRotate (p+q) ^ q) (s.stepLabel j)).val
  rw [rotVal]
  have hs := s.step j
  unfold LatticePath.stepLabel
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · erw [dite_eq_right (show ¬ (s.vertical j.succ).val = (s.vertical j.castSucc).val + 1 by rw [hy]; omega),dite_eq_left hx]
    simp only
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.add_comm _ _
  · erw [dite_eq_left hy,dite_eq_right (by rw [hx]; omega)]
    rw [show p + (s.vertical j.castSucc).val + q = (s.vertical j.castSucc).val + (p+q) by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rfl

lemma flipSign (s : LatticePath p q) : (flipPath s).sign = (-1 : ℤ)^(p*q) * s.sign := by
  unfold LatticePath.sign
  rw [flipPerm,Equiv.Perm.sign_permCongr,map_mul,map_pow,sign_finRotate,← pow_mul]
  have h : (-1 : ℤˣ)^((p+q-1)*q) = (-1 : ℤˣ)^(p*q) := by
    cases q with
    | zero => simp
    | succ q =>
      rw [show p+(q+1)-1=p+q by omega,add_mul,pow_add,(Nat.even_mul_succ_self q).neg_one_pow,mul_one]
  rw [h]
  simp

variable {X Y : TopCat.{w}}
def castSimplex (h : p=q) (x : Simplex X p) : Simplex X q := h ▸ x

lemma castSingle (h : p=q) (x : Simplex X p) :
    castChains ℤ h (Finsupp.single x 1) = Finsupp.single (castSimplex h x) 1 := by
  subst q
  rfl

lemma castEval (h : p=q) (x : Simplex X p) (z : StdSimplex q) :
    simplexEquiv X q (castSimplex h x) z =
    simplexEquiv X p x (z.map (Fin.cast (congrArg Nat.succ h.symm))) := by
  subst q
  simp [castSimplex]

lemma swapSimplex (s : LatticePath p q) (x : Simplex X p) (y : Simplex Y q) :
    postSimplex (swapMap X Y) _ (shuffleSimplex s x y) =
      castSimplex (Nat.add_comm q p) (shuffleSimplex (flipPath s) y x) := by
  apply (simplexEquiv _ _).injective
  ext z
  simp only [postSimplex,P202.SingularChains.simplexEquiv_postcomp,ContinuousMap.comp_apply,
    castEval,P202.ShuffleModel.simplex_formula,Convexity.StdSimplex.map_map]
  all_goals rfl

def gen (x : Simplex X p) (a : A) : WithCoeff X p A :=
  Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a

@[elab_as_elim]
lemma genInd {M : WithCoeff X p A → Prop}
    (zero : M 0) (add : ∀ x y, M x → M y → M (x+y))
    (single : ∀ x a, M (gen x a)) (z : WithCoeff X p A) : M z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact add _ _ hx hy
  | tmul x a =>
    induction x using Finsupp.induction with
    | zero => rwa [TensorProduct.zero_tmul]
    | single_add i r f _ _ ih =>
      rw [TensorProduct.add_tmul]
      apply add _ _ _ ih
      rw [show Finsupp.single i r = r • Finsupp.single i (1 : ℤ) by simp,
        TensorProduct.smul_tmul]
      exact single _ _

lemma genProd (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (x : Simplex X p) (a : A) (y : Simplex Y q) (b : B) :
    shufflePair m h (gen x a) (gen y b) =
      ∑ s : LatticePath p q, s.sign • gen (castSimplex h (shuffleSimplex s x y)) (m a b) := by
  change castChains ℤ h (P202.ShuffleModel.shuffleComponent ℤ X Y p q
    (Finsupp.single x 1 ⊗ₜ[ℤ] Finsupp.single y 1)) ⊗ₜ[ℤ] m a b = _
  simp only [P202.ShuffleModel.component_basis,shuffleGenerator,map_sum,map_zsmul,castSingle,
    TensorProduct.sum_tmul,TensorProduct.smul_tmul',gen]

lemma genPush (f : X ⟶ Y) (x : Simplex X p) (a : A) :
    pushChain f A p (gen x a) = gen (postSimplex f p x) a := by
  exact congrArg (fun u : Chains ℤ Y p => u ⊗ₜ[ℤ] a) (P202.SingularChains.chainMap_single ℤ ℤ f p x 1)

lemma swapChain (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (z : WithCoeff X p A) (w : WithCoeff Y q B) :
    pushChain (swapMap X Y) C (p+q) (shufflePair m rfl z w) =
    (-1 : ℤ)^(p*q) • shufflePair m.flip (Nat.add_comm q p) w z := by
  induction z using genInd with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy,smul_add]
  | single x a =>
    induction w using genInd with
    | zero => simp
    | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv,smul_add]
    | single y b =>
      rw [genProd,genProd,map_sum,Finset.smul_sum]
      refine Fintype.sum_equiv (flipEquiv p q) _ _ fun s => ?_
      change _ = _ • ((flipPath s).sign • gen (castSimplex _ (shuffleSimplex (flipPath s) y x)) (m a b))
      rw [map_zsmul,genPush,flipSign,smul_smul,← mul_assoc,← pow_add,← two_mul,(even_two_mul _).neg_one_pow,one_mul]
      exact congrArg (fun u => s.sign • gen u (m a b)) (swapSimplex s x y)

theorem interchange : ShuffleSpec.interchange.{u,v,w,t} := by
  intro ha hb P Q A B C _ _ _ m p q μ ν hm hv x y
  obtain ⟨z,hz⟩ := liftRep ha x
  obtain ⟨w,hw⟩ := liftRep hb y
  apply uniqueRep (pushRep (swap P Q) (prodRep hm hz hw rfl))
  change Rep (boxPair Q P) C (p+q) _ (pushChain (swapMap P.space Q.space) C (p+q) (shufflePair m rfl z w))
  rw [swapChain]
  exact scaleRep _ (prodRep hv hw hz (Nat.add_comm q p))

variable {r : ℕ}

lemma horizOnto (s : LatticePath p q) : Function.Surjective s.horizontal := by
  intro i
  by_cases h : i.val < p
  · obtain ⟨j,hj⟩ := s.permutation.surjective ⟨i.val,by omega⟩
    have he := congrArg Fin.val hj
    change (s.stepLabel j).val = i.val at he
    unfold LatticePath.stepLabel at he
    split at he
    · exact ⟨j.castSucc, Fin.ext he⟩
    · simp only at he
      omega
  · refine ⟨Fin.last _,Fin.ext ?_⟩
    have hs := s.rank (Fin.last _)
    rw [Fin.val_last] at hs
    omega

abbrev L (p q r : ℕ) := LatticePath p q × LatticePath (p+q) r
abbrev R (p q r : ℕ) := LatticePath q r × LatticePath p (q+r)

lemma groupFirst (x : Fin (p+q+r+1) →o Fin (p+1)) (y : Fin (p+q+r+1) →o Fin (q+1))
    (z : Fin (p+q+r+1) →o Fin (r+1))
    (h : ∀ i, (x i).val + (y i).val + (z i).val = i.val) :
    ∃ s : L p q r, ∀ i, s.1.horizontal (s.2.horizontal i) = x i ∧
      s.1.vertical (s.2.horizontal i) = y i ∧ s.2.vertical i = z i := by
  let u : LatticePath (p+q) r :=
    ⟨(⟨fun i => ⟨(x i).val + (y i).val,by omega⟩, fun _ _ he =>
      Nat.add_le_add (x.monotone he) (y.monotone he)⟩,z),h⟩
  choose f hf using horizOnto u
  have sum (i) : (x (f i)).val + (y (f i)).val = i.val := congrArg Fin.val (hf i)
  have mono : Monotone f := by
    intro i j he
    rcases he.eq_or_lt with h'|h'
    · rw [h']
    by_contra! hh
    have := u.horizontal.monotone hh.le
    rw [hf,hf] at this
    exact h'.not_ge this
  refine ⟨(⟨(⟨fun i => x (f i),x.monotone.comp mono⟩,
    ⟨fun i => y (f i),y.monotone.comp mono⟩),sum⟩,u),fun i => ⟨Fin.ext ?_,Fin.ext ?_,rfl⟩⟩
  all_goals
    have he : (x (f (u.horizontal i))).val + (y (f (u.horizontal i))).val =
        (x i).val + (y i).val := sum _
    change _ = _
    rcases le_total i (f (u.horizontal i)) with h'|h' <;>
      have hx := x.monotone h' <;> have hy := y.monotone h' <;>
      simp only [Fin.le_def] at hx hy
  all_goals first | change (x (f (u.horizontal i))).val = (x i).val; omega
                  | change (y (f (u.horizontal i))).val = (y i).val; omega

lemma leftExt (s t : L p q r)
    (h : ∀ i, s.1.horizontal (s.2.horizontal i) = t.1.horizontal (t.2.horizontal i) ∧
      s.1.vertical (s.2.horizontal i) = t.1.vertical (t.2.horizontal i) ∧
      s.2.vertical i = t.2.vertical i) : s = t := by
  have he : s.2.horizontal = t.2.horizontal := by
    ext i
    have h₁ := s.2.rank i
    rw [(h i).2.2] at h₁
    have h₂ := t.2.rank i
    omega
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply DFunLike.ext
      intro j
      obtain ⟨i,rfl⟩ := horizOnto s.2 j
      exact (h i).1.trans (by rw [he])
    · apply DFunLike.ext
      intro j
      obtain ⟨i,rfl⟩ := horizOnto s.2 j
      exact (h i).2.1.trans (by rw [he])
  · exact Subtype.ext (Prod.ext he (DFunLike.ext _ _ fun i => (h i).2.2))

def matchPaths (s : L p q r) (t : R p q r) : Prop :=
  ∀ i : Fin (p+q+r+1),
    let j := Fin.cast (show p+q+r+1=p+(q+r)+1 by omega) i
    s.1.horizontal (s.2.horizontal i) = t.2.horizontal j ∧
    s.1.vertical (s.2.horizontal i) = t.1.horizontal (t.2.vertical j) ∧
    s.2.vertical i = t.1.vertical (t.2.vertical j)

lemma pathRight (s : L p q r) : ∃ t, matchPaths s t := by
  let c : Fin (q+r+p+1) →o Fin (p+q+r+1) :=
    ⟨Fin.cast (by omega), fun _ _ h => h⟩
  obtain ⟨t,ht⟩ := groupFirst ((s.1.vertical.comp s.2.horizontal).comp c) (s.2.vertical.comp c)
    ((s.1.horizontal.comp s.2.horizontal).comp c) (by
      intro i
      change (s.1.vertical (s.2.horizontal (c i))).val + (s.2.vertical (c i)).val + (s.1.horizontal (s.2.horizontal (c i))).val = i.val
      have h₁ := s.1.rank (s.2.horizontal (c i))
      have h₂ := s.2.rank (c i)
      have he : (c i).val = i.val := rfl
      omega)
  refine ⟨(t.1,flipPath t.2),fun i => ?_⟩
  obtain ⟨a,b,d⟩ := ht (Fin.cast (by omega) i)
  exact ⟨d.symm,a.symm,b.symm⟩

lemma pathLeft (t : R p q r) : ∃ s, matchPaths s t := by
  let c : Fin (p+q+r+1) →o Fin (p+(q+r)+1) :=
    ⟨Fin.cast (by omega), fun _ _ h => h⟩
  exact groupFirst (t.2.horizontal.comp c) ((t.1.horizontal.comp t.2.vertical).comp c)
    ((t.1.vertical.comp t.2.vertical).comp c) (by
      intro i
      change (t.2.horizontal (c i)).val + (t.1.horizontal (t.2.vertical (c i))).val + (t.1.vertical (t.2.vertical (c i))).val = i.val
      have h₁ := t.1.rank (t.2.vertical (c i))
      have h₂ := t.2.rank (c i)
      have he : (c i).val = i.val := rfl
      omega)

def tripleEquiv (p q r : ℕ) : L p q r ≃ R p q r where
  toFun s := (pathRight s).choose
  invFun t := (pathLeft t).choose
  left_inv s := by
    apply leftExt
    intro i
    obtain ⟨a,b,c⟩ := (pathRight s).choose_spec i
    obtain ⟨d,e,f⟩ := (pathLeft (pathRight s).choose).choose_spec i
    exact ⟨d.trans a.symm,e.trans b.symm,f.trans c.symm⟩
  right_inv t := by
    let s := (pathLeft t).choose
    let u := (pathRight s).choose
    have h : (u.1,flipPath u.2) = (t.1,flipPath t.2) := by
      apply leftExt
      intro i
      obtain ⟨a,b,c⟩ := (pathLeft t).choose_spec (Fin.cast (by omega) i)
      obtain ⟨d,e,f⟩ := (pathRight s).choose_spec (Fin.cast (by omega) i)
      exact ⟨e.symm.trans b,f.symm.trans c,d.symm.trans a⟩
    exact congrArg (fun v : L q r p => (v.1,flipPath v.2)) h

def expandPerm (s : LatticePath p q) (a : Equiv.Perm (Fin p)) (b : Equiv.Perm (Fin q)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr a b) * s.permutation

lemma expandH (s : LatticePath p q) (a : Equiv.Perm (Fin p)) (b : Equiv.Perm (Fin q))
    (i : Fin (p+q)) (j : Fin p) (h : s.horizontal i.castSucc = j.castSucc)
    (e : s.horizontal i.succ = j.succ) :
    (expandPerm s a b i).val = (a j).val := by
  have he : s.permutation i = Fin.castAdd q j := by
    change s.stepLabel i = _
    unfold LatticePath.stepLabel
    rw [dite_eq_left (by rw [h,e]; rfl)]
    have hh := congrArg Fin.val h
    exact Fin.ext hh
  rw [expandPerm,Equiv.Perm.mul_apply,he]
  change (finSumFinEquiv (Equiv.Perm.sumCongr a b (finSumFinEquiv.symm (Fin.castAdd q j)))).val = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma expandV (s : LatticePath p q) (a : Equiv.Perm (Fin p)) (b : Equiv.Perm (Fin q))
    (i : Fin (p+q)) (j : Fin q) (h : s.vertical i.castSucc = j.castSucc)
    (e : s.vertical i.succ = j.succ) :
    (expandPerm s a b i).val = p + (b j).val := by
  have he : s.permutation i = Fin.natAdd p j := by
    change s.stepLabel i = _
    unfold LatticePath.stepLabel
    rw [dite_eq_right (by
      rcases s.step i with ⟨_,hv⟩|⟨hh,_⟩
      · rw [h,e] at hv; have := congrArg Fin.val hv; simp at this
      · rw [hh]; omega)]
    exact Fin.ext (congrArg (fun k => p + k) (congrArg Fin.val h))
  rw [expandPerm,Equiv.Perm.mul_apply,he]
  change (finSumFinEquiv (Equiv.Perm.sumCongr a b (finSumFinEquiv.symm (Fin.natAdd p j)))).val = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma label (s : LatticePath p q) (i : Fin (p+q)) :
    (s.permutation i).val =
      if s.horizontal i.succ = s.horizontal i.castSucc then p + (s.vertical i.castSucc).val
      else (s.horizontal i.castSucc).val := by
  change (s.stepLabel i).val = _
  unfold LatticePath.stepLabel
  rcases s.step i with ⟨h,_⟩|⟨h,_⟩
  · rw [dite_eq_left h,ite_eq_right (by intro e; rw [e] at h; omega)]
  · rw [dite_eq_right (by rw [h];omega),ite_eq_left h]

lemma leftLabel (s : L p q r) (i : Fin (p+q+r)) :
    (expandPerm s.2 s.1.permutation 1 i).val =
      if s.1.horizontal (s.2.horizontal i.succ) = s.1.horizontal (s.2.horizontal i.castSucc) then
        if s.1.vertical (s.2.horizontal i.succ) = s.1.vertical (s.2.horizontal i.castSucc)
        then p+q+(s.2.vertical i.castSucc).val else p+(s.1.vertical (s.2.horizontal i.castSucc)).val
      else (s.1.horizontal (s.2.horizontal i.castSucc)).val := by
  rcases s.2.step i with ⟨h,_⟩|⟨h,k⟩
  · let j : Fin (p+q) := ⟨(s.2.horizontal i.castSucc).val,by omega⟩
    have he : s.2.horizontal i.succ = j.succ := Fin.ext h
    have hf : s.2.horizontal i.castSucc = j.castSucc := rfl
    rw [expandH _ _ _ i j hf he,label,he,hf]
    split
    · rename_i ha
      rw [ite_eq_right (by
        rcases s.1.step j with ⟨hx,_⟩|⟨_,hy⟩
        · rw [ha] at hx;omega
        · intro e; rw [e] at hy;omega)]
    · rfl
  · let j : Fin r := ⟨(s.2.vertical i.castSucc).val,by omega⟩
    rw [expandV _ _ _ i j rfl (Fin.ext k),h,ite_eq_left rfl,ite_eq_left rfl]
    rfl

lemma rightLabel (t : R p q r) (i : Fin (p+(q+r))) :
    (expandPerm t.2 1 t.1.permutation i).val =
      if t.2.horizontal i.succ = t.2.horizontal i.castSucc then
        if t.1.horizontal (t.2.vertical i.succ) = t.1.horizontal (t.2.vertical i.castSucc)
        then p+q+(t.1.vertical (t.2.vertical i.castSucc)).val
        else p+(t.1.horizontal (t.2.vertical i.castSucc)).val
      else (t.2.horizontal i.castSucc).val := by
  rcases t.2.step i with ⟨h,_⟩|⟨h,k⟩
  · let j : Fin p := ⟨(t.2.horizontal i.castSucc).val,by omega⟩
    rw [expandH _ _ _ i j rfl (Fin.ext h),ite_eq_right (by intro e;rw [e] at h;omega)]
    rfl
  · let j : Fin (q+r) := ⟨(t.2.vertical i.castSucc).val,by omega⟩
    have he : t.2.vertical i.succ = j.succ := Fin.ext k
    have hf : t.2.vertical i.castSucc = j.castSucc := rfl
    rw [expandV _ _ _ i j hf he,label,he,hf,ite_eq_left h]
    split <;> simp [Nat.add_assoc]

lemma tripleSign (s : L p q r) (t : R p q r) (h : matchPaths s t) :
    s.1.sign * s.2.sign = t.1.sign * t.2.sign := by
  have he : (finCongr (Nat.add_assoc p q r)).permCongr
      (expandPerm s.2 s.1.permutation 1) = expandPerm t.2 1 t.1.permutation := by
    ext i
    let j := Fin.cast (Nat.add_assoc p q r).symm i
    change (expandPerm s.2 s.1.permutation 1 j).val = _
    rw [leftLabel,rightLabel]
    obtain ⟨a,b,c⟩ := h j.castSucc
    obtain ⟨d,e,_⟩ := h j.succ
    rw [a,b,c,d,e]
    rfl
  have hs := congrArg Equiv.Perm.sign he
  simp only [expandPerm,Equiv.Perm.sign_permCongr,map_mul,Equiv.Perm.sign_sumCongr,
    map_one,mul_one,one_mul] at hs
  exact congrArg (fun v : ℤˣ => (v : ℤ)) hs

variable {Z : TopCat.{w}}

def reassoc (X Y Z : TopCat.{w}) :
    productSpace (productSpace X Y) Z ⟶ productSpace X (productSpace Y Z) :=
  TopCat.ofHom ⟨fun z => (z.1.1,z.1.2,z.2),by fun_prop⟩

lemma tripleSimplex (s : L p q r) (t : R p q r) (h : matchPaths s t)
    (x : Simplex X p) (y : Simplex Y q) (z : Simplex Z r) :
    postSimplex (reassoc X Y Z) _ (shuffleSimplex s.2 (shuffleSimplex s.1 x y) z) =
      castSimplex (Nat.add_assoc p q r).symm (shuffleSimplex t.2 x (shuffleSimplex t.1 y z)) := by
  apply (simplexEquiv _ _).injective
  ext u
  simp only [postSimplex,P202.SingularChains.simplexEquiv_postcomp,ContinuousMap.comp_apply,
    castEval,P202.ShuffleModel.simplex_formula,Convexity.StdSimplex.map_map]
  apply Prod.ext
  · apply congrArg (simplexEquiv X p x)
    apply congrArg (fun f : Fin (p+q+r+1) → Fin (p+1) => u.map f)
    exact funext fun i => (h i).1
  · apply Prod.ext
    · apply congrArg (simplexEquiv Y q y)
      apply congrArg (fun f : Fin (p+q+r+1) → Fin (q+1) => u.map f)
      exact funext fun i => (h i).2.1
    · apply congrArg (simplexEquiv Z r z)
      apply congrArg (fun f : Fin (p+q+r+1) → Fin (r+1) => u.map f)
      exact funext fun i => (h i).2.2

variable {D : Type d} {E : Type e} {F : Type g}
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

lemma assocChain (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F)
    (hm : ∀ a b c, dc (ab a b) c = ae a (bc b c))
    (u : WithCoeff X p A) (v : WithCoeff Y q B) (w : WithCoeff Z r C) :
    pushChain (reassoc X Y Z) F (p+q+r) (shufflePair dc rfl (shufflePair ab rfl u v) w) =
      shufflePair ae (Nat.add_assoc p q r).symm u (shufflePair bc rfl v w) := by
  induction u using genInd with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | single x a =>
    induction v using genInd with
    | zero => simp
    | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | single y b =>
      induction w using genInd with
      | zero => simp
      | add a b ha hb => simp only [map_add,ha,hb]
      | single z c =>
        simp only [genProd,map_sum,LinearMap.sum_apply,map_zsmul,LinearMap.smul_apply,Finset.smul_sum,smul_smul]
        rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (tripleEquiv p q r) _ _ fun s => ?_
        let t := tripleEquiv p q r s
        have h : matchPaths s t := (pathRight s).choose_spec
        rw [tripleSign s t h,genPush,hm]
        exact congrArg (fun σ => (t.1.sign*t.2.sign) • gen σ (ae a (bc b c)))
          (tripleSimplex s t h x y z)

lemma moveEq {x : H P A p} {y : H P A q} (h : p=q)
    (he : x = move P A h.symm y) : move P A h x = y := by
  subst q
  exact he

theorem associativity : ShuffleSpec.associativity.{u,v,w,t,d,e,g} := by
  intro ha hb hc P Q T A B C D E F _ _ _ _ _ _ ab bc dc ae hm p q r μ ν l k hμ hν hl hk x y z
  obtain ⟨a,ha'⟩ := liftRep ha x
  obtain ⟨b,hb'⟩ := liftRep hb y
  obtain ⟨c,hc'⟩ := liftRep hc z
  apply moveEq
  apply uniqueRep (pushRep (assoc P Q T) (prodRep hl (prodRep hμ ha' hb' rfl) hc' rfl))
  change Rep (boxPair P (boxPair Q T)) F (p+q+r) _
    (pushChain (reassoc P.space Q.space T.space) F (p+q+r)
      (shufflePair dc rfl (shufflePair ab rfl a b) c))
  rw [assocChain ab bc dc ae hm]
  exact prodRep hk ha' (prodRep hν hb' hc' rfl) (Nat.add_assoc p q r).symm


/- The representative description of connecting is total and single-valued,
including with arbitrary (possibly non-flat) coefficient groups. -/
lemma inclInj (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :
    Function.Injective (pushChain P.inclusion A n) := by
  intro x y h
  apply (tensorEquiv ℤ A P.sub n).injective
  apply P202.RelativeSingularChains.inclusion_injective ℤ A P n
  exact (P202.SingularChains.tensorEquiv_natural ℤ A P.inclusion n x).symm.trans
    ((congrArg (tensorEquiv ℤ A P.space n) h).trans
      (P202.SingularChains.tensorEquiv_natural ℤ A P.inclusion n y))

lemma bdSq (z : WithCoeff X (p+2) A) : bd X A p (bd X A (p+1) z) = 0 := by
  apply (tensorEquiv ℤ A X p).injective
  rw [map_zero]
  change tensorEquiv ℤ A X p ((boundary ℤ ℤ X p).rTensor A
    ((boundary ℤ ℤ X (p+1)).rTensor A z)) = _
  rw [P202.SingularChains.tensorEquiv_boundary,P202.SingularChains.tensorEquiv_boundary,
    ← LinearMap.comp_apply,P202.SingularChains.boundary_squared]
  rfl

lemma bdPush (f : X ⟶ Y) (z : WithCoeff X (p+1) A) :
    pushChain f A p (bd X A p z) = bd Y A p (pushChain f A (p+1) z) := by
  have he := (chainMap ℤ ℤ f).comm (p+1) p
  change (((chainMap ℤ ℤ f).f p).hom.rTensor A) ((boundary ℤ ℤ X p).rTensor A z) =
    (boundary ℤ ℤ Y p).rTensor A (((chainMap ℤ ℤ f).f (p+1)).hom.rTensor A z)
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x a => exact congrArg (fun k => k x ⊗ₜ[ℤ] a) he.symm

lemma eqRepIff (hc : chainCoordinates.{u,w}) {x y : H P A n}
    {z w : WithCoeff P.space n A} (hx : Rep P A n x z) (hy : Rep P A n y w) :
    x = y ↔ ∃ v, projectChains P A n (bd P.space A n v) = projectChains P A n (z-w) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [← sub_eq_zero,← map_sub]
  change ((HC P A).sc (n : ℤ)).homologyπ (a-b) = 0 ↔ _
  rw [P202.CupProduct.shortComplex_homologyπ_eq_zero_iff]
  change (∃ v : (HC P A).X ((ComplexShape.down ℤ).prev (n : ℤ)),
    (HC P A).d _ (n : ℤ) v = (HC P A).iCycles _ (a-b)) ↔ _
  rw [(ComplexShape.down ℤ).prev_eq' (by simp :
    (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ) (n : ℤ))]
  change (∃ v, relBd P A n v = hVal P A n (a-b)) ↔ _
  simp only [map_sub,ha,hb,← (hc P A n).2.2]
  exact (hc P A (n+1)).1.exists

lemma cycleRep (hc : chainCoordinates.{u,w}) (w : WithCoeff P.space n A)
    (hw : ∀ k (e : n=k+1), bd P.space A k (e ▸ w) = 0) :
    ∃ y, Rep P A n y w := by
  have h : (HC P A).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ))
      (projectChains P A n w) = 0 := by
    cases n with
    | zero =>
      rw [(ComplexShape.down ℤ).next_eq' (by simp :
        (ComplexShape.down ℤ).Rel ((0 : ℕ) : ℤ) (-1))]
      have hz := ModuleCat.subsingleton_of_isZero
        (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P (-1) (by decide)).1
      suffices ∀ x : (Chains.integralChains P).X (-1) ⊗[ℤ] A, x = 0 from this _
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul z a => rw [show z = 0 from hz.elim _ _,TensorProduct.zero_tmul]
      | add a b ha hb => rw [ha,hb,zero_add]
    | succ k =>
      rw [(ComplexShape.down ℤ).next_eq' (by simp :
        (ComplexShape.down ℤ).Rel ((k+1 : ℕ) : ℤ) (k : ℤ))]
      exact ((hc P A k).2.2 w).trans (by rw [hw k rfl,map_zero])
  let s := (HC P A).sc (n : ℤ)
  let z : s.g.hom.ker := ⟨projectChains P A n w,h⟩
  exact ⟨_,s.moduleCatCyclesIso.inv z,
    (congrArg (fun f => f z) s.moduleCatCyclesIso_inv_iCycles).symm,rfl⟩

theorem connectUnique (hc : chainCoordinates.{u,w}) (P : Pair.{w}) (S : Set P.sub)
    (A : Type u) [AddCommGroup A] (n : ℕ) (x : H P A (n+1)) :
    ∃! y, Connect P S A n x y := by
  obtain ⟨z,hz⟩ := liftRep hc x
  obtain ⟨w,hw⟩ := subBd hc hz
  obtain ⟨y,hy⟩ := cycleRep (P := ⟨P.sub,S⟩) hc w (by
    intro k e
    subst n
    apply inclInj P A k
    rw [map_zero,bdPush,hw,bdSq])
  refine ⟨y,⟨z,w,hz,hy,hw.symm⟩,?_⟩
  rintro y' ⟨z',w',hz',hy',hw'⟩
  obtain ⟨v,hv⟩ := (eqRepIff hc hz' hz).mp rfl
  obtain ⟨u,hu⟩ := ((hc P A (n+1)).2.1 (z'-z-bd P.space A (n+1) v)).mp
    (by rw [map_sub,hv,sub_self])
  apply (eqRepIff hc hy' hy).mpr
  refine ⟨u,congrArg (projectChains _ A n) ?_⟩
  apply inclInj P A n
  rw [bdPush,hu,map_sub,bdSq,sub_zero,map_sub,map_sub,hw,hw']

end IndexGeometry.TOP05.ShuffleLaws
