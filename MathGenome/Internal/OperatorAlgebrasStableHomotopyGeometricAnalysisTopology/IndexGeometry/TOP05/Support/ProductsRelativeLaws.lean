import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsRelativeLaws
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass

noncomputable section
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.AlexanderWhitney
open P202Specs.RelativeSingularChains (Pair projection)
open P202Specs.RelativeCupProduct (TwoSubspaces)
open Top03.Products.Expected (productSubspaces)
universe u v w t
namespace IndexGeometry.TOP05.RelativeLaws
open ProductSpec RelativeSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

variable {X Y : TopCat.{w}} {A : Type u} {B : Type v} {C : Type t}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {p q n : ℕ}

lemma closed (P : Pair.{w}) (a : (RC P A).cycles (n : ℤ)) :
    d (rVal P A n a) = 0 := by
  let e := ordinaryNonnegativeIso ℤ ℤ P.space n
  let f := ordinaryNonnegativeIso ℤ ℤ P.space (n+1)
  let π := projection OrdinarySpec.sing P
  have h : f.inv ≫ (ordinaryComplex ℤ ℤ P.space).d ((n+1 : ℕ) : ℤ) n =
      (complex ℤ ℤ P.space).d (n+1) n ≫ e.inv := by
    rw [← P202.SingularChains.ordinary_boundary ℤ ℤ P.space n, Category.assoc, Category.assoc]
    simp [e, f]
  have hz := congrArg (fun g => g a) ((RC P A).iCycles_d (n : ℤ) ((n+1 : ℕ) : ℤ))
  change (RC P A).d _ _ ((RC P A).iCycles (n : ℤ) a) = 0 at hz
  refine Eq.trans ?_ ((congrArg (relVal P A (n+1)) hz).trans (map_zero _))
  apply LinearMap.ext
  intro z
  apply congrArg (show (Chains.integralChains P).X (n : ℤ) →ₗ[ℤ] A from (RC P A).iCycles _ a)
  change ((complex ℤ ℤ P.space).d (n+1) n ≫ e.inv ≫ π.f (n : ℤ)) z =
    (f.inv ≫ π.f ((n+1 : ℕ) : ℤ) ≫ (Chains.integralChains P).d _ (n : ℤ)) z
  rw [π.comm, ← Category.assoc f.inv]
  erw [h, Category.assoc]

def move (h : p=n) (a : Co X p A) : Co X n A := h ▸ a

lemma move_cup (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (e : n=p+q) (a : Co X p A) (b : Co X q B) :
    move e (cup m e.symm a b) = cup m rfl a b := by subst n; rfl

lemma move_cross (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (e : n=p+q) (a : Co X p A) (b : Co Y q B) :
    move e (cross m e.symm a b) = cross m rfl a b := by subst n; rfl

theorem cupConnecting : RelativeSpec.cupConnecting.{u,v,w,t} := by
  intro law P A B C _ _ _ m p q μ ν hμ hν
  constructor
  · intro a a' b ha
    obtain ⟨z,hz,h⟩ := hμ a' b
    refine ⟨z, ?_, h⟩
    change _ = move (by omega : p+q+1=p+1+q) (d _)
    rw [hz,ha,law,closed]
    have ht := move_cup m (by omega : p+q+1=p+1+q) (d a) (rVal P.rightPair B q b)
    simpa [cup,cross,pull] using ht.symm
  · intro a b b' hb
    obtain ⟨z,hz,h⟩ := hν a b'
    refine ⟨(-1 : ℤ)^p • z, ?_, ?_⟩
    · change _ = ProductSpec.d (cup m rfl (rVal P.leftPair A p a) b)
      rw [map_zsmul,hz,hb,law,closed]
      simp [cup,cross,pull]
      exact (int_smul_eq_zsmul (inferInstance : Module ℤ (Co P.space (p+q+1) C)) _ _).symm
    · rw [map_zsmul,map_zsmul,h]
theorem crossConnecting : RelativeSpec.crossConnecting.{u,v,w,t} := by
  intro law P Q A B C _ _ _ m p q μ ν hμ hν
  constructor
  · intro a a' b ha
    obtain ⟨z,hz,h⟩ := hμ a' b
    refine ⟨z, ?_, h⟩
    change _ = move (by omega : p+q+1=p+1+q) (d _)
    rw [hz,ha,law,closed]
    have ht := move_cross m (by omega : p+q+1=p+1+q) (d a) (rVal Q B q b)
    simpa [cross] using ht.symm
  · intro a b b' hb
    obtain ⟨z,hz,h⟩ := hν a b'
    refine ⟨(-1 : ℤ)^p • z, ?_, ?_⟩
    · change _ = ProductSpec.d (cross m rfl (rVal P A p a) b)
      rw [map_zsmul,hz,hb,law,closed]
      simp [cross]
      exact (int_smul_eq_zsmul (inferInstance : Module ℤ (Co (productSpace P.space Q.space) (p+q+1) C)) _ _).symm
    · rw [map_zsmul,map_zsmul,h]

lemma front_unique {m : A →ₗ[ℤ] B →ₗ[ℤ] C} {c c' : CapFamily X A B C}
    (hc : IsFront m c) (hc' : IsFront m c') : @c = @c' := by
  funext p q n h
  apply LinearMap.ext
  intro a
  apply TensorProduct.ext'
  intro z b
  rw [hc,hc']

theorem capConnecting : RelativeSpec.capConnecting.{u,v,w,t} := by
  intro cap coord P A B C _ _ _ m p q μ hμ
  obtain ⟨e,h⟩ := hμ
  refine ⟨e, ?_⟩
  intro a b z hz c hc
  obtain ⟨c',hc',law⟩ := cap P.space A B C m
  have he := front_unique hc hc'
  subst c'
  obtain ⟨y,hy,hm⟩ := h a b z hz c hc
  let x := rVal P.leftPair A p a
  have hbd : c (q := q) rfl x (bd P.space B (p+q) z) =
      (-1 : ℤ)^p • bd P.space C q (c (q := q+1) rfl x z) := by
    have hl := law p q x z
    rw [show ProductSpec.d x = 0 from closed _ _, map_zero, LinearMap.zero_apply, zero_add] at hl
    exact hl
  rw [hbd,smul_smul,← mul_pow]
  simp only [neg_mul_neg,one_mul,one_pow,one_smul]
  refine ⟨y,c (q := q+1) rfl x z,hm.symm,hy.symm,rfl,?_⟩
  rw [← (coord P.rightPair C q).2.2,← hy]
  exact congrArg (fun f => f y) ((HC P.rightPair C).iCycles_d ((q+1 : ℕ) : ℤ) (q : ℤ))

lemma move_cap (c : CapFamily X A B C) (h : p+q=n) (a : Co X p A)
    (z : WithCoeff X (p+q) B) :
    c (q := q) h a (h ▸ z) = c rfl a z := by subst n; rfl

theorem capCoboundary : RelativeSpec.capCoboundary.{u,v,w,t} := by
  intro cap coord P A B C _ _ _ m p q μ hμ
  obtain ⟨e,h⟩ := hμ
  refine ⟨e, ?_⟩
  intro a a' ha b z hz c hc
  obtain ⟨c',hc',law⟩ := cap P.space A B C m
  have he := front_unique hc hc'
  subst c'
  obtain ⟨y,hy,hm⟩ := h a' b z hz c hc
  rw [ha] at hy
  let z' : WithCoeff P.space (p+q+1) B := (show p+1+q=p+q+1 by omega) ▸ z
  let w := c (q := q+1) rfl a z'
  let K := HC P.rightPair C
  let t := projectChains P.rightPair C (q+1) w
  let u := K.toCycles ((q+1 : ℕ) : ℤ) (q : ℤ) t
  have hu : hVal P.rightPair C q u = projectChains P.rightPair C q (bd P.space C q w) :=
    (congrArg (fun f => f t) (K.toCycles_i ((q+1 : ℕ) : ℤ) (q : ℤ))).trans
      ((coord P.rightPair C q).2.2 w)
  have hv : hClass P.rightPair C q u = 0 :=
    congrArg (fun f => f t) (K.toCycles_comp_homologyπ ((q+1 : ℕ) : ℤ) (q : ℤ))
  refine ⟨y + (-1 : ℤ)^p • u,?_,?_⟩
  · have hl : c (q := q) rfl a (bd P.space B (p+q) z') =
        c (q := q) (by omega) (ProductSpec.d a) z' + (-1 : ℤ)^p • bd P.space C q w :=
      law p q a z'
    unfold z' at hl
    rw [move_cap c (show p+1+q=p+q+1 by omega) (ProductSpec.d a) z] at hl
    rw [hl,map_add,map_add,map_zsmul,map_zsmul,hy,hu]
  · rw [map_add,map_zsmul,hv,hm]
    exact (congrArg (_ + ·) (zsmul_zero _)).trans (add_zero _)

open P202Specs.RelativeCupProduct (sumProjection sumQuotient sumToUnion sumChains)
open CategoryTheory.Limits

/-- Exactness with a primitive vanishing on each member separately. -/
def ExactOn (S : Set (Set X)) (a : Co X n A) : Prop :=
  (n = 0 → a = 0) ∧ ∀ k (e : n = k+1), ∃ b : Co X k A,
    (∀ U ∈ S, pull (Pair.mk X U).inclusion b = 0) ∧ ProductSpec.d b = move e a

lemma sum_exact (coord : sumCoordinates.{w}) (P : TwoSubspaces.{w})
    (a : (SC P A).cycles (n : ℤ)) (ha : sClass P A n a = 0) :
    ExactOn {P.left,P.right} (sVal P A n a) := by
  have h := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    ((SC P A).sc (n : ℤ)) a).mp ha
  change ∃ x : (SC P A).X (((ComplexShape.down ℤ).symm).prev (n : ℤ)),
    (SC P A).d _ (n : ℤ) x = (SC P A).iCycles _ a at h
  constructor
  · intro hn
    subst n
    have hp : (ComplexShape.down ℤ).symm.prev ((0 : ℕ) : ℤ) = -1 :=
      (ComplexShape.down ℤ).symm.prev_eq' (by simp)
    erw [hp] at h
    obtain ⟨x,hx⟩ := h
    have := ModuleCat.subsingleton_of_isZero
      (P202.RelativeCupProduct.sumQuotient_negative ℤ P (-1) (by decide))
    have hx0 : x = 0 := by
      change (show (sumQuotient ℤ P).X (-1) →ₗ[ℤ] A from x) = 0
      ext y
      rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]
    rw [hx0,map_zero] at hx
    unfold sVal
    rw [LinearMap.comp_apply]
    change ((sumCoord P 0).lcomp ℤ A) ((SC P A).iCycles ((0 : ℕ) : ℤ) a) = 0
    rw [← hx,map_zero]
  · intro k e
    subst n
    have hp : (ComplexShape.down ℤ).symm.prev ((k+1 : ℕ) : ℤ) = (k : ℤ) :=
      (ComplexShape.down ℤ).symm.prev_eq' (by simp)
    erw [hp] at h
    obtain ⟨x,hx⟩ := h
    let b : SumCo P k A := x
    refine ⟨b.comp (sumCoord P k),?_,?_⟩
    · intro U hU
      apply LinearMap.ext
      intro z
      have hz : ((chainMap ℤ ℤ (Pair.mk P.space U).inclusion).f k).hom z ∈
          (sumCoord P k).ker := by
        rw [(coord P k).2.1]
        rcases hU with rfl|hU
        · exact le_sup_left (a := ((chainMap ℤ ℤ P.leftPair.inclusion).f k).hom.range) ⟨z,rfl⟩
        · obtain rfl := Set.mem_singleton_iff.mp hU
          exact le_sup_right (b := ((chainMap ℤ ℤ P.rightPair.inclusion).f k).hom.range) ⟨z,rfl⟩
      exact (congrArg b (LinearMap.mem_ker.mp hz)).trans (map_zero b)
    · change _ = (show SumCo P (k+1) A from (SC P A).iCycles _ a).comp (sumCoord P (k+1))
      rw [← hx]
      exact LinearMap.ext fun z => (congrArg b ((coord P k).2.2 z)).symm

lemma restrict_sum (coord : sumCoordinates.{w}) (P : TwoSubspaces.{w})
    (a : (RC P.unionPair A).cycles (n : ℤ)) (b : (SC P A).cycles (n : ℤ))
    (h : toSum P A n (rClass P.unionPair A n a) = sClass P A n b) :
    ExactOn {P.left,P.right} (rVal P.unionPair A n a - sVal P A n b) := by
  let f := (OrdinarySpec.contra A).map (sumToUnion ℤ P).op
  let z := cyclesMap f (n : ℤ) a
  have hz : sClass P A n z = sClass P A n b :=
    (congrArg (fun k => k a) (homologyπ_naturality f (n : ℤ))).symm.trans h
  have he : sVal P A n z = rVal P.unionPair A n a := by
    have hi : (SC P A).iCycles (n : ℤ) z = f.f (n : ℤ) ((RC P.unionPair A).iCycles _ a) :=
      congrArg (fun k => k a) (cyclesMap_i f (n : ℤ))
    apply LinearMap.ext
    intro v
    change (show SumCo P n A from (SC P A).iCycles _ z) (sumCoord P n v) = _
    rw [hi]
    let y := (ordinaryNonnegativeIso ℤ ℤ P.space n).inv v
    apply congrArg (show (Chains.integralChains P.unionPair).X (n : ℤ) →ₗ[ℤ] A from
      (RC P.unionPair A).iCycles _ a)
    change (sumProjection ℤ P ≫ sumToUnion ℤ P).f (n : ℤ) y = _
    rw [sumProjection,sumToUnion,cokernel.π_desc]
    rfl
  rw [← he,← map_sub]
  exact sum_exact coord P _ (by rw [map_sub,hz,sub_self])

lemma cup_difference (coord : sumCoordinates.{w}) (P : TwoSubspaces.{w})
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (μ : CupOp P A B C p q)
    (hμ : RepresentsCup P m p q μ) (a : (RC P.leftPair A).cycles (p : ℤ))
    (b : (RC P.rightPair B).cycles (q : ℤ)) :
    ∃ z : (RC P.unionPair C).cycles ((p+q : ℕ) : ℤ),
      rClass P.unionPair C (p+q) z = μ (rClass P.leftPair A p a) (rClass P.rightPair B q b) ∧
      ExactOn {P.left,P.right} (rVal P.unionPair C (p+q) z -
        cup m rfl (rVal P.leftPair A p a) (rVal P.rightPair B q b)) := by
  obtain ⟨c,hc,h⟩ := hμ a b
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective
    ((RC P.unionPair C).homologyπ ((p+q : ℕ) : ℤ))).mp inferInstance
      (μ (rClass P.leftPair A p a) (rClass P.rightPair B q b))
  refine ⟨z,hz,?_⟩
  rw [← hc]
  exact restrict_sum coord P z c ((congrArg (toSum P C (p+q)) hz).trans h)

lemma cross_difference (coord : sumCoordinates.{w}) (P Q : Pair.{w})
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (μ : CrossOp P Q A B C p q)
    (hμ : RepresentsCross P Q m p q μ) (a : (RC P A).cycles (p : ℤ))
    (b : (RC Q B).cycles (q : ℤ)) :
    ∃ z : (RC (boxPair P Q) C).cycles ((p+q : ℕ) : ℤ),
      rClass (boxPair P Q) C (p+q) z = μ (rClass P A p a) (rClass Q B q b) ∧
      ExactOn {(productSubspaces P Q).left,(productSubspaces P Q).right}
        (rVal (boxPair P Q) C (p+q) z - cross m rfl (rVal P A p a) (rVal Q B q b)) := by
  obtain ⟨c,hc,h⟩ := hμ a b
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective
    ((RC (boxPair P Q) C).homologyπ ((p+q : ℕ) : ℤ))).mp inferInstance
      (μ (rClass P A p a) (rClass Q B q b))
  refine ⟨z,hz,?_⟩
  rw [← hc]
  exact restrict_sum coord (productSubspaces P Q) z c
    ((congrArg (toSum (productSubspaces P Q) C (p+q)) hz).trans h)

variable {S T : Set (Set X)}

lemma ExactOn.sub {a b : Co X n A} (ha : ExactOn S a) (hb : ExactOn S b) :
    ExactOn S (a - b) := by
  constructor
  · intro e; rw [ha.1 e,hb.1 e,sub_zero]
  intro k e
  subst n
  obtain ⟨u,hu,eu⟩ := ha.2 k rfl
  obtain ⟨v,hv,ev⟩ := hb.2 k rfl
  refine ⟨u-v,fun U hU => ?_,?_⟩
  · unfold pull
    rw [LinearMap.sub_comp]
    exact (congrArg₂ (· - ·) (hu U hU) (hv U hU)).trans (sub_zero _)
  change ProductSpec.d u - ProductSpec.d v = a - b
  rw [eu,ev]; rfl

lemma ExactOn.trans {a b c : Co X n A} (ha : ExactOn S (a-b)) (hb : ExactOn S (b-c)) :
    ExactOn S (a-c) := by
  have neg : ExactOn S (0-(b-c)) := ExactOn.sub
    ⟨fun _ => rfl,fun k e => by subst n; exact ⟨0,fun _ _ => by simp [pull],by simp [ProductSpec.d,move]⟩⟩ hb
  rw [show a-c = (a-b)-(0-(b-c)) by abel]
  exact ha.sub neg

lemma restrict_smaller {a : Co X n A} {U V : Set X} (h : U ⊆ V)
    (ha : pull (Pair.mk X V).inclusion a = 0) :
    pull (Pair.mk X U).inclusion a = 0 := by
  let f : (Pair.mk X U).sub ⟶ (Pair.mk X V).sub :=
    TopCat.ofHom ⟨fun x => ⟨x.1,h x.2⟩,by fun_prop⟩
  apply LinearMap.ext
  intro z
  let i := (Pair.mk X V).inclusion
  have eq := congrArg (fun g => g.f n) (P202.SingularChains.chainMap_comp ℤ ℤ f i)
  change a (((chainMap ℤ ℤ (f ≫ i)).f n) z) = 0
  rw [eq]
  exact DFunLike.congr_fun ha ((chainMap ℤ ℤ f).f n z)

lemma ExactOn.refine {a : Co X n A} (ha : ExactOn S a)
    (h : ∀ U ∈ T, ∃ V ∈ S, U ⊆ V) : ExactOn T a := by
  refine ⟨ha.1,fun k e => ?_⟩
  obtain ⟨b,hb,he⟩ := ha.2 k e
  refine ⟨b,fun U hU => ?_,he⟩
  obtain ⟨V,hV,hUV⟩ := h U hU
  exact restrict_smaller hUV (hb V hV)

lemma cup_pull (f : Y ⟶ X) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (a : Co X p A) (b : Co X q B) :
    pull f (cup m h a b) = cup m h (pull f a) (pull f b) := by
  apply LinearMap.ext
  intro z
  let D := P202Specs.CupProduct.chainDiagonal ℤ X n
  change TensorProduct.lift m (TensorProduct.map a b
    ((D.comp ((chainMap ℤ ℤ f).f n).hom z) ⟨(p,q),h⟩)) = _
  unfold D
  rw [← P202.CupProduct.chainDiagonal_natural]
  exact congrArg (TensorProduct.lift m) (DFunLike.congr_fun
    (TensorProduct.map_comp a b ((chainMap ℤ ℤ f).f p).hom ((chainMap ℤ ℤ f).f q).hom).symm
      (P202Specs.CupProduct.chainDiagonal ℤ Y n z ⟨(p,q),h⟩))

lemma exact_zero : ExactOn S (0 : Co X n A) := by
  refine ⟨fun _ => rfl,fun k e => ?_⟩
  subst n
  exact ⟨0,fun _ _ => by simp [pull],by simp [ProductSpec.d,move]⟩

lemma exact_left (law : cupLeibniz.{u,v,w,t}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : Co X p A) (b : Co X q B) (ha : ExactOn S a) (hb : ProductSpec.d b = 0)
    (hs : ∀ U ∈ T, U ∈ S ∨ pull (Pair.mk X U).inclusion b = 0) :
    ExactOn T (cup m rfl a b) := by
  cases p with
  | zero =>
    rw [ha.1 rfl]
    simp only [cup,cross,pull,TensorProduct.map_zero_left,LinearMap.zero_comp,LinearMap.comp_zero]
    exact exact_zero
  | succ p =>
    obtain ⟨x,hx,hd⟩ := ha.2 p rfl
    change ProductSpec.d x = a at hd
    refine ⟨by omega,fun k e => ?_⟩
    obtain rfl : k = p+q := by omega
    refine ⟨cup m rfl x b,fun U hU => ?_,?_⟩
    · rw [cup_pull]
      rcases hs U hU with h|h
      · rw [hx U h]; simp [cup,cross,pull]
      · rw [h]; simp [cup,cross,pull]
    rw [law,hd,hb]
    have eq : move e (cup m rfl a b) = cup m e a b := by
      generalize p + q + 1 = l at e ⊢
      subst l; rfl
    rw [eq]
    simp [cup,cross,pull]

lemma exact_right (law : cupLeibniz.{u,v,w,t}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : Co X p A) (b : Co X q B) (ha : ProductSpec.d a = 0) (hb : ExactOn S b)
    (hs : ∀ U ∈ T, pull (Pair.mk X U).inclusion a = 0 ∨ U ∈ S) :
    ExactOn T (cup m rfl a b) := by
  cases q with
  | zero =>
    rw [hb.1 rfl]
    simp only [cup,cross,pull,TensorProduct.map_zero_right,LinearMap.zero_comp,LinearMap.comp_zero]
    exact exact_zero
  | succ q =>
    obtain ⟨x,hx,hd⟩ := hb.2 q rfl
    change ProductSpec.d x = b at hd
    refine ⟨by omega,fun k e => ?_⟩
    obtain rfl : k = p+q := by omega
    refine ⟨(-1 : ℤ)^p • cup m rfl a x,fun U hU => ?_,?_⟩
    · unfold pull
      rw [LinearMap.smul_comp]
      change (-1 : ℤ)^p • pull _ (cup m rfl a x) = 0
      rw [cup_pull]
      rcases hs U hU with h|h
      · rw [h]; simp [cup,cross,pull]
      · rw [hx U h]; simp [cup,cross,pull]
    change (-1 : ℤ)^p • ProductSpec.d (cup m rfl a x) = cup m rfl a b
    rw [law,hd,ha,smul_add,smul_smul,← mul_pow]
    simp [cup,cross,pull]
    rfl

lemma cup_sub_left (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (a a' : Co X p A) (b : Co X q B) :
    cup m rfl (a-a') b = cup m rfl a b - cup m rfl a' b := by
  rw [eq_sub_iff_add_eq]
  have h (u v : Co X p A) : cup m rfl (u+v) b = cup m rfl u b + cup m rfl v b := by
    simp [cup,cross,pull,TensorProduct.map_add_left,LinearMap.add_comp,LinearMap.comp_add]
  rw [← h,sub_add_cancel]

lemma cup_sub_right (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : Co X p A) (b b' : Co X q B) :
    cup m rfl a (b-b') = cup m rfl a b - cup m rfl a b' := by
  rw [eq_sub_iff_add_eq]
  have h (u v : Co X q B) : cup m rfl a (u+v) = cup m rfl a u + cup m rfl a v := by
    simp [cup,cross,pull,TensorProduct.map_add_right,LinearMap.add_comp,LinearMap.comp_add]
  rw [← h,sub_add_cancel]

lemma vanishing (P : Pair.{w}) (a : (RC P A).cycles (n : ℤ)) :
    pull P.inclusion (rVal P A n a) = 0 := by
  apply LinearMap.ext
  intro x
  let j := P202Specs.RelativeSingularChains.inclusion OrdinarySpec.sing P
  let e := ordinaryNonnegativeIso ℤ ℤ P.space n
  have hr : ((chainMap ℤ ℤ P.inclusion).f n).hom x ∈
      (j.f (n : ℤ) ≫ e.hom).hom.range := by
    rw [P202.RelativeCupProduct.ordinary_inclusion_post_range]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hr
  let f : (Chains.integralChains P).X (n : ℤ) →ₗ[ℤ] A := (RC P A).iCycles _ a
  change f (relCoord P n (((chainMap ℤ ℤ P.inclusion).f n).hom x)) = 0
  rw [← hy]
  change f ((cokernel.π j).f (n : ℤ) (e.inv (e.hom (j.f (n : ℤ) y)))) = 0
  rw [e.hom_inv_id_apply]
  exact (congrArg f (congrArg (fun g => g.f (n : ℤ) y) (cokernel.condition j))).trans (map_zero _)

open P202Specs.RelativeSingularChains (relativeFunctor)

lemma detected (U V W J : Set X) (hJ : U ∪ V ∪ W = J)
    (h : Detects U V W A p) (e : p = q)
    (a : (RC ⟨X,U ∪ V ∪ W⟩ A).cycles (p : ℤ))
    (b : (RC ⟨X,J⟩ A).cycles (q : ℤ))
    (he : ExactOn {U,V,W} (move e (rVal ⟨X,U ∪ V ∪ W⟩ A p a) - rVal ⟨X,J⟩ A q b)) :
    regrade e (rClass ⟨X,U ∪ V ∪ W⟩ A p a) =
      hPull (P := ⟨X,U ∪ V ∪ W⟩) (Q := ⟨X,J⟩)
        ⟨𝟙 X, fun _ hx => hJ ▸ hx⟩ A q (rClass ⟨X,J⟩ A q b) := by
  subst J q
  let P : Pair := ⟨X,U ∪ V ∪ W⟩
  have hp : relPull (𝟙 P) A = 𝟙 _ := by
    change (OrdinarySpec.contra A).map (((relativeFunctor OrdinarySpec.sing).map (𝟙 P)).op) = _
    erw [(relativeFunctor OrdinarySpec.sing).map_id P, op_id, (OrdinarySpec.contra A).map_id]
    rfl
  change rClass P A p a = (homologyMap (relPull (𝟙 P) A) (p : ℤ)).hom (rClass P A p b)
  rw [hp,homologyMap_id]
  change rClass P A p a = rClass P A p b
  apply sub_eq_zero.mp
  rw [← map_sub]
  have ht : ExactOn {U,V,W} (rVal P A p (a-b)) := by rw [map_sub]; exact he
  exact h _ ht.1 ht.2

lemma move_diff (e : p=q) {a b : Co X p A} (h : ExactOn S (a-b)) :
    ExactOn S (move e a - move e b) := by subst q; exact h

lemma shift_cup (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (e : p+q=n) (a : Co X p A) (b : Co X q B) :
    move e (cup m rfl a b) = cup m e a b := by subst n; rfl

lemma reps (P : Pair.{w}) (A : Type u) [AddCommGroup A] (p : ℕ) :
    Function.Surjective (rClass P A p) :=
  (ModuleCat.epi_iff_surjective ((RC P A).homologyπ (p : ℤ))).mp inferInstance

lemma raw_assoc (assoc : cupAssoc.{u,w}) (law : cupLeibniz.{u,u,w,u})
    (X : TopCat.{w}) (U V W : Set X) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F)
    (compat : ∀ a b c, dc (ab a b) c = ae a (bc b c))
    (p q r : ℕ) (x : Co X p A) (y : Co X q B) (z : Co X r C)
    (s : Co X (p+q) D) (t : Co X (q+r) E)
    (f : Co X (p+q+r) F) (g : Co X (p+(q+r)) F)
    (hx : ProductSpec.d x = 0) (hz : ProductSpec.d z = 0)
    (vx : pull (Pair.mk X U).inclusion x = 0) (vz : pull (Pair.mk X W).inclusion z = 0)
    (ed : ExactOn {U,V} (s - cup ab rfl x y)) (ee : ExactOn {V,W} (t - cup bc rfl y z))
    (ef : ExactOn {U ∪ V,W} (f - cup dc rfl s z))
    (eg : ExactOn {U,V ∪ W} (g - cup ae rfl x t)) :
    ExactOn {U,V,W} (move (Nat.add_assoc p q r) f - g) := by
  have hf' := ef.refine (T := {U,V,W}) (by
    intro L hL
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hL
    rcases hL with rfl|rfl|rfl
    · exact ⟨_,Set.mem_insert _ _,Set.subset_union_left⟩
    · exact ⟨_,Set.mem_insert _ _,Set.subset_union_right⟩
    · exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),Set.Subset.rfl⟩)
  have hg' := eg.refine (T := {U,V,W}) (by
    intro L hL
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hL
    rcases hL with rfl|rfl|rfl
    · exact ⟨_,Set.mem_insert _ _,Set.Subset.rfl⟩
    · exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),Set.subset_union_left⟩
    · exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),Set.subset_union_right⟩)
  have left := exact_left law dc _ _ ed hz (T := {U,V,W}) (by
    intro L hL
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hL
    rcases hL with rfl|rfl|rfl
    · exact Or.inl (Set.mem_insert _ _)
    · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact Or.inr vz)
  have right := exact_right law ae _ _ hx ee (T := {U,V,W}) (by
    intro L hL
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hL
    rcases hL with rfl|rfl|rfl
    · exact Or.inl vx
    · exact Or.inr (Set.mem_insert _ _)
    · exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [cup_sub_left] at left
  rw [cup_sub_right] at right
  have L := move_diff (Nat.add_assoc p q r) (hf'.trans left)
  have R := hg'.trans right
  rw [shift_cup,assoc X A B C D E F ab bc dc ae compat] at L
  have H := L.sub R
  rw [sub_sub_sub_cancel_right] at H
  exact H

theorem cupAssociative : RelativeSpec.cupAssociative.{u,w} := by
  intro assoc law coord X U V W A B C D E F _ _ _ _ _ _ ab bc dc ae compat p q r detect
    i j l k hi hj hl hk a b c
  obtain ⟨x,rfl⟩ := reps ⟨X,U⟩ A p a
  obtain ⟨y,rfl⟩ := reps ⟨X,V⟩ B q b
  obtain ⟨z,rfl⟩ := reps ⟨X,W⟩ C r c
  obtain ⟨d',hd,ed⟩ := cup_difference coord _ _ _ hi x y
  obtain ⟨e',he,ee⟩ := cup_difference coord _ _ _ hj y z
  obtain ⟨f,hf,ef⟩ := cup_difference coord _ _ _ hl d' z
  obtain ⟨g,hg,eg⟩ := cup_difference coord _ _ _ hk x e'
  have H := raw_assoc assoc law X U V W A B C D E F ab bc dc ae compat p q r
    _ _ _ _ _ _ _ (closed ⟨X,U⟩ x) (closed ⟨X,W⟩ z) (vanishing _ _) (vanishing _ _) ed ee ef eg
  rw [← hd,← he,← hf,← hg]
  exact detected U V W _ (Set.union_assoc U V W) detect (Nat.add_assoc p q r) f g H

lemma pull_comp {Z : TopCat.{w}} (f : Z ⟶ Y) (g : Y ⟶ X) (a : Co X p A) :
    pull f (pull g a) = pull (f ≫ g) a := by
  unfold pull
  rw [P202.SingularChains.chainMap_comp]; rfl

lemma restrict_pull (f : Y ⟶ X) (U : Set X) (a : Co X p A)
    (ha : pull (Pair.mk X U).inclusion a = 0) :
    pull (Pair.mk Y (f ⁻¹' U)).inclusion (pull f a) = 0 := by
  let g : (Pair.mk Y (f ⁻¹' U)).sub ⟶ (Pair.mk X U).sub :=
    TopCat.ofHom ⟨fun x => ⟨f x.1,x.2⟩,by fun_prop⟩
  rw [pull_comp]
  change pull (g ≫ (Pair.mk X U).inclusion) a = _
  rw [← pull_comp,ha]; rfl

lemma d_pull (f : Y ⟶ X) (a : Co X p A) :
    ProductSpec.d (pull f a) = pull f (ProductSpec.d a) :=
  LinearMap.ext fun z =>
    congrArg (fun g : (complex ℤ ℤ Y).X (p+1) ⟶ (complex ℤ ℤ X).X p => a (g z))
      ((chainMap ℤ ℤ f).comm (p+1) p).symm

lemma pull_diff (f : Y ⟶ X) {U V : Set X} {a b : Co X n A}
    (h : ExactOn {U,V} (a-b)) :
    ExactOn {f ⁻¹' U,f ⁻¹' V} (pull f a - pull f b) := by
  change ExactOn _ (pull f (a-b))
  constructor
  · intro hn; rw [h.1 hn]; rfl
  intro k e
  subst n
  obtain ⟨c,hc,he⟩ := h.2 k rfl
  refine ⟨pull f c,fun L hL => ?_,?_⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hL
    rcases hL with rfl|rfl
    · exact restrict_pull f _ _ (hc _ (Set.mem_insert _ _))
    · exact restrict_pull f _ _ (hc _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [d_pull,he]; rfl

open P202Specs.RelativeSingularChains (relativeMap projection_map)
theorem cup_single {X : TopCat.{w}} {A : Type u} {B : Type v} {C : Type t}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) {p q n : ℕ} (h : p+q=n)
    (a : Co X p A) (b : Co X q B) (s : Simplex X n) :
    cup m h a b (Finsupp.single s 1) =
      m (a (Finsupp.single (interval s 0 p (by omega)) 1))
        (b (Finsupp.single (interval s p q (by omega)) 1)) := by
  change TensorProduct.lift m (TensorProduct.map a b
    (P202Specs.CupProduct.chainDiagonal ℤ X n (Finsupp.single s 1) ⟨(p,q),h⟩)) = _
  rw [P202.CupProduct.chainDiagonal_single, one_smul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul]

lemma pull_single (f : Y ⟶ X) (a : Co X p A) (s : Simplex Y p) :
    pull f a (Finsupp.single s 1) = a (Finsupp.single (postSimplex f p s) 1) := by
  change a (((chainMap ℤ ℤ f).f p).hom (Finsupp.single s 1)) = _
  rw [P202.SingularChains.chainMap_single]
  rfl

lemma cross_cup (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n) (a : Co X p A) (b : Co Y q B) :
    cross m h a b = cup m h (pull (firstProjection X Y) a) (pull (secondProjection X Y) b) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ (productSpace X Y) n)).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, cup_single, pull_single, P202.AlexanderWhitney.post_interval]
  change TensorProduct.lift m (TensorProduct.map a b
    (aw ℤ X Y n (Finsupp.single s 1) ⟨(p,q),h⟩)) = _
  rw [P202.AlexanderWhitney.formula, one_smul]
  rfl

lemma rVal_pull {P Q : Pair.{w}} (f : P ⟶ Q)
    (a : (RC Q A).cycles (n : ℤ)) :
    rVal P A n (cyclesMap (relPull f A) (n : ℤ) a) =
      pull f.map (rVal Q A n a) := by
  have he := congrArg (fun k => k a) (cyclesMap_i (relPull f A) (n : ℤ))
  change (RC P A).iCycles (n : ℤ) (cyclesMap (relPull f A) (n : ℤ) a) =
    (relPull f A).f (n : ℤ) ((RC Q A).iCycles (n : ℤ) a) at he
  change relVal P A n ((RC P A).iCycles _ _) = _
  rw [he]
  apply LinearMap.ext
  intro x
  apply congrArg (show (Chains.integralChains Q).X (n : ℤ) →ₗ[ℤ] A from
    (RC Q A).iCycles _ a)
  have h := congrArg (fun k => k.f (n : ℤ)) (projection_map OrdinarySpec.sing f)
  simp only [comp_f] at h
  change ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫
    (projection OrdinarySpec.sing P).f (n : ℤ) ≫ (relativeMap OrdinarySpec.sing f).f (n : ℤ)) x =
    ((chainMap ℤ ℤ f.map).f n ≫ (ordinaryNonnegativeIso ℤ ℤ Q.space n).inv ≫
      (projection OrdinarySpec.sing Q).f (n : ℤ)) x
  rw [h, ← Category.assoc]
  erw [P202.ThomClass.ordinaryNonnegativeIso_inv_natural, Category.assoc]

lemma rClass_pull {P Q : Pair.{w}} (f : P ⟶ Q) (a : (RC Q A).cycles (n : ℤ)) :
    hPull f A n (rClass Q A n a) =
      rClass P A n (cyclesMap (relPull f A) (n : ℤ) a) :=
  congrArg (fun k => k a) (homologyπ_naturality (relPull f A) (n : ℤ))


lemma detected_same (U V W : Set X) (h : Detects U V W A p) (e : p=q)
    (a : (RC ⟨X,U ∪ V ∪ W⟩ A).cycles (p : ℤ))
    (b : (RC ⟨X,U ∪ V ∪ W⟩ A).cycles (q : ℤ))
    (he : ExactOn {U,V,W} (move e (rVal ⟨X,U ∪ V ∪ W⟩ A p a) -
      rVal ⟨X,U ∪ V ∪ W⟩ A q b)) :
    regrade e (rClass ⟨X,U ∪ V ∪ W⟩ A p a) = rClass ⟨X,U ∪ V ∪ W⟩ A q b := by
  subst q
  apply sub_eq_zero.mp
  change rClass ⟨X,U ∪ V ∪ W⟩ A p a - rClass ⟨X,U ∪ V ∪ W⟩ A p b = 0
  rw [← map_sub]
  have ht : ExactOn {U,V,W} (rVal ⟨X,U ∪ V ∪ W⟩ A p (a-b)) := by rw [map_sub]; exact he
  exact h _ ht.1 ht.2

theorem crossAssociative : RelativeSpec.crossAssociative.{u,w} := by
  intro assoc law coord P Q R A B C D E F _ _ _ _ _ _ ab bc dc ae compat p q r detect
    i j l k hi hj hl hk a b c
  obtain ⟨x,rfl⟩ := reps P A p a
  obtain ⟨y,rfl⟩ := reps Q B q b
  obtain ⟨z,rfl⟩ := reps R C r c
  obtain ⟨d',hd,ed⟩ := cross_difference coord _ _ _ _ hi x y
  obtain ⟨e',he,ee⟩ := cross_difference coord _ _ _ _ hj y z
  obtain ⟨f,hf,ef⟩ := cross_difference coord _ _ _ _ hl d' z
  obtain ⟨g,hg,eg⟩ := cross_difference coord _ _ _ _ hk x e'
  let X := (boxPair (boxPair P Q) R).space
  let α := reassociateBox P Q R
  let xy := firstProjection (boxPair P Q).space R.space
  let yz := α.map ≫ secondProjection P.space (boxPair Q R).space
  let π₁ := xy ≫ firstProjection P.space Q.space
  let π₂ := xy ≫ secondProjection P.space Q.space
  let π₃ := secondProjection (boxPair P Q).space R.space
  let U : Set X := π₁ ⁻¹' P.subspace
  let V : Set X := π₂ ⁻¹' Q.subspace
  let W : Set X := π₃ ⁻¹' R.subspace
  have ed' := pull_diff xy ed
  have ee' := pull_diff yz ee
  have eg' := pull_diff α.map eg
  rw [cross_cup,cup_pull,pull_comp,pull_comp] at ed' ee' eg'
  rw [cross_cup] at ef
  have H := raw_assoc assoc law X U V W A B C D E F ab bc dc ae compat p q r
    (pull π₁ (rVal P A p x)) (pull π₂ (rVal Q B q y)) (pull π₃ (rVal R C r z))
    (pull xy (rVal (boxPair P Q) D (p+q) d')) (pull yz (rVal (boxPair Q R) E (q+r) e'))
    (rVal (boxPair (boxPair P Q) R) F (p+q+r) f)
    (pull α.map (rVal (boxPair P (boxPair Q R)) F (p+(q+r)) g))
    (by rw [d_pull,closed]; rfl) (by rw [d_pull,closed]; rfl)
    (restrict_pull π₁ _ _ (vanishing P x)) (restrict_pull π₃ _ _ (vanishing R z)) ed' ee' ef eg'
  rw [← hd,← he,← hf,← hg,rClass_pull]
  rw [← rVal_pull α g] at H
  exact detected_same U V W detect (Nat.add_assoc p q r) f _ H

open scoped TensorProduct

lemma transport_value {M : Type*} [AddCommGroup M] {m m' : Module ℤ M}
    (e : @ModuleCat.of ℤ _ M _ m = @ModuleCat.of ℤ _ M _ m') (x : M) :
    (eqToHom e x : M) = x := by
  obtain rfl := Subsingleton.elim m m'
  rfl

lemma sum_project_union (P : TwoSubspaces.{w}) (e : ModelEq P.unionPair B)
    (z : WithCoeff P.space n B) :
    ((OrdinarySpec.cov B).map (sumToUnion ℤ P) ≫ eqToHom e).f (n : ℤ)
      (sumProject P B n z) = projectChains P.unionPair B n z := by
  rw [comp_f,eqToHom_f,ConcreteCategory.comp_apply]
  refine (transport_value (M := (Chains.integralChains P.unionPair).X (n : ℤ) ⊗[ℤ] B)
    _ _).trans ?_
  change ((sumToUnion ℤ P).f (n : ℤ)).hom.rTensor B ((sumCoord P n).rTensor B z) =
    (relCoord P.unionPair n).rTensor B z
  rw [← LinearMap.comp_apply,← LinearMap.rTensor_comp]
  have he : ((sumToUnion ℤ P).f (n : ℤ)).hom.comp (sumCoord P n) =
      relCoord P.unionPair n := by
    apply LinearMap.ext
    intro x
    change (sumProjection ℤ P ≫ sumToUnion ℤ P).f (n : ℤ)
      ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv x) = _
    rw [sumProjection,sumToUnion,cokernel.π_desc]; rfl
  rw [he]

def SmallCycle (P : TwoSubspaces.{w}) (z : WithCoeff P.space n B) : Prop :=
  ∀ k (e : n=k+1), bd P.space B k (e ▸ z) ∈ carrier P.left B k ⊔ carrier P.right B k

lemma small_cycle (coord : sumChainCoordinates.{v,w}) (P : TwoSubspaces.{w})
    (z : WithCoeff P.space n B) (hz : SmallCycle P z) :
    ∃ b, shVal P B n b = sumProject P B n z := by
  let s := (SH P B).sc (n : ℤ)
  suffices h : (SH P B).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ))
      (sumProject P B n z) = 0 by
    let t : s.g.hom.ker := ⟨sumProject P B n z,h⟩
    exact ⟨s.moduleCatCyclesIso.inv t,congrArg (fun f => f t) s.moduleCatCyclesIso_inv_iCycles⟩
  cases n with
  | zero =>
    rw [(ComplexShape.down ℤ).next_eq' (by simp :
      (ComplexShape.down ℤ).Rel ((0 : ℕ) : ℤ) (-1))]
    have hs := ModuleCat.subsingleton_of_isZero
      (P202.RelativeCupProduct.sumQuotient_negative ℤ P (-1) (by decide))
    suffices ∀ x : (sumQuotient ℤ P).X (-1) ⊗[ℤ] B, x = 0 from this _
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [hs.elim a 0,TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx,hy,zero_add]
  | succ k =>
    rw [(ComplexShape.down ℤ).next_eq' (by simp :
      (ComplexShape.down ℤ).Rel ((k+1 : ℕ) : ℤ) (k : ℤ))]
    refine ((coord P B k).2.2 z).trans (LinearMap.mem_ker.mp ?_)
    rw [(coord P B k).2.1]
    exact hz k rfl

lemma cap_eval (coord : sumChainCoordinates.{v,w}) (P : TwoSubspaces.{w})
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (μ : CapOp P A B C p q) (hμ : RepresentsCap P m p q μ)
    (c : CapFamily P.space A B C) (hc : IsFront m c)
    (a : (RC P.leftPair A).cycles (p : ℤ))
    (b : (HC P.unionPair B).cycles ((p+q : ℕ) : ℤ))
    (z : WithCoeff P.space (p+q) B) (hz : SmallCycle P z)
    (hb : hVal P.unionPair B (p+q) b = projectChains P.unionPair B (p+q) z) :
    ∃ y, hVal P.rightPair C q y = projectChains P.rightPair C q (c rfl (rVal P.leftPair A p a) z) ∧
      μ (rClass P.leftPair A p a) (hClass P.unionPair B (p+q) b) = hClass P.rightPair C q y := by
  obtain ⟨e,h⟩ := hμ
  obtain ⟨s,hs⟩ := small_cycle coord P z hz
  let f := (OrdinarySpec.cov B).map (sumToUnion ℤ P) ≫ eqToHom e
  have he : cyclesMap f ((p+q : ℕ) : ℤ) s = b := by
    apply (ModuleCat.mono_iff_injective ((HC P.unionPair B).iCycles ((p+q : ℕ) : ℤ))).mp inferInstance
    refine (congrArg (fun g => g s) (cyclesMap_i f ((p+q : ℕ) : ℤ))).trans ?_
    change f.f _ (shVal P B (p+q) s) = hVal P.unionPair B (p+q) b
    rw [hs,hb]
    exact sum_project_union P e z
  have ht : unionClass P B (p+q) e (shClass P B (p+q) s) = hClass P.unionPair B (p+q) b := by
    unfold unionClass unionHom
    rw [← homologyMap_comp]
    exact (congrArg (fun g => g s) (homologyπ_naturality f ((p+q : ℕ) : ℤ))).trans
      (congrArg (hClass P.unionPair B (p+q)) he)
  rw [← ht]
  exact h a s z hs.symm c hc

lemma push_tmul (f : X ⟶ Y) (x : Chains ℤ X p) (a : A) :
    pushChain f A p (x ⊗ₜ[ℤ] a) = ((chainMap ℤ ℤ f).f p).hom x ⊗ₜ[ℤ] a := rfl

lemma front_single (m : A →ₗ[ℤ] B →ₗ[ℤ] C) {c : CapFamily X A B C}
    (hc : IsFront m c) (h : p+q=n) (a : Co X p A) (b : B) (s : Simplex X n) :
    c h a (Finsupp.single s 1 ⊗ₜ[ℤ] b) =
      Finsupp.single (interval s p q (by omega)) 1 ⊗ₜ[ℤ]
        m (a (Finsupp.single (interval s 0 p (by omega)) 1)) b := by
  rw [hc, capPure, cup_single]
  rfl

lemma push_single (f : X ⟶ Y) (s : Simplex X p) (a : A) :
    pushChain f A p (Finsupp.single s 1 ⊗ₜ[ℤ] a) =
      Finsupp.single (postSimplex f p s) 1 ⊗ₜ[ℤ] a := by
  rw [push_tmul, P202.SingularChains.chainMap_single]
  rfl

lemma coeff_ext {D : Type*} [AddCommGroup D] (f g : WithCoeff X n A →ₗ[ℤ] D)
    (he : ∀ (s : Simplex X n) (a : A), f (Finsupp.single s 1 ⊗ₜ[ℤ] a) =
      g (Finsupp.single s 1 ⊗ₜ[ℤ] a)) : f = g := by
  apply TensorProduct.ext'
  intro z a
  suffices f.comp ((TensorProduct.mk ℤ (Chains ℤ X n) A).flip a) =
      g.comp ((TensorProduct.mk ℤ (Chains ℤ X n) A).flip a) from DFunLike.congr_fun this z
  exact (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext (fun s => he s a)

theorem front_natural : ProductSpec.capNatural.{u,v,w,t} := by
  intro X Y f A B C _ _ _ m cx cy hx hy p q n h a z
  suffices (cx h a).comp (pushChain f B n) =
      (pushChain f C q).comp (cy h (pull f a)) from DFunLike.congr_fun this z
  apply coeff_ext
  intro s b
  simp only [LinearMap.comp_apply, push_single, front_single m hx, front_single m hy,
    pull_single, P202.AlexanderWhitney.post_interval]


lemma carrier_mono {U V : Set X} (h : U ⊆ V) : carrier U B n ≤ carrier V B n := by
  let f : (Pair.mk X U).sub ⟶ (Pair.mk X V).sub :=
    TopCat.ofHom ⟨fun x => ⟨x.1,h x.2⟩,by fun_prop⟩
  let i := (Pair.mk X V).inclusion
  rintro _ ⟨z,rfl⟩
  refine ⟨pushChain f B n z,?_⟩
  change _ = pushChain (f ≫ i) B n z
  unfold pushChain
  rw [P202.SingularChains.chainMap_comp,comp_f,ModuleCat.hom_comp]
  exact (LinearMap.rTensor_comp_apply B _ _ z).symm

def TripleCycle (U V W : Set X) (z : WithCoeff X n B) : Prop :=
  ∀ k (e : n=k+1), bd X B k (e ▸ z) ∈ carrier U B k ⊔ carrier V B k ⊔ carrier W B k

lemma triple_left {U V W : Set X} {z : WithCoeff X n B} (hz : TripleCycle U V W z) :
    SmallCycle (tri X (U ∪ V) W) z := by
  intro k e
  have H : carrier U B k ⊔ carrier V B k ⊔ carrier W B k ≤ carrier (U ∪ V) B k ⊔ carrier W B k :=
    sup_le_sup (sup_le (carrier_mono (U := U) (V := U ∪ V) Set.subset_union_left)
      (carrier_mono (U := V) (V := U ∪ V) Set.subset_union_right)) le_rfl
  exact H (hz k e)

lemma triple_right {U V W : Set X} {z : WithCoeff X n B} (hz : TripleCycle U V W z) :
    SmallCycle (tri X U (V ∪ W)) z := by
  intro k e
  have h := hz k e
  rw [sup_assoc] at h
  have H : carrier U B k ⊔ (carrier V B k ⊔ carrier W B k) ≤ carrier U B k ⊔ carrier (V ∪ W) B k :=
    sup_le_sup le_rfl (sup_le (carrier_mono (U := V) (V := V ∪ W) Set.subset_union_left)
      (carrier_mono (U := W) (V := V ∪ W) Set.subset_union_right))
  exact H h

lemma cap_carrier (cap : capChains.{u,v,w,t}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (c : CapFamily X A B C) (hc : IsFront m c) (a : Co X p A)
    (U : Set X) (S : Submodule ℤ (WithCoeff X q C))
    (h : pull (Pair.mk X U).inclusion a = 0 ∨ carrier U C q ≤ S)
    (e : p+q=n) : carrier U B n ≤ S.comap (c e a) := by
  obtain ⟨c',hc',_⟩ := cap (Pair.mk X U).sub A B C m
  rintro _ ⟨x,rfl⟩
  change c e a (pushChain (Pair.mk X U).inclusion B n x) ∈ S
  rw [front_natural _ A B C m c c' hc hc']
  rcases h with h|h
  · rw [h,map_zero,LinearMap.zero_apply,map_zero]; exact S.zero_mem
  · exact h ⟨_,rfl⟩

lemma cap_small (cap : capChains.{u,v,w,t}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (c : CapFamily X A B C) (hc : IsFront m c) (a : Co X p A)
    {U V W : Set X} (ha : ProductSpec.d a = 0)
    (hu : pull (Pair.mk X U).inclusion a = 0)
    (z : WithCoeff X (p+q) B) (hz : TripleCycle U V W z) :
    SmallCycle (tri X V W) (c (q := q) rfl a z) := by
  intro k e
  subst q
  obtain ⟨c',hc',law⟩ := cap X A B C m
  have he := front_unique hc hc'
  subst c'
  have hl : c (q := k) rfl a (bd X B (p+k) z) =
      (-1 : ℤ)^p • bd X C k (c (q := k+1) rfl a z) := by
    have h := law p k a z
    rw [ha,map_zero,LinearMap.zero_apply,zero_add] at h
    exact h
  let S := carrier V C k ⊔ carrier W C k
  have ht : carrier U B (p+k) ⊔ carrier V B (p+k) ⊔ carrier W B (p+k) ≤
      S.comap (c (q := k) rfl a) :=
    sup_le (sup_le (cap_carrier cap m c hc a U S (Or.inl hu) rfl)
      (cap_carrier cap m c hc a V S (Or.inr le_sup_left) rfl))
      (cap_carrier cap m c hc a W S (Or.inr le_sup_right) rfl)
  have hm : c (q := k) rfl a (bd X B (p+k) z) ∈ S := ht (hz (p+k) rfl)
  have h := S.smul_mem ((-1 : ℤ)^p) hm
  rw [hl,smul_smul,← mul_pow] at h
  simp only [neg_mul_neg,one_mul,one_pow,one_smul] at h
  exact h

lemma cap_exact (cap : capChains.{u,v,w,t}) (coord : chainCoordinates.{t,w})
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (c : CapFamily X A B C) (hc : IsFront m c)
    {U V W : Set X} (a : Co X p A) (ha : ExactOn {U,V} a)
    (z : WithCoeff X (p+q) B) (hz : TripleCycle U V W z)
    (y : (HC ⟨X,W⟩ C).cycles (q : ℤ))
    (hy : hVal ⟨X,W⟩ C q y = projectChains ⟨X,W⟩ C q (c rfl a z)) :
    hClass ⟨X,W⟩ C q y = 0 := by
  let P : Pair := ⟨X,W⟩
  have inj : Function.Injective (hVal P C q) :=
    (ModuleCat.mono_iff_injective ((HC P C).iCycles (q : ℤ))).mp inferInstance
  cases p with
  | zero =>
    rw [ha.1 rfl,map_zero,LinearMap.zero_apply,map_zero] at hy
    rw [inj (hy.trans (map_zero _).symm),map_zero]
  | succ p =>
    obtain ⟨x,hx,hd⟩ := ha.2 p rfl
    change ProductSpec.d x = a at hd
    obtain ⟨c',hc',law⟩ := cap X A B C m
    have he := front_unique hc hc'
    subst c'
    let e : p+1+q=p+q+1 := by omega
    let z' : WithCoeff X (p+q+1) B := e ▸ z
    let S := carrier W C q
    have ht : carrier U B (p+q) ⊔ carrier V B (p+q) ⊔ carrier W B (p+q) ≤
        S.comap (c (q := q) rfl x) :=
      sup_le (sup_le (cap_carrier cap m c hc x U S (Or.inl (hx U (by simp))) rfl)
        (cap_carrier cap m c hc x V S (Or.inl (hx V (by simp))) rfl))
        (cap_carrier cap m c hc x W S (Or.inr le_rfl) rfl)
    have h0 : projectChains P C q (c (q := q) rfl x (bd X B (p+q) z')) = 0 :=
      ((coord P C q).2.1 _).mpr (ht (hz (p+q) e))
    let w := c (q := q+1) rfl x z'
    have hl : c (q := q) rfl x (bd X B (p+q) z') =
        c (q := q) e (ProductSpec.d x) z' + (-1 : ℤ)^p • bd X C q w := law p q x z'
    unfold z' at hl
    rw [move_cap c e (ProductSpec.d x) z,hd] at hl
    rw [hl,map_add,map_zsmul,← hy] at h0
    let K := HC P C
    let t := projectChains P C (q+1) w
    let u := K.toCycles ((q+1 : ℕ) : ℤ) (q : ℤ) t
    have hu : hVal P C q u = projectChains P C q (bd X C q w) :=
      (congrArg (fun f => f t) (K.toCycles_i ((q+1 : ℕ) : ℤ) (q : ℤ))).trans
        ((coord P C q).2.2 w)
    have hv : hClass P C q u = 0 :=
      congrArg (fun f => f t) (K.toCycles_comp_homologyπ ((q+1 : ℕ) : ℤ) (q : ℤ))
    have h : y + (-1 : ℤ)^p • u = 0 := inj (by rw [map_add,map_zsmul,hu,map_zero]; exact h0)
    have hh := congrArg (hClass P C q) h
    rw [map_add,map_zsmul,hv,zsmul_zero,add_zero,map_zero] at hh
    exact hh

lemma regroup_cycle (U V W J : Set X) (hJ : U ∪ V ∪ W = J) (e : p=q)
    (z : WithCoeff X p B)
    (b : (HC ⟨X,U ∪ V ∪ W⟩ B).cycles (p : ℤ))
    (hb : hVal ⟨X,U ∪ V ∪ W⟩ B p b = projectChains ⟨X,U ∪ V ∪ W⟩ B p z) :
    ∃ b' : (HC ⟨X,J⟩ B).cycles (q : ℤ),
      hVal ⟨X,J⟩ B q b' = projectChains ⟨X,J⟩ B q (e ▸ z) ∧
      hPush (P := ⟨X,U ∪ V ∪ W⟩) (Q := ⟨X,J⟩)
        ⟨𝟙 X, fun _ hx => hJ ▸ hx⟩ B q (e ▸ hClass ⟨X,U ∪ V ∪ W⟩ B p b) =
        hClass ⟨X,J⟩ B q b' := by
  subst J q
  let P : Pair := ⟨X,U ∪ V ∪ W⟩
  have hp : relPush (𝟙 P) B = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro i
    have he : P202Specs.RelativeSingularChains.relativeMap OrdinarySpec.sing (𝟙 P) = 𝟙 _ :=
      (relativeFunctor OrdinarySpec.sing).map_id P
    unfold relPush
    simp only [he,id_f,ModuleCat.hom_id,LinearMap.rTensor_id]
    rfl
  refine ⟨b,hb,?_⟩
  change (homologyMap (relPush (𝟙 P) B) (p : ℤ)).hom (hClass P B p b) = _
  rw [hp,homologyMap_id]
  rfl

lemma triple_move (U V W : Set X) (e : p=q) (z : WithCoeff X p B) (hz : TripleCycle U V W z) :
    TripleCycle U V W (e ▸ z : WithCoeff X q B) := by subst q; exact hz

theorem capAssociative : RelativeSpec.capAssociative.{u,w} := by
  intro assoc cap coord ch sh X U V W A B C D E F _ _ _ _ _ _ ab ac dc be compat p q r lift
    i j l k hi hj hl hk a b z
  obtain ⟨x,rfl⟩ := reps ⟨X,U⟩ A p a
  obtain ⟨y,rfl⟩ := reps ⟨X,V⟩ B q b
  obtain ⟨d',hd,ed⟩ := cup_difference coord _ _ _ hi x y
  obtain ⟨t,w,ht,hw,hsmall⟩ := lift z
  have hs : TripleCycle U V W w := hsmall
  obtain ⟨ca,hca,_⟩ := cap X A C E ac
  obtain ⟨cb,hcb,_⟩ := cap X B E F be
  obtain ⟨cd,hcd,_⟩ := cap X D C F dc
  obtain ⟨s,hsval,hsl⟩ := cap_eval sh _ _ _ hl cd hcd d' t w (triple_left hs) hw.symm
  let e := Nat.add_assoc p q r
  let w' : WithCoeff X (p+(q+r)) C := e ▸ w
  have hs' : TripleCycle U V W w' := triple_move U V W e w hs
  obtain ⟨t',ht',htg⟩ := regroup_cycle U V W _ (Set.union_assoc U V W) e w t hw.symm
  obtain ⟨u',hu,hu'⟩ := cap_eval sh _ _ _ hj ca hca x t' w' (triple_right hs') ht'
  let α := rVal ⟨X,U⟩ A p x
  let β := rVal ⟨X,V⟩ B q y
  have hs'' := cap_small cap ac ca hca α (closed _ _) (vanishing _ _) w' hs'
  obtain ⟨v',hv,hv'⟩ := cap_eval sh _ _ _ hk cb hcb y u' _ hs'' hu
  rw [← hd,← ht,hsl]
  change _ = k _ (j _ (hPush _ C _ (e ▸ hClass ⟨X,U ∪ V ∪ W⟩ C (p+q+r) t)))
  erw [htg,hu',hv']
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply cap_exact cap ch dc cd hcd _ ed w hs
  have he := assoc X A B C D E F ab ac dc be compat ca cb cd hca hcb hcd p q r α β w'
  unfold w' at he
  rw [move_cap cd e (cup ab rfl α β) w] at he
  rw [map_sub,hsval,hv,map_sub,LinearMap.sub_apply,map_sub]
  exact congrArg (fun v => projectChains ⟨X,W⟩ F r (cd (q := r) rfl
    (rVal ⟨X,U ∪ V⟩ D (p+q) d') w) - projectChains ⟨X,W⟩ F r v) he.symm

open P202Specs.SmallChainHomology
open scoped Simplicial
open Opposite
abbrev union3 (U V W : Set X) : Pair := ⟨X,U ∪ V ∪ W⟩

def threeCover (U V W : Set X) (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W) :
    OpenCover (union3 U V W).sub (Fin 3) where
  sets i := Subtype.val ⁻¹' (![U,V,W] i)
  isOpen i := by
    apply IsOpen.preimage continuous_subtype_val
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  covers x := by
    rcases x.property with (hx|hx)|hx
    · exact ⟨0,hx⟩
    · exact ⟨1,hx⟩
    · exact ⟨2,hx⟩

abbrev inc (P : Pair.{w}) (n : ℕ) : Chains ℤ P.sub n →ₗ[ℤ] Chains ℤ P.space n := ((chainMap ℤ ℤ P.inclusion).f n).hom
def parts (U V W : Set X) (n : ℕ) :=
  (inc ⟨X,U⟩ n).range ⊔ (inc ⟨X,V⟩ n).range ⊔ (inc ⟨X,W⟩ n).range

lemma generator_mem (P : Pair.{w}) (s : Simplex P.space n)
    (h : P202Specs.RelativeSingularChains.InSubspace P n s) :
    Finsupp.single s 1 ∈ (inc P n).range := by
  obtain ⟨t,rfl⟩ := (P202.RelativeSingularChains.simplex_image P n s).mpr h
  refine ⟨Finsupp.single t 1,?_⟩
  unfold inc
  erw [P202.SingularChains.chainMap_single]

lemma small_parts (U V W : Set X) (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W)
    (z : Chains ℤ (union3 U V W).sub n) (hz : z ∈ smallModule ℤ (threeCover U V W hu hv hw) n) :
    inc (union3 U V W) n z ∈ parts U V W n := by
  rw [P202.SmallChainHomology.smallModule_eq_span] at hz
  suffices h : Submodule.span ℤ ((fun s : Simplex (union3 U V W).sub n => Finsupp.single s (1 : ℤ)) ''
      {s | ∃ i, Set.range (simplexEquiv _ n s) ⊆ (threeCover U V W hu hv hw).sets i}) ≤
        (parts U V W n).comap (inc (union3 U V W) n) from h hz
  apply Submodule.span_le.mpr
  rintro _ ⟨s,⟨i,hi⟩,rfl⟩
  change inc (union3 U V W) n (Finsupp.single s 1) ∈ parts U V W n
  unfold inc
  erw [P202.SingularChains.chainMap_single]
  unfold parts
  fin_cases i
  · apply (le_sup_left.trans le_sup_left : (inc ⟨X,U⟩ n).range ≤ _)
    exact generator_mem _ _ (fun x => hi ⟨x,rfl⟩)
  · apply (le_sup_right.trans le_sup_left : (inc ⟨X,V⟩ n).range ≤ _)
    exact generator_mem _ _ (fun x => hi ⟨x,rfl⟩)
  · apply (le_sup_right : (inc ⟨X,W⟩ n).range ≤ _)
    exact generator_mem _ _ (fun x => hi ⟨x,rfl⟩)

lemma split_inc (P : Pair.{w}) (n : ℕ) :
    ∃ r : Chains ℤ P.space n →ₗ[ℤ] Chains ℤ P.sub n, ∀ z, r (inc P n z) = z := by
  classical
  let f := (TopCat.toSSet.map P.inclusion).app (op ⦋n⦌)
  let b : Module.Basis _ ℤ (Chains ℤ P.space n) := Finsupp.basisSingleOne
  let g : Simplex P.space n → Chains ℤ P.sub n :=
    fun s => if h : s ∈ Set.range f then Finsupp.single h.choose 1 else 0
  let r := b.constr ℤ g
  have he : r.comp (inc P n) = LinearMap.id := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ P.sub n)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne,LinearMap.comp_apply,inc]
    erw [P202.SingularChains.chainMap_single]
    change r (b (f s)) = Finsupp.single s 1
    rw [show r (b (f s)) = g (f s) from b.constr_basis ℤ g _]
    have h : f s ∈ Set.range f := ⟨s,rfl⟩
    simp only [g,dite_eq_left h]
    apply P202.RelativeSingularChains.inclusion_injective ℤ ℤ P n
    erw [P202.SingularChains.chainMap_single,P202.SingularChains.chainMap_single]
    exact congrArg (fun t => Finsupp.single t 1) h.choose_spec
  exact ⟨r,fun z => DFunLike.congr_fun he z⟩
abbrev der (X : TopCat.{w}) (n : ℕ) : Chains ℤ X (n+1) →ₗ[ℤ] Chains ℤ X n := boundary ℤ ℤ X n

abbrev Homot (X : TopCat.{w}) := ∀ n, Chains ℤ X n →ₗ[ℤ] Chains ℤ X (n+1)

lemma triple_homotopy (U V W : Set X) (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W) :
    let P := union3 U V W
    ∃ K : Homot X,
      (∀ n x, K n x ∈ (inc P (n+1)).range) ∧
      (∀ z, der X 0 (K 0 (inc P 0 z)) + inc P 0 z ∈ parts U V W 0) ∧
      ∀ n z, let y := inc P (n+1) z;
              K n (der X n y) + der X (n+1) (K (n+1) y) + y ∈
                parts U V W (n+1) := by
  let P := union3 U V W
  let O := threeCover U V W hu hv hw
  obtain ⟨e,he⟩ := (P202.SmallChainEquivalence.absoluteEquivalence ℤ P.sub (Fin 3) O).1
  let H := e.homotopyInvHomId
  choose r hr using split_inc P
  let K : Homot X := fun n => (inc P (n+1)).comp ((H.hom n (n+1)).hom.comp (r n))
  have hk (n : ℕ) (z : Chains ℤ P.sub n) :
      K n (inc P n z) = inc P (n+1) (H.hom n (n+1) z) := by
    change inc P (n+1) (H.hom n (n+1) (r n (inc P n z))) = _; rw [hr]
  have hb (n : ℕ) (z : Chains ℤ P.sub (n+1)) :
      der X n (inc P (n+1) z) = inc P n (der P.sub n z) :=
    congrArg (fun g => g z) ((chainMap ℤ ℤ P.inclusion).comm (n+1) n)
  have hs (n : ℕ) (z : Chains ℤ P.sub n) :
      inc P n ((e.inv ≫ e.hom).f n z) ∈ parts U V W n := by
    rw [he]
    exact small_parts U V W hu hv hw _ (e.inv.f n z).property
  refine ⟨K,fun n x => ⟨_,rfl⟩,?_,?_⟩
  · intro z
    have h := hs 0 z
    rw [H.comm,Homotopy.dNext_zero_chainComplex,zero_add,Homotopy.prevD_chainComplex] at h
    change inc P 0 (der P.sub 0 (H.hom 0 1 z) + z) ∈ _ at h
    rw [map_add] at h
    rw [hk,hb]
    exact h
  · intro n z
    have h := hs (n+1) z
    rw [H.comm,Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at h
    change inc P (n+1) ((show Chains ℤ P.sub (n+1) from H.hom n (n+1) (der P.sub n z)) + der P.sub (n+1) (H.hom (n+1) (n+2) z) + z) ∈ _ at h
    rw [map_add,map_add] at h
    dsimp only
    rw [hb,hk,hk,hb]
    exact h

open P202Specs.RelativeSingularChains (inclusion)

lemma coordinates (P : Pair.{w}) (n : ℕ) :
    Function.Surjective (relCoord P n) ∧ Function.Exact (inc P n) (relCoord P n) := by
  let e := ordinaryNonnegativeIso ℤ ℤ P.space n
  let π := projection OrdinarySpec.sing P
  let j := inclusion OrdinarySpec.sing P
  have hs : Function.Surjective (relCoord P n) := by
    intro x
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective ((projection OrdinarySpec.sing P).f (n : ℤ))).mp
      inferInstance x
    refine ⟨e.hom y, ?_⟩
    change (projection OrdinarySpec.sing P).f (n : ℤ) (e.inv (e.hom y)) = x
    rw [e.hom_inv_id_apply, hy]
  have hx : Function.Exact ((chainMap ℤ ℤ P.inclusion).f n).hom (relCoord P n) := by
    intro x
    have hk : (j.f (n : ℤ)).hom.range = (π.f (n : ℤ)).hom.ker :=
      ((ShortComplex.cokernelSequence_exact j).map
        (HomologicalComplex.eval _ _ (n : ℤ))).moduleCat_range_eq_ker
    change relCoord P n x = 0 ↔ x ∈ ((chainMap ℤ ℤ P.inclusion).f n).hom.range
    erw [← P202.RelativeCupProduct.ordinary_inclusion_post_range]

    change (π.f (n : ℤ)).hom (e.inv x) = 0 ↔ ∃ y, e.hom (j.f (n : ℤ) y) = x
    rw [← LinearMap.mem_ker, ← hk]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y, (congrArg e.hom hy).trans (e.inv_hom_id_apply x)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y, (e.hom_inv_id_apply _).symm⟩
  exact ⟨hs,hx⟩

lemma coordinate_d (P : Pair.{w}) (n : ℕ) (z : Chains ℤ P.space (n+1)) :
    (Chains.integralChains P).d ((n+1 : ℕ) : ℤ) n (relCoord P (n+1) z) =
      relCoord P n (der P.space n z) := by
  let e := ordinaryNonnegativeIso ℤ ℤ P.space n
  let π := projection OrdinarySpec.sing P
  let e' := ordinaryNonnegativeIso ℤ ℤ P.space (n+1)
  have he := P202.SingularChains.ordinary_boundary ℤ ℤ P.space n
  have h : e'.inv ≫ (ordinaryComplex ℤ ℤ P.space).d ((n+1 : ℕ) : ℤ) n =
      (complex ℤ ℤ P.space).d (n+1) n ≫ e.inv := by
    rw [← he, Category.assoc, Category.assoc]
    simp [e, e']
  change (e'.inv ≫ π.f ((n+1 : ℕ) : ℤ) ≫ (Chains.integralChains P).d _ (n : ℤ)) z =
    ((complex ℤ ℤ P.space).d (n+1) n ≫ e.inv ≫ π.f (n : ℤ)) z
  rw [π.comm, ← Category.assoc]
  erw [h, Category.assoc]

lemma relative_primitive (P : Pair.{w}) (a : (RC P A).cycles ((n+1 : ℕ) : ℤ))
    (b : Co P.space n A) (hb : pull P.inclusion b = 0)
    (hd : ProductSpec.d b = rVal P A (n+1) a) : rClass P A (n+1) a = 0 := by
  obtain ⟨hs,hx⟩ := coordinates P n
  have hker : (relCoord P n).ker ≤ b.ker := by
    intro x h
    obtain ⟨y,rfl⟩ := (hx x).mp h
    exact DFunLike.congr_fun hb y
  let c := (relCoord P n).liftOfSurjective hs ⟨b,hker⟩
  have hc : c.comp (relCoord P n) = b :=
    LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hs hker
  let K := RC P A
  have ha : K.toCycles (n : ℤ) ((n+1 : ℕ) : ℤ) c = a := by
    apply (ModuleCat.mono_iff_injective (K.iCycles ((n+1 : ℕ) : ℤ))).mp inferInstance
    refine (congrArg (fun f => f c) (K.toCycles_i (n : ℤ) ((n+1 : ℕ) : ℤ))).trans ?_
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (coordinates P (n+1)).1 x
    change c ((Chains.integralChains P).d ((n+1 : ℕ) : ℤ) n (relCoord P (n+1) z)) =
      rVal P A (n+1) a z
    rw [coordinate_d,← hd,← hc]; rfl
  rw [← ha]
  exact congrArg (fun f => f c) (K.toCycles_comp_homologyπ (n : ℤ) ((n+1 : ℕ) : ℤ))

lemma annihilate {U V W : Set X} {a : Co X n A} (ha : Separate U V W a)
    (x : Chains ℤ X n) (hx : x ∈ parts U V W n) : a x = 0 := by
  have h (L : Set X) (hL : L ∈ ({U,V,W} : Set (Set X))) :
      (inc ⟨X,L⟩ n).range ≤ a.ker := by
    rintro _ ⟨y,rfl⟩
    exact DFunLike.congr_fun (ha L hL) y
  exact (show parts U V W n ≤ a.ker from sup_le
    (sup_le (h U (by simp)) (h V (by simp))) (h W (by simp))) hx

lemma der_der (X : TopCat.{w}) (n : ℕ) (z : Chains ℤ X (n+2)) :
    der X n (der X (n+1) z) = 0 :=
  congrArg (fun f => f z) ((complex ℤ ℤ X).d_comp_d (n+2) (n+1) n)

lemma detect_open (U V W : Set X) (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W)
    (A : Type u) [AddCommGroup A] (n : ℕ) : Detects U V W A n := by
  let P := union3 U V W
  obtain ⟨K,hK,h0,h1⟩ := triple_homotopy U V W hu hv hw
  intro a ha hb
  cases n with
  | zero =>
    have h : a = 0 := by
      apply (ModuleCat.mono_iff_injective ((RC P A).iCycles ((0 : ℕ) : ℤ))).mp inferInstance
      rw [map_zero]
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := (coordinates P 0).1 x
      exact DFunLike.congr_fun (ha rfl) z
    rw [h,map_zero]
  | succ n =>
    obtain ⟨b,hs,hd⟩ := hb n rfl
    change ProductSpec.d b = rVal P A (n+1) a at hd
    have hz (x : Chains ℤ X n) : b (der X n (K n x)) = 0 := by
      obtain ⟨z,hz⟩ := hK n x
      change ProductSpec.d b (K n x) = 0
      rw [hd,← hz]
      exact DFunLike.congr_fun (vanishing P a) z
    cases n with
    | zero =>
      refine relative_primitive P a b ?_ hd
      apply LinearMap.ext
      intro z
      have h := annihilate hs _ (h0 z)
      rw [map_add,hz,zero_add] at h
      exact h
    | succ n =>
      refine relative_primitive P a (b + ProductSpec.d (b.comp (K n))) ?_ ?_
      · apply LinearMap.ext
        intro z
        have h := annihilate hs _ (h1 n z)
        dsimp only at h
        rw [map_add,map_add,hz,add_zero,add_comm] at h
        exact h
      · rw [← hd]
        apply LinearMap.ext
        intro z
        change b (der X (n+1) z) + b (K n (der X n (der X (n+1) z))) = _
        rw [der_der,map_zero,map_zero,add_zero]; rfl

lemma tensor_coordinates (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :
    Function.Surjective (projectChains P A n) ∧
    Function.Exact (pushChain P.inclusion A n) (projectChains P A n) ∧
    ∀ z, relBd P A n (projectChains P A (n+1) z) = projectChains P A n (bd P.space A n z) := by
  obtain ⟨hs,hx⟩ := coordinates P n
  refine ⟨LinearMap.rTensor_surjective A hs,rTensor_exact A hx hs,?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul z a =>
    exact congrArg (fun v : (Chains.integralChains P).X (n : ℤ) => v ⊗ₜ[ℤ] a) (coordinate_d P n z)

def pieces (U V W : Set X) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  carrier U A n ⊔ carrier V A n ⊔ carrier W A n

lemma tensor_parts {U V W : Set X} (x : Chains ℤ X n) (hx : x ∈ parts U V W n)
    (a : A) : x ⊗ₜ[ℤ] a ∈ pieces U V W A n := by
  have h (L : Set X) (y : Chains ℤ X n) (hy : y ∈ (inc ⟨X,L⟩ n).range) :
      y ⊗ₜ[ℤ] a ∈ carrier L A n := by
    obtain ⟨z,rfl⟩ := hy
    exact ⟨z ⊗ₜ[ℤ] a,rfl⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hy
  rw [TensorProduct.add_tmul,TensorProduct.add_tmul]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup (h U _ hs) (h V _ ht)) (h W _ hz)

lemma bd_bd (z : WithCoeff X (n+2) A) : bd X A n (bd X A (n+1) z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | tmul z a =>
    change der X n (der X (n+1) z) ⊗ₜ[ℤ] a = 0
    rw [der_der,TensorProduct.zero_tmul]

lemma lift_open (U V W : Set X) (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W)
    (A : Type u) [AddCommGroup A] (n : ℕ) : Lifts U V W A n := by
  let P := union3 U V W
  obtain ⟨K,hK,h0,h1⟩ := triple_homotopy U V W hu hv hw
  intro x
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective ((HC P A).homologyπ (n : ℤ))).mp inferInstance x
  obtain ⟨z,hz⟩ := (tensor_coordinates P A n).1 (hVal P A n a)
  cases n with
  | zero => exact ⟨a,z,ha,hz,by omega⟩
  | succ k =>
    let y := bd X A k z
    have hy : projectChains P A k y = 0 := by
      unfold y
      rw [← (tensor_coordinates P A k).2.2,hz]
      exact congrArg (fun f => f a) ((HC P A).iCycles_d ((k+1 : ℕ) : ℤ) (k : ℤ))
    obtain ⟨s,hs⟩ := ((tensor_coordinates P A k).2.1 _).mp hy
    have hproj (v : WithCoeff X k A) : projectChains P A (k+1) ((K k).rTensor A v) = 0 := by
      induction v using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
      | tmul x b =>
        obtain ⟨u,hu'⟩ := hK k x
        apply ((tensor_coordinates P A (k+1)).2.1 _).mpr
        exact ⟨u ⊗ₜ[ℤ] b,congrArg (fun v : Chains ℤ X (k+1) => v ⊗ₜ[ℤ] b) hu'⟩
    refine ⟨a,(K k).rTensor A y + z,ha,?_,?_⟩
    · change projectChains P A (k+1) _ = _
      rw [map_add,hproj,zero_add,hz]
    intro i e
    have hi : i = k := by omega
    subst i
    change bd X A k ((K k).rTensor A y + z) ∈ pieces U V W A k
    rw [map_add]
    change bd X A k ((K k).rTensor A y) + y ∈ _
    cases k with
    | zero =>
      rw [← hs]
      clear hs
      induction s using TensorProduct.inductionOn with
      | add x y hx hy =>
        rw [map_add,map_add,map_add,add_add_add_comm]
        exact Submodule.add_mem _ hx hy
      | tmul x b =>
        have h := tensor_parts _ (h0 x) b
        rw [TensorProduct.add_tmul] at h
        exact h
    | succ k =>
      have h (v : WithCoeff P.sub (k+1) A) :
          (K k).rTensor A (bd X A k (pushChain P.inclusion A (k+1) v)) +
            bd X A (k+1) ((K (k+1)).rTensor A (pushChain P.inclusion A (k+1) v)) +
              pushChain P.inclusion A (k+1) v ∈ pieces U V W A (k+1) := by
        induction v using TensorProduct.inductionOn with
        | add x y hx hy =>
          rw [map_add,map_add,map_add,map_add,map_add,add_add_add_comm _ _ (bd X A (k+1) _),add_add_add_comm]
          exact Submodule.add_mem _ hx hy
        | tmul x b =>
          have h := tensor_parts _ (h1 k x) b
          dsimp only at h
          rw [TensorProduct.add_tmul,TensorProduct.add_tmul] at h
          exact h
      have h' := h s
      rw [hs,show bd X A k y = 0 from bd_bd z,map_zero,zero_add] at h'
      exact h'

theorem openTriple : RelativeSpec.openTriple.{u,w} := by
  intro X U V W hu hv hw A _ n
  exact ⟨detect_open U V W hu hv hw A n,lift_open U V W hu hv hw A n⟩

theorem connectingClasses : RelativeSpec.connectingClasses.{w,t} := by
  intro coord P C _ k n e iso a b x y hs hx hy
  subst n
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  obtain ⟨t,hl,hr,h0,h1⟩ := hs
  have h : ProductSpec.d a - ProductSpec.d b = ProductSpec.d t := by
    cases k with
    | zero =>
      change ProductSpec.d (a-b) = _
      rw [h0 rfl]
    | succ k =>
      obtain ⟨z,hz⟩ := h1 k rfl
      change a-b-t = ProductSpec.d z at hz
      apply sub_eq_zero.mp
      change ProductSpec.d (a-b-t) = 0
      rw [hz]
      apply LinearMap.ext
      intro s
      change z (der P.space k (der P.space (k+1) s)) = 0
      rw [der_der,map_zero]
  have hker : (sumCoord P k).ker ≤ t.ker := by
    rw [(coord P k).2.1]
    apply sup_le
    · rintro _ ⟨z,rfl⟩; exact DFunLike.congr_fun hl z
    · rintro _ ⟨z,rfl⟩; exact DFunLike.congr_fun hr z
  let r := (sumCoord P k).liftOfSurjective (coord P k).1 ⟨t,hker⟩
  have hr' : r.comp (sumCoord P k) = t :=
    LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply (coord P k).1 hker
  let K := SC P C
  have hz : K.toCycles (k : ℤ) ((k+1 : ℕ) : ℤ) r = u-v := by
    apply (ModuleCat.mono_iff_injective (K.iCycles ((k+1 : ℕ) : ℤ))).mp inferInstance
    refine (congrArg (fun f => f r) (K.toCycles_i (k : ℤ) ((k+1 : ℕ) : ℤ))).trans ?_
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := (coord P (k+1)).1 z
    change r ((sumQuotient ℤ P).d ((k+1 : ℕ) : ℤ) k (sumCoord P (k+1) z)) =
      sVal P C (k+1) (u-v) z
    change sVal P C (k+1) u = ProductSpec.d a at hu
    change sVal P C (k+1) v = ProductSpec.d b at hv
    rw [(coord P k).2.2,map_sub,hu,hv,h,← hr']; rfl
  apply (ModuleCat.mono_iff_injective (toSum P C (k+1))).mp inferInstance
  rw [hx,hy]
  apply sub_eq_zero.mp
  erw [← map_sub (sClass P C (k+1)),← hz]
  exact congrArg (fun f => f r) (K.toCycles_comp_homologyπ (k : ℤ) ((k+1 : ℕ) : ℤ))

theorem boundaryClasses : RelativeSpec.boundaryClasses.{w,t} := by
  intro P C _ q x a b ha hb
  obtain ⟨u,z,hx,hu,rfl,_⟩ := ha
  obtain ⟨v,w,hy,hv,rfl,_⟩ := hb
  refine ⟨fun j e => ?_,?_⟩
  · subst q; exact bd_bd z
  have hh : hClass P C (q+1) (u-v) = 0 := by rw [map_sub,hx,hy,sub_self]
  have h := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    ((HC P C).sc ((q+1 : ℕ) : ℤ)) (u-v)).mp hh
  change ∃ t : (HC P C).X ((ComplexShape.down ℤ).prev ((q+1 : ℕ) : ℤ)),
    (HC P C).d _ ((q+1 : ℕ) : ℤ) t = (HC P C).iCycles _ (u-v) at h
  rw [(ComplexShape.down ℤ).prev_eq' (by simp; omega :
    (ComplexShape.down ℤ).Rel ((q+2 : ℕ) : ℤ) ((q+1 : ℕ) : ℤ))] at h
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,rfl⟩ := (tensor_coordinates P C (q+2)).1 t
  change relBd P C (q+1) (projectChains P C (q+2) s) = hVal P C (q+1) (u-v) at ht
  refine ⟨z-w-bd P.space C (q+1) s,?_,?_⟩
  · rw [map_sub,map_sub,hu,hv,← (tensor_coordinates P C (q+1)).2.2,ht,map_sub,sub_self]
  · rw [map_sub,map_sub,bd_bd,sub_zero]

end IndexGeometry.TOP05.RelativeLaws
