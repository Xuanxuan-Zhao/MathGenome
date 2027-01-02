import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfCoverBasis
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries
open HopfRestrictionSpec Finset
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {A : Tables p I} {U V : SpaceLetter p I} {D E : ℕ} {a b : I → ZMod p}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

def prod (A : Tables p I) : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p) →ₗ[ZMod p] (I → ZMod p) where
  toFun f :=
    { toFun := dualProduct A f
      map_add' := by intros; funext; simp [dualProduct,mul_add,sum_add_distrib]
      map_smul' := by intros; funext; simp [dualProduct,mul_sum,mul_left_comm] }
  map_add' := by intros; ext; simp [dualProduct,add_mul,sum_add_distrib]
  map_smul' := by intros; ext; simp [dualProduct,mul_sum,mul_assoc]

lemma prod_apply (f g : I → ZMod p) (i : I) :
    prod A f g i = ∑ j, f j * ∑ k, A.d i j k * g k := rfl

variable (ha : Hopf A)
include ha
lemma de : A.deg A.e = 0 := (ha.connected _).mpr rfl
lemma rc (i k : I) : A.d i k A.e = if i = k then 1 else 0 := by
  rw [ha.symm, de ha]; simp [ha.counit]

lemma lp (f : I → ZMod p) : prod A (pick A.e) f = f := by
  funext; simp [prod_apply,pick,ha.counit]
lemma rp (f : I → ZMod p) : prod A f (pick A.e) = f := by
  funext; simp [prod_apply,pick,rc ha]

lemma pa (f g h : I → ZMod p) : prod A (prod A f g) h = prod A f (prod A g h) := by
  funext i
  simp only [prod_apply,sum_mul,mul_sum]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext j
    rw [sum_comm]
    arg 2; ext k
    rw [sum_comm]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext j
    rw [sum_comm]
  apply sum_congr rfl; intro j _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro k _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro l _
  have e := congrArg (fun z : ZMod p => z * f j * g k * h l) (ha.coassoc i j k l)
  simpa only [sum_mul,mul_sum,mul_assoc,mul_comm,mul_left_comm] using e

lemma hm (hf : Homogeneous A D a) (hg : Homogeneous A E b) :
    Homogeneous A (D+E) (prod A a b) := by
  intro i hi
  rw [prod_apply] at hi
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hj)
  rw [← ha.cop_deg i j k (left_ne_zero_of_mul hk),hf j (left_ne_zero_of_mul hj),
    hg k (right_ne_zero_of_mul hk)]

lemma hpw (hf : Homogeneous A D a) (n : ℕ) : Homogeneous A (n*D) (power A a n) := by
  induction n with
  | zero =>
    intro i hi
    have : i = A.e := by by_contra e; simp [power,pick,e] at hi
    simp [this,de ha]
  | succ n ih => rw [Nat.succ_mul]; exact hm ha ih hf

lemma splitDeg (f : I → ZMod p) :
    f = ∑ n ∈ univ.image A.deg, component A n f := by
  funext i; simp [sum_apply,component,mem_image_of_mem A.deg (mem_univ i)]

omit ha in
lemma hc (f : I → ZMod p) (n : ℕ) : Homogeneous A n (component A n f) := by
  intro i hi; by_contra e; simp [component,e] at hi

def twist (A : Tables p I) (d : ℕ) (f : I → ZMod p) (i : I) :=
  (-1 : ZMod p)^(A.deg i*d) * f i

lemma swap (hf : Homogeneous A D a) (g : I → ZMod p) :
    prod A a g = prod A (twist A D g) a := by
  funext i
  simp only [prod_apply,mul_sum,twist]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases e : a k = 0
  · simp [e]
  rw [ha.symm i k j,hf k e,Nat.mul_comm D]
  ring

lemma twMem (hu : Coordinates A U) (d : ℕ) (hf : a ∈ U) : twist A d a ∈ U := by
  have eq : twist A d a = ∑ n ∈ univ.image A.deg,
      ((-1 : ZMod p)^(n*d)) • component A n a := by
    funext i
    simp [twist,sum_apply,component,mul_ite,mem_image_of_mem A.deg (mem_univ i)]
  rw [eq]
  exact U.sum_mem fun n _ => U.smul_mem _ (hu.graded _ _ hf)

def shift (A : Tables p I) (s : Bool) (j : I) :
    (I → ZMod p) →ₗ[ZMod p] (I → ZMod p) where
  toFun := if s then shiftL A j else shiftR A j
  map_add' := by intros; funext; cases s <;> simp [shiftL,shiftR,mul_add,sum_add_distrib]
  map_smul' := by intros; funext; cases s <;> simp [shiftL,shiftR,mul_sum,mul_left_comm]

lemma se (s : Bool) (f : I → ZMod p) : shift A s A.e f = f := by
  funext i; cases s <;> simp [shift,shiftL,shiftR,ha.left,ha.right]

lemma sm (hu : Coordinates A U) (s : Bool) (j : I) (hf : a ∈ U) :
    shift A s j a ∈ U := by cases s; exact hu.right _ _ hf; exact hu.left _ _ hf

lemma expand (i j : I) (f g : I → ZMod p) :
    shiftL A i (prod A f g) j =
    ∑ x, ∑ y, ∑ u, ∑ v, A.d i x y * A.d j u v * (-1)^(A.deg y * A.deg u) *
      shiftL A x f u * shiftL A y g v := by
  simp only [shiftL,prod_apply,mul_sum]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext k
    rw [sum_comm]
    arg 2; ext l
    arg 2; ext t
    rw [show A.m i j t * (f k * (A.d t k l * g l)) =
      A.m i j t * A.d t k l * f k * g l by ring]
  simp only [← sum_mul,ha.compat]
  simp only [sum_mul]
  conv_lhs =>
    arg 2; ext k
    rw [sum_comm]
    arg 2; ext x
    rw [sum_comm]
    arg 2; ext y
    rw [sum_comm]
    arg 2; ext u
    rw [sum_comm]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext x
    rw [sum_comm]
    arg 2; ext y
    rw [sum_comm]
    arg 2; ext u
    rw [sum_comm]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  iterate 4 apply sum_congr rfl; intro _ _
  rw [sum_comm]

def tw (A : Tables p I) (d : ℕ) : Module.End (ZMod p) (I → ZMod p) where
  toFun := twist A d
  map_add' := by intros; funext; simp [twist,mul_add]
  map_smul' := by intros; funext; simp [twist,mul_left_comm]

def term (A : Tables p I) (s : Bool) (a : I → ZMod p) (x y : I) :
    Module.End (ZMod p) (I → ZMod p) :=
  if s then (prod A).flip (shift A s y a) ∘ₗ tw A (A.deg y)
  else (prod A).flip (twist A (A.deg x) (shift A s y a))

lemma rule (s : Bool) (j : I) (f g : I → ZMod p) :
    shift A s j (prod A f g) =
    ∑ x, ∑ y, A.d j x y • term A s g x y (shift A s x f) := by
  funext i
  cases s
  · change shiftL A i (prod A f g) j = _
    rw [expand ha]
    conv_lhs =>
      arg 2; ext u
      rw [sum_comm]
      arg 2; ext x
      rw [sum_comm]
    conv_lhs =>
      rw [sum_comm]
      arg 2; ext x
      rw [sum_comm]
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,term,shift,LinearMap.flip_apply,
      LinearMap.coe_mk,AddHom.coe_mk,Bool.false_eq_true,ite_false,prod_apply,twist,mul_sum,
      shiftL,shiftR,mul_assoc,mul_left_comm,mul_comm]
  · change shiftL A j (prod A f g) i = _
    rw [expand ha]
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,term,shift,LinearMap.flip_apply,
      LinearMap.comp_apply,tw,LinearMap.coe_mk,AddHom.coe_mk,ite_true,prod_apply,twist,mul_sum,
      mul_assoc,mul_left_comm,mul_comm]

def central (p D : ℕ) : Prop := D % 2 ≠ 1 ∨ p = 2

omit ha in
lemma sign (hc' : central p D) (n : ℕ) : (-1 : ZMod p)^(D*n) = 1 := by
  rw [pow_mul]
  suffices (-1 : ZMod p)^D = 1 by simp [this]
  rcases hc' with h|rfl
  · have eq : D = 2*(D/2) := by omega
    rw [eq,pow_mul]; simp
  · rw [show (-1 : ZMod 2) = 1 by decide]; simp

omit ha in
lemma fixed (hf : Homogeneous A D a) (h : central p D) (n : ℕ) :
    twist A n a = a := by
  funext i
  by_cases e : a i = 0
  · simp [twist,e]
  simp [twist,hf i e,sign h]

lemma comm (hf : Homogeneous A D a) (h : central p D) (f : I → ZMod p) :
    prod A a f = prod A f a := by
  rw [swap ha hf]
  congr 2
  funext i; simp [twist,Nat.mul_comm _ D,sign h]

lemma tw_prod (hf : Homogeneous A D a) (h : central p D) (f : I → ZMod p) (n : ℕ) :
    twist A n (prod A f a) = prod A (twist A n f) a := by
  funext i
  simp only [twist,prod_apply,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases e : a k = 0
  · simp [e]
  by_cases t : A.d i j k = 0
  · simp [t]
  rw [← ha.cop_deg i j k t,hf k e,Nat.add_mul,pow_add,sign h]
  ring

abbrev Rows (p : ℕ) (I : Type) := I → I → ZMod p
def mainOp (A : Tables p I) (a : I → ZMod p) : Module.End (ZMod p) (Rows p I) :=
  LinearMap.pi fun j => (prod A).flip a ∘ₗ LinearMap.proj j
def restOp (A : Tables p I) (s : Bool) (a : I → ZMod p) : Module.End (ZMod p) (Rows p I) :=
  LinearMap.pi fun j => ∑ x, ∑ y ∈ univ.erase A.e,
    A.d j x y • (term A s a x y ∘ₗ LinearMap.proj x)
def rows (A : Tables p I) (s : Bool) (f : I → ZMod p) : Rows p I :=
  fun j => shift A s j f

omit ha in
lemma rest (s : Bool) (z : Rows p I) (j : I) :
    restOp A s a z j = ∑ x, ∑ y ∈ univ.erase A.e,
      A.d j x y • term A s a x y (z x) := by
  simp [restOp,LinearMap.sum_apply]

lemma op_rule (hf : Homogeneous A D a) (h : central p D) (s : Bool) (f : I → ZMod p) :
    rows A s (prod A f a) = (mainOp A a + restOp A s a) (rows A s f) := by
  funext j
  change shift A s j _ = prod A (shift A s j f) a + restOp A s a (rows A s f) j
  rw [rule ha,rest]
  have e : ∀ x z, term A s a x A.e z = prod A z a := by
    intro x z
    cases s
    · change prod A z (twist A _ (shift A false A.e a)) = _
      rw [se ha,fixed hf h]
    · change prod A (twist A (A.deg A.e) z) (shift A true A.e a) = _
      rw [se ha,de ha,show twist A 0 z = z by funext; simp [twist]]
  conv_lhs =>
    arg 2; ext x
    rw [← add_sum_erase _ _ (mem_univ A.e),e,rc ha]
  simp [sum_add_distrib,rows]

lemma commute_op (hf : Homogeneous A D a) (h : central p D) (s : Bool) :
    Commute (mainOp A a) (restOp A s a) := by
  change mainOp A a * restOp A s a = restOp A s a * mainOp A a
  apply LinearMap.ext
  intro z
  funext j
  change (prod A).flip a (restOp A s a z j) = restOp A s a (mainOp A a z) j
  rw [rest,rest]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  congr 1
  change prod A (term A s a x y (z x)) a = term A s a x y (prod A (z x) a)
  cases s <;> simp only [term,Bool.false_eq_true,ite_false,ite_true,LinearMap.comp_apply,
    LinearMap.flip_apply,show ∀ n f, tw A n f = twist A n f from fun _ _ => rfl,tw_prod ha hf h,
    pa ha,comm ha hf h]

lemma unitShift (s : Bool) (j : I) (hj : j ≠ A.e) :
    shift A s j (pick A.e) = 0 := by
  have z : A.deg j ≠ 0 := mt (ha.connected _).mp hj
  funext i
  have l : A.m j i A.e = 0 := by
    by_contra e; have := ha.mul_deg _ _ _ e; rw [de ha] at this; omega
  have r : A.m i j A.e = 0 := by
    by_contra e; have := ha.mul_deg _ _ _ e; rw [de ha] at this; omega
  cases s <;> simp [shift,shiftL,shiftR,pick,l,r]

lemma frob [hp : Fact p.Prime] (hu : Coordinates A U) (hf : Homogeneous A D a)
    (h : central p D) (s : Bool) (t : ∀ j, j ≠ A.e → shift A s j a ∈ U)
    (j : I) (hj : j ≠ A.e) : shift A s j (power A a p) ∈ U := by
  let : Nonempty I := ⟨A.e⟩
  let : CharP (Module.End (ZMod p) (Rows p I)) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) _) p hp.out.ne_zero
  let z := rows A s (pick A.e)
  have e (n : ℕ) : rows A s (power A a n) = ((mainOp A a + restOp A s a)^n) z := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      change rows A s (prod A (power A a n) a) = _
      rw [op_rule ha hf h,ih,pow_succ']; rfl
  have m (n : ℕ) : (mainOp A a ^ n) z j = 0 := by
    induction n with
    | zero => rw [pow_zero]; exact unitShift ha s j hj
    | succ n ih =>
      rw [pow_succ']
      change (prod A).flip a ((mainOp A a ^ n) z j) = _
      rw [ih,map_zero]
  have r (n : ℕ) (k : I) : (restOp A s a ^ n) z k ∈ U := by
    induction n generalizing k with
    | zero => rw [pow_zero]; exact sm ha hu s k hu.unit
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,rest]
      refine U.sum_mem fun x _ => U.sum_mem fun y hy => U.smul_mem _ ?_
      have ty := t y (mem_erase.mp hy).1
      cases s
      · exact hu.mul _ _ (ih x) (twMem ha hu _ ty)
      · exact hu.mul _ _ (twMem ha hu _ (ih x)) ty
  change rows A s (power A a p) j ∈ U
  rw [e,add_pow_char_of_commute p (commute_op ha hf h s),LinearMap.add_apply,Pi.add_apply,m,zero_add]
  exact r _ _

lemma single0 (hf : Homogeneous A 0 a) : a = a A.e • pick A.e := by
  funext i
  by_cases e : i = A.e
  · simp [pick,e]
  have z : a i = 0 := by by_contra h; exact e ((ha.connected i).mp (hf i h))
  simp [pick,e,z]

lemma shifted (hf : Homogeneous A D a) (s : Bool) (j : I) :
    Homogeneous A (D - A.deg j) (shift A s j a) := by
  intro i hi
  cases s
  · change (∑ k, A.m i j k * a k) ≠ 0 at hi
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hi
    have := ha.mul_deg _ _ _ (left_ne_zero_of_mul hk)
    rw [hf _ (right_ne_zero_of_mul hk)] at this; omega
  · change (∑ k, A.m j i k * a k) ≠ 0 at hi
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hi
    have := ha.mul_deg _ _ _ (left_ne_zero_of_mul hk)
    rw [hf _ (right_ne_zero_of_mul hk)] at this; omega

structure Outside (A : Tables p I) (U V : SpaceLetter p I) (D : ℕ) (a : I → ZMod p) : Prop where
  hom : Homogeneous A D a
  mem : a ∈ V
  out : a ∉ U

structure Good (A : Tables p I) (U V : SpaceLetter p I) (D : ℕ) (a : I → ZMod p)
    : Prop extends Outside A U V D a where
  tr : ∀ s j, j ≠ A.e → shift A s j a ∈ U

omit ha in
lemma Outside.bound (o : Outside A U V D a) : D ∈ univ.image A.deg := by
  by_contra hn
  refine o.out ?_
  have e : a = 0 := by
    funext i
    by_contra h
    exact hn (mem_image.mpr ⟨i,mem_univ _,o.hom i h⟩)
  rw [e]; exact U.zero_mem

lemma Outside.pos (hu : Coordinates A U) (o : Outside A U V D a) : 0 < D := by
  by_contra! h
  have : D = 0 := by omega
  subst D
  exact o.out ((single0 ha o.hom).symm ▸ U.smul_mem (a A.e) hu.unit : a ∈ U)

lemma good_exists (ex : Extension A U V) : ∃ D a, Good A U V D a := by
  classical
  let S := (univ.image A.deg).filter fun d => ∃ f, Outside A U V d f
  have ne : S.Nonempty := by
    by_contra h
    apply ex.lt.not_ge
    intro f hf
    rw [splitDeg ha f]
    apply U.sum_mem
    intro n hn
    by_contra ho
    exact h ⟨n,mem_filter.mpr ⟨hn,component A n f,hc _ _,ex.large.graded _ _ hf,ho⟩⟩
  obtain ⟨f,o⟩ := (mem_filter.mp (S.min'_mem ne)).2
  refine ⟨_,f,o,?_⟩
  intro s j hj
  by_contra ho
  have u : Outside A U V (S.min' ne - A.deg j) (shift A s j f) :=
    ⟨shifted ha o.hom s j,sm ha ex.large s j o.mem,ho⟩
  have := S.min'_le _ (mem_filter.mpr ⟨u.bound,_,u⟩)
  have := o.pos ha ex.small
  have := mt (ha.connected j).mp hj
  omega

omit ha in
lemma pwMem (hu : Coordinates A U) (hf : a ∈ U) (n : ℕ) : power A a n ∈ U := by
  induction n with
  | zero => exact hu.unit
  | succ n ih => exact hu.mul _ _ ih hf

lemma oddSquare [hp : Fact p.Prime] (hf : Homogeneous A D a)
    (h : ¬ central p D) : power A a 2 = 0 := by
  unfold central at h
  push Not at h
  have hn : (2 : ZMod p) ≠ 0 := by
    have hh : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm h.2)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hh)
  have e : twist A D a = -a := by
    funext i
    by_cases z : a i = 0
    · simp [twist,z]
    have od : Odd D := Nat.odd_iff.mpr h.1
    simp [twist,hf i z,(od.mul od).neg_one_pow]
  have t := swap ha hf a
  rw [e,map_neg,LinearMap.neg_apply] at t
  change prod A (prod A (pick A.e) a) a = _
  rw [lp ha]
  funext i
  have u := congrFun t i
  change prod A a a i = -prod A a a i at u
  apply mul_left_cancel₀ hn
  rw [two_mul,Pi.zero_apply,mul_zero]
  exact eq_neg_iff_add_eq_zero.mp u

def height (p D : ℕ) := if D % 2 = 1 ∨ p = 2 then 2 else p

lemma chooseGood [hp : Fact p.Prime] (ex : Extension A U V) :
    ∃ D a, Good A U V D a ∧ power A a (height p D) ∈ U := by
  classical
  let S := (univ.image A.deg).filter fun d => ∃ f, Good A U V d f
  obtain ⟨d,f,o⟩ := good_exists ha ex
  have ne : S.Nonempty := ⟨d,mem_filter.mpr ⟨o.bound,_,o⟩⟩
  obtain ⟨a,g⟩ := (mem_filter.mp (S.max'_mem ne)).2
  refine ⟨_,a,g,?_⟩
  by_cases h : central p (S.max' ne)
  · have he : height p (S.max' ne) = p := by unfold height; unfold central at h; split <;> tauto
    rw [he]
    by_contra hn
    have u : Good A U V (p*S.max' ne) (power A a p) :=
      ⟨⟨hpw ha g.hom _,pwMem ex.large g.mem _,hn⟩,fun s => frob ha ex.small g.hom h s (g.tr s)⟩
    have le := S.le_max' _ (mem_filter.mpr ⟨u.bound,_,u⟩)
    exact (not_lt_of_ge le) (lt_mul_of_one_lt_left (g.pos ha ex.small) hp.out.one_lt)
  · have he : height p (S.max' ne) = 2 := by unfold height; unfold central at h; split <;> tauto
    rw [he,oddSquare ha g.hom h]; exact U.zero_mem

def evalP (A : Tables p I) (U : SpaceLetter p I) (a : I → ZMod p) (h : ℕ) :
    (Fin h → U) →ₗ[ZMod p] (I → ZMod p) :=
  ∑ j : Fin h, (prod A).flip (power A a j.val) ∘ₗ U.subtype ∘ₗ LinearMap.proj j

abbrev W (A : Tables p I) (U : SpaceLetter p I) (a : I → ZMod p) (h : ℕ) :=
  LinearMap.range (evalP A U a h)

variable {h : ℕ} {f g : I → ZMod p}
omit ha in
lemma eval_eq (c : Fin h → U) :
    evalP A U a h c = ∑ j, prod A (c j).val (power A a j.val) := by
  simp [evalP,LinearMap.sum_apply]

omit ha in
lemma mon {n : ℕ} (hn : n < h) (hb : b ∈ U) :
    prod A b (power A a n) ∈ W A U a h := by
  refine ⟨fun i => if i = (⟨n,hn⟩ : Fin h) then ⟨b,hb⟩ else 0,?_⟩
  rw [eval_eq,sum_eq_single (⟨n,hn⟩ : Fin h)]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma base (hh : 0 < h) : U ≤ W A U a h := by
  intro b hb
  simpa only [power,rp ha] using (mon (A := A) (a := a) hh hb)

lemma wgrade (hu : Coordinates A U) (hf : Homogeneous A D a)
    (d : ℕ) (hf' : f ∈ W A U a h) : component A d f ∈ W A U a h := by
  let C : Module.End (ZMod p) (I → ZMod p) :=
    { toFun := component A d
      map_add' := by intros; funext; simp [component]; split <;> simp
      map_smul' := by intros; funext; simp [component] }
  obtain ⟨c,rfl⟩ := hf'
  change C _ ∈ _
  rw [eval_eq,map_sum]
  apply Submodule.sum_mem; intro j _
  rw [splitDeg ha (c j).val,map_sum,LinearMap.sum_apply,map_sum]
  apply Submodule.sum_mem; intro n _
  have t := hm ha (hc (A := A) (c j).val n) (hpw ha hf j.val)
  generalize eq : prod A (component A n (c j).val) (power A a j.val) = z at *
  have e : C z = if n + j.val*D = d then z else 0 := by
    funext i
    change component A d z i = _
    by_cases hi : z i = 0
    · simp [component,hi,ite_apply]
    simp [component,t i hi,ite_apply]
  rw [e]; split
  · rw [← eq]; exact mon j.isLt (hu.graded _ _ (c j).property)
  · exact Submodule.zero_mem _

lemma wtw (hu : Coordinates A U) (hf : Homogeneous A D a)
    (d : ℕ) (hf' : f ∈ W A U a h) : twist A d f ∈ W A U a h := by
  have eq : twist A d f = ∑ n ∈ univ.image A.deg,
      ((-1 : ZMod p)^(n*d)) • component A n f := by
    funext i
    simp [twist,sum_apply,component,mul_ite,mem_image_of_mem A.deg (mem_univ i)]
  rw [eq]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (wgrade ha hu hf _ hf')

lemma wleft (hu : Coordinates A U) (hb : b ∈ U) (hf : f ∈ W A U a h) :
    prod A b f ∈ W A U a h := by
  obtain ⟨c,rfl⟩ := hf
  rw [eval_eq,map_sum]
  apply Submodule.sum_mem; intro j _
  rw [← pa ha]
  exact mon j.isLt (hu.mul _ _ hb (c j).property)

lemma wright (hu : Coordinates A U) (hf : Homogeneous A D a)
    (hb : b ∈ U) (hg : g ∈ W A U a h) : prod A g b ∈ W A U a h := by
  rw [splitDeg ha b,map_sum]
  apply Submodule.sum_mem; intro n _
  have t := swap ha (hc (A := A) b n) (twist A n g)
  have e : twist A n (twist A n g) = g := by
    funext i
    unfold twist; rw [← mul_assoc,← pow_add,← two_mul,pow_mul]
    simp
  rw [e] at t
  rw [← t]
  exact wleft ha hu (hu.graded n _ hb) (wtw ha hu hf n hg)

lemma wa (hu : Coordinates A U) (rel : power A a h ∈ U) (hf : f ∈ W A U a h) :
    prod A f a ∈ W A U a h := by
  obtain ⟨c,rfl⟩ := hf
  rw [eval_eq,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem; intro j _
  rw [pa ha]
  change prod A _ (power A a (j.val+1)) ∈ _
  rcases Nat.eq_or_lt_of_le j.isLt with e|e
  · change j.val + 1 = h at e; rw [e]; exact base ha (Nat.zero_lt_of_lt j.isLt) (hu.mul _ _ (c j).property rel)
  · exact mon e (c j).property

lemma wmul (hu : Coordinates A U) (rel : power A a h ∈ U) (hf : Homogeneous A D a)
    (hg : g ∈ W A U a h) (hf' : f ∈ W A U a h) : prod A g f ∈ W A U a h := by
  obtain ⟨c,rfl⟩ := hf'
  rw [eval_eq,map_sum]
  apply Submodule.sum_mem; intro j _
  rw [← pa ha]
  suffices ∀ n, prod A (prod A g (c j).val) (power A a n) ∈ W A U a h from this _
  intro n
  induction n with
  | zero => rw [power,rp ha]; exact wright ha hu hf (c j).property hg
  | succ n ih =>
    change prod A _ (prod A (power A a n) a) ∈ _
    rw [← pa ha]; exact wa ha hu rel ih

lemma wcoords (ex : Extension A U V) (o : Good A U V D a)
    (hh : 1 < h) (rel : power A a h ∈ U) : Coordinates A (W A U a h) := by
  have hu := ex.small
  have le : U ≤ W A U a h := base ha (by omega)
  have ua : a ∈ W A U a h := by
    have t := mon (A := A) (a := a) hh hu.unit
    change prod A (pick A.e) (prod A (pick A.e) a) ∈ _ at t
    rwa [lp ha,lp ha] at t
  have tr (s : Bool) (j : I) (f : I → ZMod p) (hf : f ∈ W A U a h) :
      shift A s j f ∈ W A U a h := by
    obtain ⟨c,rfl⟩ := hf
    rw [eval_eq,map_sum]
    apply Submodule.sum_mem; intro i _
    suffices ∀ n j, shift A s j (prod A (c i).val (power A a n)) ∈ W A U a h from this _ _
    intro n
    induction n with
    | zero => intro k; rw [power,rp ha]; exact le (sm ha hu s k (c i).property)
    | succ n ih =>
      intro k
      change shift A s k (prod A _ (prod A (power A a n) a)) ∈ _
      rw [← pa ha,rule ha]
      refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
      have t : shift A s y a ∈ W A U a h := by
        by_cases e : y = A.e
        · rw [e,se ha]; exact ua
        exact le (o.tr s y e)
      cases s
      · exact wmul ha hu rel o.hom (ih x) (wtw ha hu o.hom _ t)
      · exact wmul ha hu rel o.hom (wtw ha hu o.hom _ (ih x)) t
  exact ⟨le hu.unit,fun d _ => wgrade ha hu o.hom d,
    fun _ _ => wmul ha hu rel o.hom,tr true,tr false⟩

lemma span_eq (ex : Extension A U V) (o : Good A U V D a)
    (hh : 1 < h) (rel : power A a h ∈ U) : W A U a h = V := by
  have le : W A U a h ≤ V := by
    rintro _ ⟨c,rfl⟩
    rw [eval_eq]
    exact V.sum_mem fun j _ => ex.large.mul _ _ (ex.lt.le (c j).property) (pwMem ex.large o.mem _)
  by_contra e
  have t := mon (A := A) (a := a) hh ex.small.unit
  change prod A (pick A.e) (prod A (pick A.e) a) ∈ _ at t
  rw [lp ha,lp ha] at t
  exact o.out (ex.cover _ (wcoords ha ex o hh rel) (base ha (by omega)) (lt_of_le_of_ne le e) t)

/-- Agreement through degree D. -/
def Agree (A : Tables p I) (D : ℕ) (f g : I → ZMod p) :=
  ∀ i, A.deg i ≤ D → f i = g i

def Diff (A : Tables p I) (U : SpaceLetter p I) (D : ℕ) (a f g : I → ZMod p) :=
  ∀ j, ∃ u ∈ U, Agree A D (shiftL A j f) (u + g j • a)

lemma agrees_mul (e : Agree A D f g) (b : I → ZMod p) :
    Agree A D (prod A f b) (prod A g b) := by
  intro i hi
  simp only [prod_apply,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases z : A.d i j k = 0
  · simp [z]
  have := ha.cop_deg _ _ _ z
  rw [e j (by omega)]

lemma agrees_const (hf : Homogeneous A D a) (f : I → ZMod p) :
    Agree A D (prod A f a) (f A.e • a) := by
  have t : f A.e • a = prod A (f A.e • pick A.e) a := by
    rw [map_smul,LinearMap.smul_apply,lp ha]
  rw [t]
  intro i hi
  simp only [prod_apply,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases z : A.d i j k = 0
  · simp [z]
  by_cases w : a k = 0
  · simp [w]
  have := ha.cop_deg _ _ _ z
  have := hf k w
  have e := (ha.connected j).mp (by omega)
  simp [pick,e]

lemma agrees_right (hf : Homogeneous A D a) (f : I → ZMod p) :
    Agree A D (prod A a f) (f A.e • a) := by
  rw [swap ha hf]
  simpa only [show twist A D f A.e = f A.e by simp [twist,de ha]] using
    agrees_const ha hf (twist A D f)

lemma atUnit (j : I) (f : I → ZMod p) : shiftL A j f A.e = f j := by
  simp [shiftL,ha.right]

lemma diff_step (hu : Coordinates A U) (o : Good A U V D a)
    (df : Diff A U D a f g) (cen : central p D ∨ g = 0) :
    Diff A U D a (prod A f a) (f + prod A g a) := by
  intro j
  choose u um ue using df
  let r (x y : I) := if y = A.e then (0 : I → ZMod p) else
    prod A (twist A (A.deg y) (u x)) (shiftL A y a)
  have rm (x y : I) : r x y ∈ U := by
    unfold r; split
    · exact U.zero_mem
    · exact hu.mul _ _ (twMem ha hu _ (um x)) (o.tr true y (by assumption))
  refine ⟨∑ x, ∑ y, A.d j x y • r x y,
    U.sum_mem (fun x _ => U.sum_mem fun y _ => U.smul_mem _ (rm x y)),?_⟩
  have iden : f + prod A g a = fun k => ∑ x, ∑ y,
      A.d k x y * ((if y = A.e then f x else 0) + g x * a y) := by
    funext k
    simp [mul_add,sum_add_distrib,mul_ite,rc ha,prod_apply,mul_sum,mul_left_comm]
  rw [iden]
  change Agree A D (shift A true j (prod A f a)) _
  rw [rule ha]
  intro i hi
  simp only [sum_smul,Pi.add_apply,sum_apply,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_add]
  congr 1
  change prod A (twist A (A.deg y) (shiftL A x f)) (shiftL A y a) i = _
  by_cases e : y = A.e
  · subst y
    have z : a A.e = 0 := by
      by_contra hn
      have := o.hom _ hn
      rw [de ha] at this
      have := o.pos ha hu
      omega
    have l : shiftL A A.e a = a := se ha true _
    rw [l,de ha,show twist A 0 (shiftL A x f) = shiftL A x f by funext; simp [twist],
      agrees_const ha o.hom _ i hi,atUnit ha]
    simp [r,z]
  have t : Agree A D (twist A (A.deg y) (shiftL A x f))
      (twist A (A.deg y) (u x) + g x • a) := by
    intro k hk
    simp only [twist,ue x k hk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add]
    rcases cen with c|rfl
    · rw [mul_left_comm _ (g x)]
      exact congrArg (_ + g x * ·) (congrFun (fixed o.hom c (A.deg y)) k)
    · simp
  rw [agrees_mul ha t _ i hi,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,agrees_right ha o.hom _ i hi,atUnit ha]
  simp [r,e,mul_assoc]

omit ha in
lemma diff_base (hu : Coordinates A U) (hb : b ∈ U) : Diff A U D a b 0 := by
  intro j
  exact ⟨_,hu.left j b hb,by intro i _; simp⟩

omit ha in
lemma diff_add {f' g' : I → ZMod p} (h₁ : Diff A U D a f g) (h₂ : Diff A U D a f' g') :
    Diff A U D a (f+f') (g+g') := by
  intro j
  obtain ⟨u,um,ue⟩ := h₁ j
  obtain ⟨v,vm,ve⟩ := h₂ j
  refine ⟨_,U.add_mem um vm,?_⟩
  intro i hi
  change shift A true j (f+f') i = _
  rw [map_add,Pi.add_apply]
  change shiftL A j f i + shiftL A j f' i = _
  rw [ue i hi,ve i hi]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul]
  ring

omit ha in
lemma diff_sum {J : Type} [Fintype J] (F G : J → I → ZMod p)
    (e : ∀ j, Diff A U D a (F j) (G j)) :
    Diff A U D a (∑ j, F j) (∑ j, G j) := by
  classical
  induction (univ : Finset J) using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    intro j; exact ⟨_,U.zero_mem,by intro i _; simp [shiftL]⟩
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact diff_add (e j) ih

lemma diff_power (hu : Coordinates A U) (o : Good A U V D a)
    (hb : b ∈ U) (n : ℕ) (hn : n+1 < height p D) :
    Diff A U D a (prod A b (power A a (n+1)))
      (((n+1 : ℕ) : ZMod p) • prod A b (power A a n)) := by
  induction n with
  | zero =>
    have t := diff_step ha hu o (diff_base (D := D) (a := a) hu hb) (.inr rfl)
    change Diff A U D a (prod A b (prod A (pick A.e) a))
      (((0+1 : ℕ) : ZMod p) • prod A b (pick A.e))
    simpa [lp ha,rp ha] using t
  | succ n ih =>
    have cen : central p D := by
      unfold height at hn
      split at hn
      · omega
      · unfold central; tauto
    have t := diff_step ha hu o (ih (by omega)) (.inl cen)
    rw [map_smul,LinearMap.smul_apply,pa ha,pa ha] at t
    rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm (_ • _)]
    exact t

lemma diff_zero [Fact p.Prime] (hu : Coordinates A U) (o : Good A U V D a)
    (df : Diff A U D a f g) (z : f = 0) : g = 0 := by
  subst f
  funext j
  obtain ⟨u,um,ue⟩ := df j
  have eq : component A D u = -(g j • a) := by
    funext i
    by_cases e : A.deg i = D
    · have t := ue i e.le
      simp [shiftL] at t
      simp [component,e,eq_neg_iff_add_eq_zero, t.symm]
    have zero : a i = 0 := by by_contra h; exact e (o.hom i h)
    simp [component,e,zero]
  have mem := hu.graded D u um
  rw [eq,Submodule.neg_mem_iff] at mem
  by_contra ne
  apply o.out
  have hn : g j ≠ 0 := ne
  simpa [inv_smul_smul₀ hn] using U.smul_mem (g j)⁻¹ mem

lemma independent [hp : Fact p.Prime] (hu : Coordinates A U) (o : Good A U V D a)
    (hh : h ≤ height p D) (c : Fin h → U) (z : evalP A U a h c = 0) : c = 0 := by
  induction h with
  | zero => funext j; exact Fin.elim0 j
  | succ n ih =>
    let d : Fin n → U := fun j => ((j.val+1 : ℕ) : ZMod p) • c j.succ
    have df : Diff A U D a (evalP A U a (n+1) c) (evalP A U a n d) := by
      rw [eval_eq,Fin.sum_univ_succ,eval_eq,← zero_add (∑ j : Fin n, prod A (d j).val (power A a j.val))]
      apply diff_add
      · exact diff_base hu (hu.mul _ _ (c 0).property hu.unit)
      apply diff_sum
      intro j
      simp only [d,Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply]
      exact diff_power ha hu o (c j.succ).property j.val (by omega)
    have dz := ih (by omega) d (diff_zero ha hu o df z)
    have tail (j : Fin n) : c j.succ = 0 := by
      have le : height p D ≤ p := by
        unfold height; split
        · exact hp.out.two_le
        · exact le_rfl
      have nz : ((j.val+1 : ℕ) : ZMod p) ≠ 0 :=
        mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      exact (smul_eq_zero.mp (show ((j.val+1 : ℕ) : ZMod p) • c j.succ = 0 from congrFun dz j)).resolve_left nz
    rw [eval_eq,Fin.sum_univ_succ] at z
    simp [tail,power,rp ha] at z
    funext j
    refine Fin.cases ?_ (fun k => tail k) j
    exact z

omit ha in
theorem coverBasis :
    ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
      (A : Tables p I), Hopf A → ∀ U V, Extension A U V → Nonempty (Generator A U V) := by
  intro p hp I _ _ A ha U V ex
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,a,o,rel⟩ := chooseGood ha ex
  have hh : 1 < height p D := by unfold height; split; decide; exact hp.one_lt
  refine ⟨⟨D,a,height p D,rfl,o.pos ha ex.small,o.hom,o.mem,o.out,o.tr true,o.tr false,rel,?_⟩⟩
  intro f hf
  rw [← span_eq ha ex o hh rel] at hf
  obtain ⟨c,hc⟩ := hf
  refine ⟨c,?_,?_⟩
  · rw [eval_eq] at hc; exact hc
  intro b hb
  have eb : evalP A U a (height p D) b = f := by rw [eval_eq]; exact hb
  exact sub_eq_zero.mp (independent ha ex.small o le_rfl (b-c) (by rw [map_sub,eb,hc,sub_self]))

end IndexGeometry.TOP05.HopfSeries
