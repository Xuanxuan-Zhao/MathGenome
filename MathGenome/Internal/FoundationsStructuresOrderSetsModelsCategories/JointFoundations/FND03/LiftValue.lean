import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LiftValue
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Find

noncomputable section
namespace JointFoundations.FND03.Valued
namespace Lift
open Polynomial
variable {K L : Type*} [Field K] [Field L]
  {A : ValuationSubring K} {B : ValuationSubring L}
  {a : K → Residue A} {b : L → Residue B}

def acHom (ha : IsAngularComponent A a) : K →*₀ Residue A where
  toFun := a
  map_zero' := ha.2.2
  map_one' := by simpa using ha.2.1 1
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, ha.2.2]
    by_cases hy : y = 0
    · simp [hy, ha.2.2]
    exact ha.1 x y hx hy

lemma acUnit (ha : IsAngularComponent A a) {x : K} (hx : value A x = 0) :
    a x = residue A x := by
  let z : A := ⟨x,(mem_iff_value_nonneg A x).mpr hx.ge⟩
  obtain ⟨u, hu⟩ := (isUnit_iff_value_zero A z).mpr hx
  change a z = residue A z
  rw [← hu, residue_integral]
  exact ha.2.1 u

lemma valuePower (A : ValuationSubring K) {x : K} {g : Gamma A}
    (hx : value A x = ↑g) (n : ℕ) : value A (x^n) = ↑(n • g) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,value_mul,ih,hx,succ_nsmul,WithTop.coe_add]

lemma normalized (ha : IsAngularComponent A a) (g : Gamma A) :
    ∃ x : K, value A x = ↑g ∧ a x = 1 := by
  obtain ⟨z,rfl⟩ := finiteValue_surjective A g
  obtain ⟨u,hu⟩ := residue_surj A (a z)
  have hn : a z ≠ 0 := (_root_.map_ne_zero (acHom ha)).mpr z.ne_zero
  have hv := (residue_ne_zero_iff A u).mp (by rwa [hu])
  refine ⟨z / u, by rw [value_div, hv, sub_zero, value_unit], ?_⟩
  change acHom ha _ = _
  rw [map_div₀]
  change a z / a u = _
  rw [acUnit ha hv, hu, div_self hn]

lemma finite {x : K} (A : ValuationSubring K) (hx : x ≠ 0) :
    ∃ g : Gamma A, value A x = ↑g :=
  ⟨_, value_unit A (Units.mk0 x hx)⟩

lemma neZeroOfValue {x : K} {g : Gamma A} (h : value A x = ↑g) : x ≠ 0 := by
  intro e
  simp [e] at h

lemma valueQuotient (A : ValuationSubring K) {x y : K} {g d : Gamma A}
    (hx : value A x = ↑g) (hy : value A y = ↑d) :
    value A (x/y) = ↑(g-d) := by
  rw [value_div,hx,hy,WithTop.LinearOrderedAddCommGroup.coe_sub]

/-- Correct a normalized representative by a root with residue one. -/
lemma correct [CharZero (Residue A)] (hA : Henselian A) (ha : IsAngularComponent A a)
    {n : ℕ} (hn : n ≠ 0) {g : Gamma A} {c : K}
    (hc : value A c = ↑(n • g)) (hac : a c = 1) :
    ∃ x : K, value A x = ↑g ∧ a x = 1 ∧ x^n = c := by
  obtain ⟨z,hz,haz⟩ := normalized ha g
  have hv : value A (z^n/c) = 0 := by rw [valueQuotient A (valuePower A hz n) hc, sub_self, WithTop.coe_zero]
  let t : A := ⟨_, (mem_iff_value_nonneg A _).mpr hv.ge⟩
  have ht : IsLocalRing.residue A t = 1 := by
    rw [← residue_integral, ← acUnit ha hv]
    change acHom ha (z^n/c) = 1
    rw [map_div₀,map_pow]
    change a z ^ n / a c = 1
    simp [haz,hac]
  obtain ⟨u,hu,he⟩ := hA (X^n - C t) 1 (by simp [ht])
    (by simp [derivative_X_pow, hn])
  have hr : residue A u = 1 := (residue_integral A u).trans hu
  have vu := (residue_ne_zero_iff A u).mp (by simp [hr])
  refine ⟨z/u, by rw [value_div,vu,sub_zero,hz], ?_, ?_⟩
  · change acHom ha _ = _
    rw [map_div₀]
    change a z / a u = _
    simp [acUnit ha vu, hr, haz]
  · have e : u^n = t := by simpa [sub_eq_zero] using he
    have ee : (u : K)^n = z^n/c := by
      simpa using congrArg A.subtype e
    rw [div_pow,ee,div_div_eq_mul_div,mul_div_cancel_left₀ _ (pow_ne_zero n (neZeroOfValue hz))]

lemma dominant (ha : IsAngularComponent A a) {x y : K} (h : value A x < value A y) :
    value A (x+y) = value A x ∧ a (x+y) = a x := by
  have he := (value_add_eq_min A x y h.ne).trans (min_eq_left h.le)
  obtain ⟨g,hg,_⟩ := WithTop.lt_iff_exists_coe.mp h
  have hv : value A ((x+y)/x) = 0 := by
    rw [valueQuotient A (he.trans hg) hg,sub_self,WithTop.coe_zero]
  have hp : 0 < value A (y/x) := by
    by_cases hy : y = 0
    · simp [hy]
    obtain ⟨d,hd⟩ := finite A hy
    rw [valueQuotient A hd hg, ← WithTop.coe_zero,WithTop.coe_lt_coe,sub_pos]
    simpa [hg,hd] using h
  let u : A := ⟨_, (mem_iff_value_nonneg A _).mpr hv.ge⟩
  have hr := (residue_eq_iff A u 1).mpr (by
    change 0 < value A ((x+y)/x - 1)
    rw [add_div,div_self (neZeroOfValue hg),add_sub_cancel_left]
    exact hp)
  have hu : a ((x+y)/x) = 1 := (acUnit ha hv).trans (hr.trans (residue_arithmetic A).2.1)
  refine ⟨he, ?_⟩
  calc
    a (x+y) = acHom ha (((x+y)/x)*x) := by rw [div_mul_cancel₀ _ (neZeroOfValue hg)]; rfl
    _ = a x := by rw [map_mul,show acHom ha ((x+y)/x) = 1 from hu,one_mul]; rfl
lemma least (ha : IsAngularComponent A a) (p : ℕ → K) (S : Finset ℕ)
    (i : ℕ) (hi : i ∈ S) (h : ∀ j ∈ S, i ≠ j → value A (p i) < value A (p j)) :
    value A (∑ j ∈ S, p j) = value A (p i) ∧ a (∑ j ∈ S, p j) = a (p i) := by
  rw [← Finset.add_sum_erase S p hi]
  by_cases h0 : S.erase i = ∅
  · simp [h0]
  apply dominant ha
  have aux : ∀ T : Finset ℕ, T ⊆ S.erase i → value A (p i) < value A (∑ j ∈ T, p j) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty,value_zero]
      by_cases ht : (S.erase i).Nonempty
      · obtain ⟨j,hj⟩ := ht
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
        exact (h j hm hne.symm).trans_le le_top
      · exact (h0 (Finset.not_nonempty_iff_eq_empty.mp ht)).elim
    | @insert j T hj ih =>
      intro hT
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp (hT (Finset.mem_insert_self j T))
      rw [Finset.sum_insert hj]
      exact (lt_min (h j hm hne.symm) (ih (Finset.subset_insert _ _ |>.trans hT))).trans_le
        (value_add_ge A _ _)
  exact aux _ le_rfl

variable {r : Residue A →+* Residue B} {s : Gamma A →+ Gamma B}

def Good (a : K → Residue A) (b : L → Residue B) (r : Residue A →+* Residue B)
    (s : Gamma A →+ Gamma B) (x : K) (y : L) : Prop :=
  value B y = WithTop.map s (value A x) ∧ b y = r (a x)

lemma Good.zero (ha : IsAngularComponent A a) (hb : IsAngularComponent B b) :
    Good a b r s 0 0 := by simp [Good,ha.2.2,hb.2.2]

lemma Good.zeroIff {x : K} {y : L} (h : Good a b r s x y) : y = 0 ↔ x = 0 := by
  rw [← value_eq_top_iff B, h.1, WithTop.map_eq_top_iff, value_eq_top_iff]

lemma Good.div (ha : IsAngularComponent A a) (hb : IsAngularComponent B b)
    {x u : K} {y v : L} (h : Good a b r s x y) (k : Good a b r s u v) :
    Good a b r s (x/u) (y/v) := by
  constructor
  · rw [value_div,value_div,h.1,k.1,sub_eq_add_neg,sub_eq_add_neg,WithTop.map_add]
    congr 1
    cases value A u with
    | top => rfl
    | coe d => simp [← WithTop.LinearOrderedAddCommGroup.coe_neg]
  · change acHom hb _ = r (acHom ha _)
    rw [map_div₀,map_div₀,map_div₀]
    exact congrArg₂ (· / ·) h.2 k.2

variable {E : Subfield K} {f : E →+* L} {g : Gamma A}

lemma distinct {x : K} (hx : value A x = ↑g) {i j : ℕ} (hij : i < j)
    (h : ∀ z : E, value A z ≠ ↑((j-i) • g)) {c d : E} (hc : c ≠ 0) (hd : d ≠ 0) :
    value A ((c : K)*x^i) ≠ value A ((d : K)*x^j) := by
  obtain ⟨u,hu⟩ := finite A (show (c : K) ≠ 0 from fun e => hc (Subtype.ext e))
  obtain ⟨v,hv⟩ := finite A (show (d : K) ≠ 0 from fun e => hd (Subtype.ext e))
  intro e
  rw [value_mul,value_mul,hu,hv,valuePower A hx,valuePower A hx,← WithTop.coe_add,← WithTop.coe_add,
    WithTop.coe_eq_coe] at e
  apply h (c/d)
  change value A ((c : K)/d) = _
  rw [valueQuotient A hu hv, WithTop.coe_eq_coe, show (j-i) • g = j • g - i • g by rw [eq_sub_iff_add_eq, ← add_nsmul, Nat.sub_add_cancel hij.le]]
  apply sub_eq_sub_iff_add_eq_add.mpr
  rwa [add_comm (j • g)]
lemma polynomialAgreement (ha : IsAngularComponent A a) (hb : IsAngularComponent B b)
    (hs : StrictMono s) (hf : ∀ z : E, Good a b r s z (f z))
    {x : K} {y : L} (hx : value A x = ↑g) (hy : value B y = ↑(s g))
    (ax : a x = 1) (ay : b y = 1) (p : E[X])
    (hm : ∀ m : ℕ, 0 < m → (m : WithBot ℕ) ≤ p.degree →
      ∀ z : E, value A z ≠ ↑(m • g)) :
    Good a b r s (eval₂RingHom E.subtype x p) (eval₂RingHom f y p) := by
  by_cases hp : p = 0
  · rw [hp,map_zero,map_zero]
    exact Good.zero ha hb
  let P := fun i => (p.coeff i : K)*x^i
  let Q := fun i => f (p.coeff i)*y^i
  have ht (i : ℕ) : Good a b r s (P i) (Q i) := by
    constructor
    · dsimp [P,Q]
      rw [value_mul,value_mul,(hf _).1,valuePower A hx,valuePower B hy,WithTop.map_add,
        WithTop.map_coe,map_nsmul]
    · change acHom hb (f _ * y^i) = r (acHom ha (_ * x^i))
      rw [map_mul,map_pow,map_mul (acHom ha),map_pow]
      change b (f (p.coeff i)) * b y ^ i = r (a (p.coeff i) * a x ^ i)
      simp [ax,ay,(hf _).2]
  have hd : ∀ i ∈ p.support, ∀ j ∈ p.support, i < j →
      value A (P i) ≠ value A (P j) := by
    intro i hi j hj hij
    apply distinct hx hij _ (mem_support_iff.mp hi) (mem_support_iff.mp hj)
    exact hm _ (Nat.sub_pos_of_lt hij)
      (le_trans (WithBot.coe_le_coe.mpr (Nat.sub_le j i))
        (le_degree_of_ne_zero (mem_support_iff.mp hj)))
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image p.support (fun j => value A (P j))
    (support_nonempty.mpr hp)
  have hl : ∀ j ∈ p.support, i ≠ j → value A (P i) < value A (P j) := by
    intro j hj hij
    apply lt_of_le_of_ne (hmin j hj)
    rcases lt_or_gt_of_ne hij with h|h
    · exact hd i hi j hj h
    · exact (hd j hj i hi h).symm
  have hq : ∀ j ∈ p.support, i ≠ j → value B (Q i) < value B (Q j) := by
    intro j hj hij
    rw [(ht i).1,(ht j).1]
    exact hs.withTop_map (hl j hj hij)
  rw [coe_eval₂RingHom,coe_eval₂RingHom,eval₂_eq_sum,eval₂_eq_sum]
  change Good a b r s (∑ j ∈ p.support, P j) (∑ j ∈ p.support, Q j)
  obtain ⟨valuePower',ap⟩ := least ha P _ i hi hl
  obtain ⟨vq,aq⟩ := least hb Q _ i hi hq
  exact ⟨vq.trans ((ht i).1.trans (congrArg _ valuePower'.symm)),
    aq.trans ((ht i).2.trans (congrArg r ap.symm))⟩
/-- Agreement on polynomial evaluations detects zero, so fractions give a well-defined field map. -/
lemma fractions {R : Type*} [CommRing R] (u : R →+* K) (v : R →+* L)
    (ha : IsAngularComponent A a) (hb : IsAngularComponent B b)
    (h : ∀ p, Good a b r s (u p) (v p)) :
    ∃ (D : Subfield K) (F : D →+* L),
      (∀ p, ∃ z : D, (z : K) = u p ∧ F z = v p) ∧
      ∀ z : D, Good a b r s z (F z) := by
  let D : Subfield K := {
    carrier := {x | ∃ p q, u q ≠ 0 ∧ x = u p / u q}
    zero_mem' := ⟨0,1,by simp,by simp⟩
    one_mem' := ⟨1,1,by simp,by simp⟩
    add_mem' := by
      rintro _ _ ⟨p,q,hq,rfl⟩ ⟨m,n,hn,rfl⟩
      exact ⟨p*n + q*m,q*n,by rw [map_mul]; exact mul_ne_zero hq hn,
        by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hq hn]⟩
    neg_mem' := by
      rintro _ ⟨p,q,hq,rfl⟩
      exact ⟨-p,q,hq,by rw [map_neg,neg_div]⟩
    mul_mem' := by
      rintro _ _ ⟨p,q,hq,rfl⟩ ⟨m,n,hn,rfl⟩
      exact ⟨p*m,q*n,by rw [map_mul]; exact mul_ne_zero hq hn,
        by rw [map_mul,map_mul,div_mul_div_comm]⟩
    inv_mem' := by
      rintro _ ⟨p,q,hq,rfl⟩
      by_cases hp : u p = 0
      · exact ⟨0,1,by simp,by simp [hp]⟩
      exact ⟨q,p,hp,by rw [inv_div]⟩ }
  have rep (z : D) : ∃ p q, u q ≠ 0 ∧ (z : K) = u p / u q := z.property
  choose p q hq he using rep
  let F (z : D) := v (p z) / v (q z)
  have vn {m} (hm : u m ≠ 0) : v m ≠ 0 := mt (h m).zeroIff.mp hm
  have eq (z : D) (m n : R) (hn : u n ≠ 0) (hz : (z : K) = u m / u n) :
      F z = v m / v n := by
    apply (div_eq_div_iff (vn (hq z)) (vn hn)).mpr
    rw [← map_mul,← map_mul,← sub_eq_zero,← map_sub,(h _).zeroIff,map_sub,
      sub_eq_zero,map_mul,map_mul]
    exact (div_eq_div_iff (hq z) hn).mp ((he z).symm.trans hz)
  let G : D →+* L := {
    toFun := F
    map_zero' := by simpa using eq 0 0 1 (by simp) (by simp)
    map_one' := by simpa using eq 1 1 1 (by simp) (by simp)
    map_add' z w := by
      rw [eq (z+w) (p z*q w + q z*p w) (q z*q w)
        (by rw [map_mul]; exact mul_ne_zero (hq z) (hq w))
        (by change (z : K) + w = _
            rw [he z,he w,map_add,map_mul,map_mul,map_mul,div_add_div _ _ (hq z) (hq w)])]
      unfold F
      rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ (vn (hq z)) (vn (hq w))]
    map_mul' z w := by
      rw [eq (z*w) (p z*p w) (q z*q w)
        (by rw [map_mul]; exact mul_ne_zero (hq z) (hq w))
        (by change (z : K) * w = _
            rw [he z,he w,map_mul,map_mul,div_mul_div_comm])]
      unfold F
      rw [map_mul,map_mul,div_mul_div_comm] }
  refine ⟨D,G,?_,?_⟩
  · intro m
    let z : D := ⟨u m,m,1,by simp,by simp⟩
    exact ⟨z,rfl,by change F z = _; simpa using eq z m 1 (by simp) (by simp [z])⟩
  · intro z
    rw [he z]
    exact Good.div ha hb (h _) (h _)
/-- In the dependent case, reduce both evaluations modulo the same monic binomial. -/
lemma generators [CharZero (Residue A)] [CharZero (Residue B)]
    (hA : Henselian A) (hB : Henselian B) (ha : IsAngularComponent A a)
    (hb : IsAngularComponent B b) (hs : StrictMono s)
    (full : ∀ t : Residue A, ∃ z : E, residue A z = t)
    (hf : ∀ z : E, Good a b r s z (f z)) (g : Gamma A) :
    ∃ (x : K) (y : L), value A x = ↑g ∧
      ∀ p : E[X], Good a b r s (eval₂RingHom E.subtype x p) (eval₂RingHom f y p) := by
  classical
  by_cases ht : ∃ n : ℕ, 0 < n ∧ ∃ c : E, value A c = ↑(n • g)
  · let n := Nat.find ht
    obtain ⟨hn,c,hc⟩ := Nat.find_spec ht
    have hnc : a c ≠ 0 := (_root_.map_ne_zero (acHom ha)).mpr (neZeroOfValue hc)
    obtain ⟨u,hu⟩ := full (a c)
    have hv := (residue_ne_zero_iff A u).mp (by rwa [hu])
    let d : E := c/u
    have hd : value A d = ↑(n • g) := by
      change value A ((c : K)/u) = _
      rw [value_div,hv,sub_zero,hc]
    have ad : a d = 1 := by
      change acHom ha ((c : K)/u) = 1
      rw [map_div₀]
      change a c / a u = 1
      rw [acUnit ha hv,hu,div_self hnc]
    have hd' : value B (f d) = ↑(n • s g) := by
      rw [(hf d).1,hd,WithTop.map_coe,map_nsmul]
    have bd : b (f d) = 1 := by rw [(hf d).2,ad,map_one]
    obtain ⟨x,hx,ax,ex⟩ := correct hA ha hn.ne' hd ad
    obtain ⟨y,hy,ay,ey⟩ := correct hB hb hn.ne' hd' bd
    refine ⟨x,y,hx,?_⟩
    intro p
    let q : E[X] := X^n - C d
    have qx : eval₂RingHom E.subtype x q = 0 := by
      unfold q
      rw [map_sub,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C,ex,Subfield.subtype_apply,sub_self]
    have qy : eval₂RingHom f y q = 0 := by
      unfold q
      rw [map_sub,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C,ey,sub_self]
    have small : (p %ₘ q).degree < ↑n :=
      (degree_modByMonic_lt p (monic_X_pow_sub_C d hn.ne')).trans_eq
        (degree_X_pow_sub_C hn d)
    have H := polynomialAgreement ha hb hs hf hx hy ax ay (p %ₘ q) (by
      intro m hm hle z hz
      exact Nat.find_min ht (WithBot.coe_lt_coe.mp (hle.trans_lt small)) ⟨hm,z,hz⟩)
    rwa [modByMonic_eq_sub_mul_div,map_sub,map_mul,qx,zero_mul,sub_zero,
      map_sub,map_mul,qy,zero_mul,sub_zero] at H
  · obtain ⟨x,hx,ax⟩ := normalized ha g
    obtain ⟨y,hy,ay⟩ := normalized hb (s g)
    exact ⟨x,y,hx,fun p => polynomialAgreement ha hb hs hf hx hy ax ay p
      (fun m hm _ z hz => ht ⟨m,hm,z,hz⟩)⟩

end Lift
open Lift Polynomial
universe u v

/-- Extend a partial field embedding to realize a prescribed value while keeping both side maps. -/
theorem liftValue :
  ∀ {K : Type u} [Field K] {L : Type v} [Field L]
    (A : ValuationSubring K) (B : ValuationSubring L)
    [CharZero (Residue A)] [CharZero (Residue B)]
    (a : K → Residue A) (b : L → Residue B),
    Henselian A → Henselian B → IsAngularComponent A a → IsAngularComponent B b →
    ∀ (r : Residue A →+* Residue B) (s : Gamma A →+ Gamma B), StrictMono s →
    ∀ (E : Subfield K) (f : E →+* L),
    (∀ t : Residue A, ∃ z : E, residue A z = t) →
    (∀ z : E, value B (f z) = WithTop.map s (value A z) ∧ b (f z) = r (a z)) →
    ∀ g : Gamma A, (∀ z : E, value A z ≠ ↑g) →
    ∃ (D : Subfield K) (h : E ≤ D) (F : D →+* L),
      (∀ z : E, F ⟨z, h z.property⟩ = f z) ∧
      (∀ z : D, value B (F z) = WithTop.map s (value A z) ∧ b (F z) = r (a z)) ∧
      ∃ x : D, value A x = ↑g := by
  intro K _ L _ A B _ _ a b hA hB ha hb r s hs E f full hf g _
  obtain ⟨x,y,hx,hp⟩ := generators hA hB ha hb hs full (r := r) (f := f) hf g
  obtain ⟨D,F,hD,hF⟩ := fractions _ _ ha hb hp
  have hc (z : E) : ∃ w : D, (w : K) = z ∧ F w = f z := by
    simpa only [coe_eval₂RingHom,eval₂_C,Subfield.subtype_apply] using hD (C z)
  have le : E ≤ D := by
    intro z hz
    obtain ⟨w,hw,_⟩ := hc ⟨z,hz⟩
    exact (show (w : K) = z from hw) ▸ w.property
  refine ⟨D,le,F,?_,hF,?_⟩
  · intro z
    obtain ⟨w,hw,he⟩ := hc z
    exact (congrArg F (Subtype.ext hw.symm)).trans he
  · obtain ⟨w,hw,_⟩ := hD X
    rw [coe_eval₂RingHom,eval₂_X] at hw
    exact ⟨w,by rw [hw,hx]⟩

end JointFoundations.FND03.Valued
