import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfShuffleChain
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfShuffleData

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries.Columns
open HopfRestrictionSpec Finset Vertical
namespace Chain
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {A : Tables p I} {U V : SpaceLetter p I} {G : Generator A U V} {L : Readers p I}
  {a k t n r : ℕ} {x y : Co p I} {b c : I → ZMod p} {v : List ℕ} {u : List I}
  (ha : Hopf A) (ex : Extension A U V) (hl : Reads G L)

abbrev mon (G : Generator A U V) (k : ℕ) (b : I → ZMod p) := prod A b (power A G.a k)

def pref (A : Tables p I) (x : Co p I) : Arr p I →ₗ[ZMod p] Co p I where
  toFun := prefixPair A x
  map_add' := by
    intro f g; funext w
    match w with
    | [] | [_] => simp [prefixPair]
    | i::j::w => simp only [prefixPair,Pi.add_apply]; split <;> simp [add_mul]
  map_smul' := by
    intro a f; funext w
    match w with
    | [] | [_] => simp [prefixPair]
    | i::j::w => simp only [prefixPair,Pi.smul_apply,RingHom.id_apply]; split <;> simp [mul_assoc]

lemma po (A : Tables p I) (x : Co p I) (b c) :
    pref A x (outer b c) = prepend A b (prepend A c x) := by
  funext w
  match w with
  | [] | [_] => simp [pref,prefixPair,prepend]
  | i::j::w => by_cases hi : i = A.e <;> by_cases hj : j = A.e <;>
      simp [pref,prefixPair,prepend,strip,hi,hj,outer,mul_assoc]

lemma sign_sq (j : ℕ) : (-1 : ZMod p)^j * (-1)^j = 1 := by
  rw [← mul_pow]; simp

include ha ex hl
lemma horiz (hb : b ∈ U) (hv : Valid G.h v) (x : Co p I) :
    unscaled G L (prepend A b x) v =
      ((-1 : ZMod p)^v.length) • prepend A b (unscaled G L x v) := by
  cases v with
  | nil =>
    have e (z : Co p I) : unscaled G L z [] = z := by
      funext w; unfold unscaled; rw [shuffle]; rfl
    simp [e]
  | cons a v =>
    rw [valid_cons] at hv
    change imageWord G L _ _ = _
    rw [image_prepend,hl.strip_eq ha ex hv.1.1 hv.1.2,hl.base ha hv.1.1 hv.1.2 hb,
      zero_smul,zero_add]
    rfl

lemma vert (hb : b ∈ U) (hk : k < G.h) (hk' : 0 < k) (hx : x ∈ E G t n)
    (hv : Valid G.h (a::v)) (hr : k+t ≤ (a::v).sum) (hu : A.e ∉ u) :
    unscaled G L (prepend A (mon G k b) x) (a::v) u =
      if a = k then (k.factorial : ZMod p) * b A.e * signV G k u *
        unscaled G L x v u else 0 := by
  have hw := (valid_cons _ _ _).mp hv
  change imageWord G L _ _ u = _
  rw [image_prepend,hl.strip_eq ha ex hw.1.1 hw.1.2]
  unfold mon
  rw [hl.apply a hw.1.1 hw.1.2 k hk b hb,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  have hz : prepend A (prod A b (power A G.a k)) (imageWord G L (a::v) x) u = 0 := by
    cases u with
    | nil => rfl
    | cons i w =>
      rw [prepend,image_under ha ex hl hx hv (by omega) w (by simp_all),mul_zero]
  rw [hz,smul_zero,add_zero,smul_eq_mul,tint]
  split
  · subst a; rw [mul_assoc _ (signV _ _ _)]; rfl
  · rw [zero_mul]

lemma diff_pre (hv : Valid G.h v) (hu : A.e ∉ u) (b : I → ZMod p) (x : Co p I) :
    unscaled G L (differential A (prepend A b x)) v u =
      unscaled G L (pref A x (delta A b)) v u -
      unscaled G L (prepend A b (differential A x)) v u := by
  have hi : differential A (prepend A b x) - (pref A x (delta A b) -
      prepend A b (differential A x)) ∈ Invisible A :=
    fun w hw => sub_eq_zero.mpr (diff_prefix ha b x w hw)
  simpa only [map_sub,sub_eq_zero,unscaled] using shuffle_inv ha ex hl hv hu hi

omit ha ex hl in
lemma expansion [Fact p.Prime] (hu : Coordinates A U) (hb : b ∈ U) :
    ∃ f : I → I → ZMod p, (∀ i, f i ∈ U) ∧
      delta A b = ∑ i, outer (f i) (shiftL A i b) := by
  obtain ⟨f,hf,he⟩ := projection U
  refine ⟨f,hf,?_⟩
  funext i j
  simpa [delta,outer,sum_apply,shiftL,shiftR] using (he _ (hu.right j b hb) i).symm

omit ha ex hl in
lemma pre_smul (A : Tables p I) (b : I → ZMod p) (x : Co p I) (d : ZMod p) :
    prepend A b (d • x) = d • prepend A b x := by
  funext w; cases w <;> simp [prepend,mul_left_comm]

lemma horiz_pair [Fact p.Prime] (hb : b ∈ U) (hv : Valid G.h v) (x : Co p I) :
    unscaled G L (pref A x (delta A b)) v = pref A (unscaled G L x v) (delta A b) := by
  obtain ⟨f,hf,e⟩ := expansion ex.small hb
  rw [e,map_sum,map_sum]
  change imageWord G L v _ = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  change unscaled G L _ v = _
  rw [po,po,horiz ha ex hl (hf i) hv,horiz ha ex hl (ex.small.left i b hb) hv,
    pre_smul,smul_smul,sign_sq,one_smul]

omit ha ex hl
def edge (G : Generator A U V) (L : Readers p I) (k a : ℕ) (v : List ℕ)
    (x : Co p I) : List I → ZMod p
  | [] => 0
  | _::w => if a = k then (-1)^(a::v).length * (k.factorial : ZMod p) *
      signV G k w * unscaled G L x v w else 0

def merge (G : Generator A U V) (L : Readers p I) (k a : ℕ)
    (x : Co p I) (u : List I) : List ℕ → ZMod p
  | [] => 0
  | j::w => if a+j = k then (k.factorial : ZMod p) * signV G k u *
      unscaled G L x w u else 0

def first (_A : Tables p I) (b : I → ZMod p) : List I → ZMod p
  | [] => 0
  | i::_ => b i

lemma sign_tw (G : Generator A U V) (k : ℕ) (c : I → ZMod p) (i : I) (w : List I) :
    signV G k (i::w) * twist A (G.D*k) c i = signV G k w * c i := by
  simp only [signV,twist,List.map_cons,List.sum_cons,Nat.mul_add,pow_add,
    Nat.mul_comm (A.deg i) (G.D*k)]
  generalize (G.D*k*A.deg i) = j
  linear_combination ((-1 : ZMod p)^(G.D*k*(w.map A.deg).sum) * c i) * sign_sq (p:=p) j

include ha ex hl
lemma leftEdge (hb : b ∈ U) (hc : c ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (hx : x ∈ E G t n) (hv : Valid G.h (a::v)) (hr : k+t ≤ (a::v).sum) (hu : A.e ∉ u) :
    unscaled G L (pref A x (outer b (mon G k c))) (a::v) u =
      edge G L k a v x u * (first A b u * c A.e) := by
  rw [po,horiz ha ex hl hb hv,Pi.smul_apply,smul_eq_mul]
  cases u with
  | nil => simp [prepend,edge]
  | cons i w =>
    simp only [List.mem_cons,not_or] at hu
    rw [prepend,vert ha ex hl hc hk hk' hx hv hr hu.2,edge,first,strip,ite_eq_right (Ne.symm hu.1)]
    split <;> ring

lemma rightEdge (hb : b ∈ U) (hc : c ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (hx : x ∈ E G t n) (hv : Valid G.h (a::v)) (hr : k+t ≤ (a::v).sum) (hu : A.e ∉ u) :
    unscaled G L (pref A x (outer (mon G k b) (twist A (G.D*k) c))) (a::v) u =
      -(edge G L k a v x u * (b A.e * first A c u)) := by
  have hm := prepend_mem (twMem ha ex.small (G.D*k) hc)
    (show 0 < G.h by omega) (show 0+t ≤ t by omega) hx
  rw [power,rp ha] at hm
  rw [po,vert ha ex hl hb hk hk' hm hv hr hu,horiz ha ex hl (twMem ha ex.small _ hc)
    ((valid_cons _ _ _).mp hv).2,Pi.smul_apply,smul_eq_mul]
  cases u with
  | nil => simp [prepend,edge]
  | cons i w =>
    simp only [List.mem_cons,not_or] at hu
    rw [prepend,edge,first,strip,ite_eq_right (Ne.symm hu.1)]
    split
    · rw [List.length_cons,pow_succ]
      linear_combination ((k.factorial : ZMod p) * b A.e * (-1)^v.length *
        unscaled G L x v w) * sign_tw G k c i w
    · ring

lemma interior (hb : b ∈ U) (hc : c ∈ U) (hk : k < G.h)
    (hx : x ∈ E G t n) (hv : Valid G.h (a::v)) (hr : k+t ≤ (a::v).sum) (hu : A.e ∉ u)
    {m : ℕ} (hm : 0 < m) (hm' : m < k) :
    (k.choose m : ZMod p) * unscaled G L (pref A x (outer (mon G m b)
      (mon G (k-m) (twist A (G.D*m) c)))) (a::v) u =
      if a = m then merge G L k a x u v * (b A.e * c A.e) else 0 := by
  have ht := twMem ha ex.small (G.D*m) hc
  have hmem := prepend_mem ht (show k-m < G.h by omega) le_rfl hx
  rw [po,vert ha ex hl hb (by omega : m < G.h) hm hmem hv (by omega) hu]
  split
  · subst m
    rw [List.sum_cons] at hr
    cases v with
    | nil => simp at hr; omega
    | cons j w =>
      have hw := ((valid_cons _ _ _).mp hv).2
      rw [vert ha ex hl ht (by omega : k-a < G.h) (by omega) hx hw (by omega) hu,merge]
      have he : j = k-a ↔ a+j = k := by omega
      simp only [he]
      split
      · have hf : (k.choose a : ZMod p) * a.factorial * (k-a).factorial = k.factorial := by
          rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hm'.le]
        have hs : signV G a u * signV G (k-a) u = signV G k u := by
          unfold signV
          rw [← pow_add,← Nat.add_mul,← Nat.mul_add,Nat.add_sub_of_le hm'.le]
        rw [show twist A (G.D*a) c A.e = c A.e by simp [twist,de ha],← hf,← hs]
        ring
      · ring
  · ring

-- The endpoints give opposite horizontal contributions once evaluated on Δb.
-- In the interior only the split at the first vertical exponent can survive.
lemma outer_eval [Fact p.Prime] (hb : b ∈ U) (hc : c ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (hx : x ∈ E G t n) (hv : Valid G.h (a::v)) (hr : k+t ≤ (a::v).sum) (hu : A.e ∉ u) :
    unscaled G L (pref A x ((raisePair G ^ k) (outer b c))) (a::v) u =
      edge G L k a v x u * (first A b u * c A.e) -
      edge G L k a v x u * (b A.e * first A c u) +
      merge G L k a x u v * (b A.e * c A.e) := by
  rw [leading_outer ha hk]
  unfold unscaled
  rw [map_sum,map_sum,sum_range_succ]
  cases k with
  | zero => omega
  | succ k =>
    rw [sum_range_succ']
    simp only [map_nsmul]
    simp only [nsmul_eq_mul,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,
      one_mul,Nat.sub_self,Nat.sub_zero,Nat.mul_zero,show power A G.a 0 = pick A.e from rfl,rp ha,
      show twist A 0 c = c by funext i; simp [twist]]
    have h₁ := leftEdge ha ex hl hb hc hk hk' hx hv hr hu
    have h₂ := rightEdge ha ex hl hb hc hk hk' hx hv hr hu
    unfold unscaled mon at h₁ h₂
    rw [h₁,h₂]
    have hmid : (∑ i ∈ range k, (if a = i+1 then merge G L (k+1) a x u v *
        (b A.e * c A.e) else 0)) = merge G L (k+1) a x u v * (b A.e * c A.e) := by
      have ha' := ((valid_cons _ _ _).mp hv).1.1
      by_cases h : a < k+1
      · rw [sum_eq_single_of_mem (a-1) (mem_range.mpr (by omega))]
        · simp [Nat.sub_add_cancel ha']
        · intro i _ hi; rw [ite_eq_right (by omega)]
      have hz : merge G L (k+1) a x u v = 0 := by
        cases v with
        | nil => rfl
        | cons j w =>
          have hj := ((valid_cons _ _ _).mp ((valid_cons _ _ _).mp hv).2).1.1
          rw [merge,ite_eq_right (by omega)]
      simp [hz]
    conv_rhs => rw [← hmid]
    rw [add_assoc,← sub_eq_add_neg,add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    exact interior ha ex hl hb hc hk hx hv hr hu (Nat.succ_pos i) (by omega)

-- The lower filtration error vanishes after applying the shuffle. The two
-- counit identities cancel the endpoints and evaluate the remaining coefficient.
lemma vert_pair [Fact p.Prime] (hb : b ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (hx : x ∈ E G t n) (hv : Valid G.h (a::v)) (hr : k+t ≤ (a::v).sum) (hu : A.e ∉ u) :
    unscaled G L (pref A x (delta A (mon G k b))) (a::v) u =
      merge G L k a x u v * b A.e := by
  have low : unscaled G L (pref A x (delta A (mon G k b))) (a::v) u =
      unscaled G L (pref A x ((raisePair G ^ k) (delta A b))) (a::v) u := by
    cases k with
    | zero => omega
    | succ k =>
      have hm := pair_prepend (leading_delta ha ex G hb k) (show k < G.h by omega) le_rfl hx
      have hz := image_under ha ex hl hm hv (by omega) u hu
      change shuffle G L _ _ (pref A x (_ - _)) = 0 at hz
      rw [map_sub,map_sub,sub_eq_zero] at hz
      exact hz
  obtain ⟨f,hf,e⟩ := expansion ex.small hb
  have et (i j : I) : ∑ l, f l i * shiftL A l b j = delta A b i j := by
    rw [e]; simp [sum_apply,outer]
  have er (i : I) : delta A b i A.e = b i := by simp [delta,shiftL,ha.right]
  have el (i : I) : delta A b A.e i = b i := by simp [delta,shiftL,ha.left]
  rw [low,e]
  unfold unscaled
  rw [map_sum,map_sum,map_sum]
  have h (i : I) := outer_eval ha ex hl (hf i) (ex.small.left i b hb) hk hk' hx hv hr hu
  unfold unscaled at h
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,et,er]
  cases u with
  | nil => simp [first]
  | cons i w => simp only [first,et,er,el,sub_self,zero_add]

omit ha ex hl
lemma vd_lin (h : ℕ) (v : List ℕ) (f g : Words p) (c : ZMod p) :
    d h (fun z => f z + c * g z) v = d h f v + c * d h g v := by
  induction v generalizing f g with
  | nil => simp [d]
  | cons a v ih =>
    cases v with
    | nil => simp [d]
    | cons b w =>
      rw [d,d,d,ih (fun z => f (a::z)) (fun z => g (a::z))]
      split <;> ring

lemma vd_scale {h : ℕ} (hv : Valid h v) (f g : Words p) (c : ZMod p)
    (e : ∀ z, Valid h z → z.sum = v.sum → z.length+1 = v.length → f z = c * g z) :
    d h f v = c * d h g v := by
  induction v generalizing f g with
  | nil => simp [d]
  | cons a v ih =>
    cases v with
    | nil => simp [d]
    | cons b w =>
      rw [valid_cons] at hv
      rw [d,d,ih hv.2 (fun z => f (a::z)) (fun z => g (a::z)) (by
        intro z hz es el
        exact e _ (by simp only [valid_cons,hv.1,hz,and_self]) (by simp [es]) (by simp [el]))]
      rw [valid_cons] at hv
      split
      · rename_i hab
        rw [e _ (by rw [valid_cons]; exact ⟨⟨by omega,hab⟩,hv.2.2⟩)
          (by simp [Nat.add_assoc]) (by simp)]
        ring
      · ring

lemma vd_vanish {h : ℕ} (hv : Valid h v) (f : Words p)
    (e : ∀ z, Valid h z → z.sum = v.sum → f z = 0) : d h f v = 0 := by
  rw [vd_scale hv f f 0 (by intros; rw [zero_mul]; apply e <;> assumption),zero_mul]

include ha in
lemma diff_tint (G : Generator A U V) (k : ℕ) (x : Co p I) (u : List I) :
    differential A (tint G k x) u = signV G k u * differential A x u := by
  induction u generalizing x with
  | nil => simp [differential]
  | cons i u ih =>
    cases u with
    | nil => simp [differential]
    | cons j w =>
      have e : (fun l => tint G k x (i::l)) =
          fun l => signV G k [i] * tint G k (fun z => x (i::z)) l := by
        funext l; simp [tint,signV,Nat.mul_add,pow_add,mul_assoc]
      rw [differential,differential,e,differential_scalar,ih,mul_sub,mul_sum]
      congr 1
      · apply sum_congr rfl
        intro l _
        by_cases h : A.m i j l = 0
        · simp [h]
        simp [tint,signV,← ha.mul_deg _ _ _ h,Nat.add_assoc,mul_left_comm]
      · simp [signV,Nat.mul_add,pow_add,mul_assoc]

lemma hd_scale (ha : Hopf A) (hu : A.e ∉ u) (x y : Co p I) (c : ZMod p)
    (e : ∀ w, A.e ∉ w → x w = c * y w) :
    differential A x u = c * differential A y u := by
  have hi : x - c • y ∈ Invisible A := fun w hw => sub_eq_zero.mpr (e w hw)
  have h := inv_diff ha hi u hu
  change diffEnd A (x - c • y) u = 0 at h
  rw [map_sub,map_smul,Pi.sub_apply,sub_eq_zero] at h
  exact h

-- Keeping all weights above the filtration bound makes the induction stable
-- under slack in Pure.cons and under vertical merges.
def Good (G : Generator A U V) (L : Readers p I) (t : ℕ) (x : Co p I) :=
  ∀ v, Valid G.h v → t ≤ v.sum → ∀ u, A.e ∉ u →
    unscaled G L (differential A x) v u = total G.h A (unscaled G L x) v u

include ha ex hl
lemma good_h [Fact p.Prime] (hb : b ∈ U) (ih : Good G L t x) : Good G L t (prepend A b x) := by
  intro v hv hr u hu
  rw [diff_pre ha ex hl hv hu,horiz_pair ha ex hl hb hv,horiz ha ex hl hb hv,
    Pi.smul_apply,smul_eq_mul,total,horiz ha ex hl hb hv]
  change _ = _ + _ * differential A (fun z => (-1 : ZMod p)^v.length *
    prepend A b (unscaled G L x v) z) u
  rw [differential_scalar,diff_prefix ha _ _ _ hu,← mul_assoc,sign_sq,one_mul,Pi.sub_apply]
  simp only [pref,LinearMap.coe_mk,AddHom.coe_mk]
  cases u with
  | nil =>
    rw [vd_vanish hv _ (by
      intro z hz _
      rw [horiz ha ex hl hb hz,Pi.smul_apply,prepend,smul_zero])]
    simp [prepend]
  | cons i w =>
    simp only [List.mem_cons,not_or] at hu
    rw [prepend,prepend,ih v hv hr w hu.2,total]
    let c := (-1 : ZMod p)^v.length
    have he := vd_scale hv (fun z => unscaled G L (prepend A b x) z (i::w))
      (fun z => unscaled G L x z w) (-c * strip A b i) (by
        intro z hz _ el
        rw [horiz ha ex hl hb hz,Pi.smul_apply,smul_eq_mul,prepend]
        unfold c; rw [← el,pow_succ]; ring)
    rw [he]
    unfold c
    linear_combination -(strip A b i * differential A (unscaled G L x v) w) *
      sign_sq (p:=p) v.length

omit ha ex hl in
lemma vd_head (h a : ℕ) (f : Words p) (v : List ℕ) :
    d h f (a::v) = (match v with
      | [] => 0
      | j::w => if a+j < h then f ((a+j)::w) else 0) -
    d h (fun z => f (a::z)) v := by
  cases v <;> simp [d]

lemma vd_vert (hb : b ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (hx : x ∈ E G t n) (hv : Valid G.h (a::v)) (hr : k+t ≤ (a::v).sum) (hu : A.e ∉ u) :
    d G.h (fun z => unscaled G L (prepend A (mon G k b) x) z u) (a::v) =
    merge G L k a x u v * b A.e -
    (if a = k then (k.factorial : ZMod p) * b A.e * signV G k u else 0) *
      d G.h (fun z => unscaled G L x z u) v := by
  have hw := (valid_cons _ _ _).mp hv
  rw [vd_head]
  congr 1
  · cases v with
    | nil => simp [merge]
    | cons j w =>
      rw [merge]
      have hj := (valid_cons _ _ _).mp hw.2
      simp only
      split
      · rename_i h
        rw [vert ha ex hl hb hk hk' hx (by rw [valid_cons]; exact ⟨⟨by omega,h⟩,hj.2⟩)
          (by simpa [Nat.add_assoc] using hr) hu]
        split <;> ring
      · rw [ite_eq_right (by omega),zero_mul]
  · apply vd_scale hw.2
    intro z hz he _
    rw [vert ha ex hl hb hk hk' hx (by rw [valid_cons]; exact ⟨hw.1,hz⟩)
      (by simpa [he] using hr) hu]
    split <;> ring

lemma hd_vert (hb : b ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (hx : x ∈ E G t n) (hv : Valid G.h (a::v)) (hr : k+t ≤ (a::v).sum) (hu : A.e ∉ u) :
    differential A (unscaled G L (prepend A (mon G k b) x) (a::v)) u =
    (if a = k then (k.factorial : ZMod p) * b A.e * signV G k u else 0) *
      differential A (unscaled G L x v) u := by
  rw [hd_scale ha hu _ (tint G k (unscaled G L x v))
    (if a = k then (k.factorial : ZMod p) * b A.e else 0) (by
      intro w hw; rw [vert ha ex hl hb hk hk' hx hv hr hw,tint]; split <;> ring),
    diff_tint ha]
  split <;> ring

lemma good_v [Fact p.Prime] (hb : b ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (hx : x ∈ E G t n) (ih : Good G L t x) : Good G L (k+t) (prepend A (mon G k b) x) := by
  intro v hv hr u hu
  cases v with
  | nil => simp at hr; omega
  | cons a v =>
    rw [diff_pre ha ex hl hv hu,vert_pair ha ex hl hb hk hk' hx hv hr hu,
      vert ha ex hl hb hk hk' (raw_diff ha ex.small hx) hv hr hu,total,
      vd_vert ha ex hl hb hk hk' hx hv hr hu,hd_vert ha ex hl hb hk hk' hx hv hr hu,
      List.length_cons,pow_succ]
    split
    · subst a
      rw [List.sum_cons] at hr
      rw [ih v ((valid_cons _ _ _).mp hv).2 (by omega) u hu,total]
      ring
    · ring

omit ex hl in
lemma good_zero_image (t : ℕ) (x : Co p I)
    (h : ∀ v, Valid G.h v → t ≤ v.sum → imageWord G L v x ∈ Invisible A)
    (hd : ∀ v, Valid G.h v → t ≤ v.sum →
      imageWord G L v (differential A x) ∈ Invisible A) : Good G L t x := by
  intro v hv hr u hu
  have h₀ : unscaled G L (differential A x) v u = 0 := hd v hv hr u hu
  have h₁ : differential A (unscaled G L x v) u = 0 := inv_diff ha (h v hv hr) u hu
  rw [h₀,total,h₁,vd_vanish hv (fun z => unscaled G L x z u) (fun z hz he => h z hz (he.symm ▸ hr) u hu)]
  ring

lemma good_inv (t : ℕ) (hx : x ∈ Invisible A) : Good G L t x :=
  good_zero_image ha t x
    (fun _ hv _ _ hu => shuffle_inv ha ex hl hv hu hx)
    (fun _ hv _ _ hu => shuffle_inv ha ex hl hv hu (inv_diff ha hx))

lemma good_empty [Fact p.Prime] (r : ℕ) : Good G L r emptyWord := by
  intro v hv hr u hu
  cases v with
  | nil =>
    have e (z : Co p I) : unscaled G L z [] = z := by
      funext w; unfold unscaled; rw [shuffle]; rfl
    rw [total,e,e,d]; simp
  | cons a v =>
    have hx : emptyWord ∈ E G 0 0 := pure_mem (Pure.nil _)
    have h := good_zero_image ha 1 emptyWord
      (fun _ hz he => image_under ha ex hl hx hz he)
      (fun _ hz he => image_under ha ex hl (raw_diff ha ex.small hx) hz he)
    have ha' := ((valid_cons _ _ _).mp hv).1.1
    exact h _ hv (by rw [List.sum_cons]; omega) u hu

lemma good_pure [Fact p.Prime] (hx : Pure G r n x) : Good G L r x := by
  induction hx with
  | nil r => exact good_empty ha ex hl r
  | @cons r n j t x b hb hj ht hx ih =>
    intro v hv hr u hu
    cases j with
    | zero =>
      rw [show dualProduct A b (power A G.a 0) = b from rp ha b]
      exact good_h ha ex hl hb ih v hv (by omega) u hu
    | succ j =>
      exact good_v ha ex hl hb hj (Nat.succ_pos j) (pure_mem hx) ih v hv (by omega) u hu

omit ha ex hl in
lemma good_lin (h : Good G L r x) (g : Good G L r y) (c : ZMod p) :
    Good G L r (x + c • y) := by
  intro v hv hr u hu
  have es (z : List ℕ) : unscaled G L (x + c • y) z =
      unscaled G L x z + c • unscaled G L y z := by
    change imageWord G L z _ = _
    rw [map_add,map_smul]; rfl
  have ed : differential A (x + c • y) = differential A x + c • differential A y := by
    change diffEnd A _ = _
    rw [map_add,map_smul]; rfl
  have ee : unscaled G L (differential A (x + c • y)) v u =
      unscaled G L (differential A x) v u + c * unscaled G L (differential A y) v u := by
    rw [ed]; unfold unscaled; rw [map_add,map_smul]; rfl
  rw [ee,h v hv hr u hu,g v hv hr u hu,total,total,total]
  simp only [es,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [vd_lin G.h v (fun z => unscaled G L x z u) (fun z => unscaled G L y z u) c]
  change _ = _ + _ * diffEnd A (_ + c • _) u
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change _ = _ + _ * (differential A _ u + c * differential A _ u)
  ring

lemma good [Fact p.Prime] (hx : x ∈ E G r n) : Good G L r x := by
  refine E_ind (P := Good G L r) hx (fun _ h => good_inv ha ex hl _ h)
    (fun _ h => good_pure ha ex hl h) ?_ ?_
  · intro z w h g
    simpa using good_lin h g 1
  · intro c z h
    simpa using good_lin (good_inv ha ex hl r (Invisible A).zero_mem) h c

end Chain

theorem shuffleChain : shuffleChainSpec := by
  intro p hp I _ _ A ha U V ex G L hl r n y hy v hv hr u hu
  let _ : Fact p.Prime := ⟨hp⟩
  exact Chain.good ha ex hl hy v hv hr.ge u hu

end IndexGeometry.TOP05.HopfSeries.Columns
