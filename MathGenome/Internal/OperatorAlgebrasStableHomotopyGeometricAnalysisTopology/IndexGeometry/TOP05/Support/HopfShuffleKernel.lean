import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfShuffleKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfShuffleChain
import Mathlib.Data.Nat.Prime.Factorial

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries.Columns.Kernel
open HopfRestrictionSpec Finset Vertical Chain
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (A : Tables p I) {U V : SpaceLetter p I}
lemma diff_sum (f : I → ZMod p) (x : I → List I → ZMod p) (w : List I) :
    differential A (fun l => ∑ a, f a * x a l) w =
      ∑ a, f a * differential A (x a) w := by
  induction w generalizing x with
  | nil => simp [differential]
  | cons i l ih =>
    cases l with
    | nil => simp [differential]
    | cons j w =>
      rw [differential, ih (fun a u => x a (i :: u))]
      simp only [differential, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
def front (i : I) (x : List I → ZMod p) : List I → ZMod p
  | [] => 0
  | j :: w => ∑ a, A.m i j a * x (a :: w)

omit [DecidableEq I] in
lemma diff_head (i : I) (x : List I → ZMod p) (l : List I) :
    differential A x (i :: l) = front A i x l - differential A (fun u => x (i :: u)) l := by
  cases l <;> simp [front,differential]
variable {A}
lemma diff_front (ha : Hopf A) (i : I) (x : List I → ZMod p) (l : List I) :
    differential A (front A i x) l = front A i (differential A x) l := by
  match l with
  | [] | [_] => simp [front,differential]
  | j :: k :: w =>
    have h : (fun u => front A i x (j :: u)) = (fun u => ∑ a, A.m i j a * x (a :: u)) :=
      funext fun l => by rw [front]
    rw [differential,h,diff_sum A _ (fun a u => x (a :: u))]
    simp only [front,differential,mul_sub,Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a b => A.m i j a * A.m a k b * x (b :: w))]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul, ← Finset.sum_mul, ha.assoc]

lemma diff_diff (ha : Hopf A) (x : List I → ZMod p) (w : List I) :
    differential A (differential A x) w = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons i l ih =>
    have hd : (fun u => differential A x (i :: u)) = (fun u =>
        front A i x u - differential A (fun v => x (i :: v)) u) := funext (diff_head _ _ _)
    rw [diff_head, hd, diff_sub, diff_front ha, ih,sub_zero,sub_self]

variable {G : Generator A U V} {L : Readers p I} {r n k t j : ℕ}
  {x y : Co p I} {b c : I → ZMod p}
  (ha : Hopf A) (ex : Extension A U V) (hl : Reads G L)

def pre (A : Tables p I) : (I → ZMod p) →ₗ[ZMod p] Module.End (ZMod p) (Co p I) where
  toFun b :=
    { toFun := prepend A b
      map_add' := by intros; funext w; cases w <;> simp [prepend,mul_add]
      map_smul' := by intros; funext w; cases w <;> simp [prepend,mul_left_comm] }
  map_add' := by
    intros; ext x w; cases w <;> simp [prepend, strip,ite_add_ite,add_mul,ite_mul]
  map_smul' := by
    intros; ext x w; cases w <;> simp [prepend, strip,mul_assoc,ite_mul,mul_ite]

abbrev T (G : Generator A U V) (k : ℕ) := pre A (power A G.a k)
def ker (G : Generator A U V) (L : Readers p I) (r : ℕ) : Space p I :=
  ⨅ v : List ℕ, ⨅ _ : Valid G.h v, ⨅ _ : v.sum = r,
    (Invisible A).comap (imageWord G L v)

lemma mem_ker : x ∈ ker G L r ↔
    ∀ v, Valid G.h v → v.sum = r → imageWord G L v x ∈ Invisible A := by
  simp only [ker,Submodule.mem_iInf,Submodule.mem_comap]

include ha ex hl
lemma low (hx : x ∈ E G r n) : x ∈ ker G L (r+1) :=
  mem_ker.mpr fun _ hv he => image_under ha ex hl hx hv (by omega)

lemma kd [hp : Fact p.Prime] (hx : x ∈ E G r n) (h : x ∈ ker G L r) :
    diffEnd A x ∈ ker G L r := by
  apply mem_ker.mpr
  intro v hv he u hu
  change shuffle G L v u (differential A x) = 0
  rw [shuffleChain p hp.out I A ha U V ex G L hl r n x hx v hv he u hu, total,
    vd_vanish hv (fun v => unscaled G L x v u) (fun z hz ez => mem_ker.mp h _ hz (ez.trans he) u hu)]
  have e : differential A (unscaled G L x v) u = 0 :=
    inv_diff ha (mem_ker.mp h v hv he) u hu
  rw [e,mul_zero,add_zero]

omit hl
lemma tm (hk : k < G.h) (ht : k+t ≤ r) (hx : x ∈ E G t n) :
    T G k x ∈ E G r (n+1) := by
  have h := prepend_mem ex.small.unit hk ht hx
  rwa [lp ha] at h

omit ex in
lemma hm [hp : Fact p.Prime] (hb : b ∈ U) (hx : x ∈ E G r n) :
    pre A b x ∈ E G r (n+1) := by
  have h := prepend_mem hb (show 0 < G.h by have := height_ge ha G hp.out; omega)
    (show 0+r ≤ r by omega) hx
  rwa [power,rp ha] at h

omit ex in
lemma df (b : I → ZMod p) (x : Co p I) :
    diffEnd A (pre A b x) - (pref A x (delta A b) - pre A b (diffEnd A x)) ∈ Invisible A :=
  fun w hw => sub_eq_zero.mpr (diff_prefix ha b x w hw)

lemma lead [Fact p.Prime] (hb : b ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (ht : k+t ≤ r+1) (hx : x ∈ E G t n) :
    diffEnd A (pre A (Chain.mon G k b) x) -
      (pref A x ((raisePair G ^ k) (delta A b)) - pre A (Chain.mon G k b) (diffEnd A x)) ∈
        E G r (n+2) := by
  cases k with
  | zero => omega
  | succ k =>
    have h := pair_prepend (leading_delta ha ex G hb k) (show k < G.h by omega)
      (show k+t ≤ r by omega) hx
    change pref A x (_ - _) ∈ _ at h
    rw [map_sub] at h
    convert (E G r (n+2)).add_mem (inv_le _ _ _ (df ha (Chain.mon G (k+1) b) x)) h using 1
    abel

def row (G : Generator A U V) (r n : ℕ) : ℕ → Space p I
  | 0 => E G r (n+1)
  | k+1 => row G r n k ⊔
    if k+1 < G.h ∧ k+1 ≤ r+1 then (E G (r+1-(k+1)) n).map (T G (k+1)) else ⊥

omit ha ex
lemma step (G : Generator A U V) (r n k : ℕ) : row G r n k ≤ row G r n (k+1) := by
  conv_rhs => rw [row]
  exact le_sup_left
lemma mono (G : Generator A U V) (r n : ℕ) : Monotone (row G r n) :=
  monotone_nat_of_le_succ (step G r n)
lemma row_low (hx : x ∈ E G r (n+1)) : x ∈ row G r n k :=
  mono G r n (Nat.zero_le k) (by rwa [row])
lemma row_t (hk : k < G.h) (hk' : 0 < k) (ht : k+t ≤ r+1) (hj : k ≤ j)
    (hx : x ∈ E G t n) : T G k x ∈ row G r n j := by
  apply mono G r n hj
  cases k with
  | zero => omega
  | succ k =>
    rw [row,ite_eq_left ⟨hk,by omega⟩]
    exact Submodule.mem_sup_right ⟨x,E_mono G (show t ≤ _ by omega) n hx,rfl⟩

@[simp] lemma pre_unit (A : Tables p I) : pre A (pick A.e) = 0 := by
  ext x w
  cases w with
  | nil => rfl
  | cons i w => by_cases e : i = A.e <;> simp [pre,prepend,strip,pick,e]

include ha ex
lemma dt [Fact p.Prime] (hk : k+1 < G.h) (ht : k+1+t ≤ r+1) (hx : x ∈ E G t n) :
    diffEnd A (T G (k+1) x) + T G (k+1) (diffEnd A x) ∈ row G r (n+1) k := by
  have h := lead ha ex ex.small.unit hk (Nat.succ_pos _) ht hx
  have e : delta A (pick A.e) = outer (pick A.e) (pick A.e) := by
    funext i j
    by_cases hi : i = A.e
    · subst i; simp [delta,outer,shiftL,ha.left,pick]
    simp [delta,outer,shiftL,pick,hi,prod_unit ha i j (.inl hi)]
  have tw (m : ℕ) : twist A m (pick A.e) = pick A.e := by
    funext i; by_cases hi : i = A.e <;> simp [twist,pick,hi,de ha]
  unfold Chain.mon at h
  rw [lp ha,e,leading_outer ha hk,map_sum] at h
  simp only [tw,lp ha] at h
  rw [show ∀ a b c : Co p I, a - (b - c) = a + c - b from by intros; abel] at h
  refine ((row G r (n+1) k).sub_mem_iff_left ?_).mp (row_low h)
  apply Submodule.sum_mem
  intro m hm'
  rw [map_nsmul,po]
  rw [← Nat.cast_smul_eq_nsmul (R := ZMod p)]
  apply Submodule.smul_mem
  rw [mem_range] at hm'
  change T G m (T G (k+1-m) x) ∈ _
  by_cases h0 : m = 0
  · simp [h0,T,power]
  by_cases hm : m = k+1
  · simp [hm,T,power]
  exact row_t (by omega) (by omega) (show m+(k+1-m+t) ≤ r+1 by omega)
    (by omega) (tm ha ex (by omega) le_rfl hx)

omit ha ex in
lemma row_ind {M : Space p I} (h : x ∈ row G r n k) (lo : E G r (n+1) ≤ M)
    (hi : ∀ j t, 0 < j → j < G.h → j ≤ k → j+t ≤ r+1 → ∀ z ∈ E G t n, T G j z ∈ M) :
    x ∈ M := by
  induction k generalizing x with
  | zero => rw [row] at h; exact lo h
  | succ k ih =>
    rw [row] at h
    apply sup_le (show row G r n k ≤ M from fun _ hz =>
      ih hz (fun j t a b c => hi j t a b (by omega))) ?_ h
    split
    · rename_i e
      rintro _ ⟨z,hz,rfl⟩
      exact hi _ _ (by omega) e.1 le_rfl (by omega) _ hz
    exact bot_le

lemma dr [Fact p.Prime] (h : x ∈ row G r n k) :
    diffEnd A x ∈ row G r (n+1) k := by
  refine row_ind (M := (row G r (n+1) k).comap (diffEnd A)) h
    (fun _ hz => row_low (raw_diff ha ex.small hz)) ?_
  rintro (_|j) t hj hj' hjk ht z hz
  · omega
  exact ((row G r (n+1) k).add_mem_iff_left
    (row_t hj' hj ht hjk (raw_diff ha ex.small hz))).mp
      (mono G r _ (show j ≤ k by omega) (dt ha ex hj' ht hz))

include hl
lemma pull_low (hk : 0 < k ∧ k < G.h) (hx : x ∈ E G r (n+1)) :
    pull L k x ∈ E G (r-k) n := by
  refine E_ind (P := fun y => pull L k y ∈ E G (r-k) n) hx
    (fun _ h => inv_le _ _ _ (pull_inv ha ex hl hk h)) ?_ ?_ ?_
  · intro y h
    cases h with
    | @cons _ _ j t x b hb hj ht hx =>
      rw [pull_prepend,hl.strip_eq ha ex hk.1 hk.2]
      erw [hl k hk.1 hk.2 j hj b hb]
      split
      · exact Submodule.smul_mem _ _ (E_mono G (show t ≤ r-k by omega) _ (pure_mem hx))
      simp
  · intros; rw [map_add]; exact Submodule.add_mem _ ‹_› ‹_›
  · intros; rw [map_smul]; exact Submodule.smul_mem _ _ ‹_›

lemma pull_row (hk : k+1 < G.h) (hx : x ∈ row G r n k) :
    pull L (k+1) x ∈ E G (r-(k+1)) n := by
  refine row_ind (M := (E G (r-(k+1)) n).comap (pull L (k+1))) hx
    (fun _ h => pull_low ha ex hl ⟨by omega,hk⟩ h) ?_
  intro j t hj hj' hjk ht z hz
  change pull L (k+1) (prepend A (power A G.a j) z) ∈ E G (r-(k+1)) n
  rw [pull_prepend,hl.strip_eq ha ex (by omega) hk,read_power ha ex hl (by omega) hk hj',
    ite_eq_right (by omega),zero_smul]
  exact Submodule.zero_mem _

omit ha ex hl in
lemma fac [hp : Fact p.Prime] (G : Generator A U V) (hk : k < G.h) :
    IsUnit (k.factorial : ZMod p) := by
  have hh : G.h ≤ p := by
    have e := G.height; have := hp.out.two_le; split at e <;> omega
  exact ⟨ZMod.unitOfCoprime _ (hp.out.coprime_factorial_of_lt (by omega : k < p)).symm,rfl⟩

lemma detect [Fact p.Prime] (hk : k+1 < G.h) (h : T G (k+1) x ∈ row G r n k) :
    x ∈ E G (r-(k+1)) n := by
  have e := pull_row ha ex hl hk h
  change pull L (k+1) (prepend A (power A G.a (k+1)) x) ∈ _ at e
  rw [pull_prepend,hl.strip_eq ha ex (by omega) hk,read_power ha ex hl (by omega) hk hk,
    ite_eq_left rfl] at e
  exact ((E G (r-(k+1)) n).smul_mem_iff (fac G hk).ne_zero).mp e

lemma tv (hj : 0 < j) (hj' : j < G.h) (ht : j+t ≤ r+1) (hx : x ∈ E G t n)
    {a v u} (hv : Valid G.h (a::v)) (he : (a::v).sum = r+1) (hu : A.e ∉ u) :
    imageWord G L (a::v) (T G j x) u =
      if a = j then (j.factorial : ZMod p) * signV G j u * imageWord G L v x u else 0 := by
  have h := vert ha ex hl ex.small.unit hj' hj hx hv (by omega) hu
  unfold Chain.mon at h
  rw [lp ha,show pick A.e A.e = (1 : ZMod p) by simp [pick],mul_one] at h
  exact h

lemma tk (hj : 0 < j) (hj' : j < G.h) (ht : j+t = r+1) (hx : x ∈ E G t n)
    (h : x ∈ ker G L t) : T G j x ∈ ker G L (r+1) := by
  apply mem_ker.mpr
  rintro (_|⟨a,v⟩) hv he u hu
  · simp at he
  rw [tv ha ex hl hj hj' ht.le hx hv he hu]
  split
  · rw [valid_cons] at hv
    rw [List.sum_cons] at he
    rw [mem_ker.mp h v hv.2 (by omega) u hu,mul_zero]
  rfl

lemma tail_ker [Fact p.Prime] (hk : k+1 < G.h) (ht : k+1+t = r+1)
    (hx : x ∈ E G t n) (hy : y ∈ row G r n k)
    (h : y + T G (k+1) x ∈ ker G L (r+1)) : x ∈ ker G L t := by
  apply mem_ker.mpr
  intro v hv he u hu
  have hv' : Valid G.h ((k+1)::v) := by simp [hv,hk]
  have he' : ((k+1)::v).sum = r+1 := by simp [he,ht]
  have hz : imageWord G L ((k+1)::v) y ∈ Invisible A := by
    refine row_ind (M := (Invisible A).comap (imageWord G L ((k+1)::v))) hy
      (fun _ h => mem_ker.mp (low ha ex hl h) _ hv' he') ?_
    intro j s hj hj' hjk hs z hz w hw
    rw [tv ha ex hl hj hj' hs hz hv' he' hw,ite_eq_right (by omega)]
  have e := mem_ker.mp h _ hv' he' u hu
  rw [map_add,Pi.add_apply,hz _ hu,zero_add,tv ha ex hl (by omega) hk ht.le hx hv' he' hu,
    ite_eq_left rfl] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (fac G hk).ne_zero
    (by unfold signV; exact pow_ne_zero _ (by simp)))

omit ha ex hl
def Sol (G : Generator A U V) (L : Readers p I) (n : ℕ) :=
  ∀ r x, x ∈ E G (r+1) n → diffEnd A x ∈ E G r (n+1) → x ∈ ker G L (r+1) →
    ∃ z, z ∈ E G (r+1) (n-1) ∧ z ∈ ker G L (r+1) ∧ x - diffEnd A z ∈ E G r n

lemma zero_sol (G : Generator A U V) (L : Readers p I) : Sol G L 0 := by
  intro r x hx _ _
  refine ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,?_⟩
  rw [map_zero,sub_zero]
  refine E_ind (P := fun y => y ∈ E G r 0) hx (fun _ h => inv_le _ _ _ h) ?_
    (fun _ _ => Submodule.add_mem _) (fun _ _ => Submodule.smul_mem _ _)
  intro y h; cases h; exact pure_mem (.nil _)

include ha ex hl
lemma row_sol [Fact p.Prime] (ih : Sol G L n) (hx : x ∈ row G r n k)
    (hd : diffEnd A x ∈ E G r (n+2)) (hz : x ∈ ker G L (r+1)) :
    ∃ z, z ∈ E G (r+1) n ∧ z ∈ ker G L (r+1) ∧ x - diffEnd A z ∈ E G r (n+1) := by
  induction k generalizing x with
  | zero =>
    rw [row] at hx
    exact ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,by simpa using hx⟩
  | succ k rec =>
    rw [row] at hx
    split at hx
    case isFalse => rw [sup_bot_eq] at hx; exact rec hx hd hz
    rename_i hk
    obtain ⟨y,hy,_,⟨z,hz',rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    have ht : k+1+(r+1-(k+1)) = r+1 := by omega
    have hker := tail_ker ha ex hl hk.1 ht hz' hy hz
    have hd' : diffEnd A z ∈ E G (r-(k+1)) (n+1) := by
      apply detect ha ex hl hk.1
      rw [map_add] at hd
      have h := (row G r (n+1) k).sub_mem (dt ha ex hk.1 ht.le hz')
        ((row G r (n+1) k).sub_mem (row_low hd) (dr ha ex hy))
      convert h using 1; abel
    obtain ⟨w,hw,hwk,hw'⟩ : ∃ w, w ∈ E G (r+1) n ∧ w ∈ ker G L (r+1) ∧
        T G (k+1) z - diffEnd A w ∈ row G r n k := by
      by_cases eq : k = r
      · have e : z ∈ Invisible A := by
          have h := mem_ker.mp hker [] (by simp [Valid]) (by simp [eq])
          intro u hu
          have e := h u hu
          change shuffle G L [] u z = 0 at e
          rw [shuffle] at e
          exact e
        refine ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,?_⟩
        rw [map_zero,sub_zero]
        apply row_low
        apply inv_le
        rintro (_|⟨i,u⟩) hu
        · rfl
        change strip A _ i * z u = 0
        rw [e u (by simp_all),mul_zero]
      rw [show r+1-(k+1) = r-(k+1)+1 by omega] at hz' hker ht
      obtain ⟨b,hb,hbk,hrem⟩ := ih _ _ hz' hd' hker
      cases n with
      | zero =>
        have h : z ∈ E G (r-(k+1)) 0 := by
          refine E_ind (P := fun y => y ∈ E G (r-(k+1)) 0) hz' (fun _ h => inv_le _ _ _ h)
            ?_ (fun _ _ => Submodule.add_mem _) (fun _ _ => Submodule.smul_mem _ _)
          intro y h; cases h; exact pure_mem (.nil _)
        exact ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,by
          rw [map_zero,sub_zero]; exact row_low (tm ha ex hk.1 (by omega) h)⟩
      | succ n =>
        refine ⟨-T G (k+1) b,Submodule.neg_mem _ (tm ha ex hk.1 ht.le hb),
          Submodule.neg_mem _ (tk ha ex hl (by omega) hk.1 ht hb hbk),?_⟩
        have h := (row G r (n+1) k).add_mem (dt ha ex hk.1 ht.le hb)
          (row_low (tm ha ex hk.1 (by omega) hrem))
        rw [map_sub] at h
        rw [map_neg]
        convert h using 1; abel
    have hr := (row G r n k).add_mem hy hw'
    rw [← add_sub_assoc] at hr
    have hdw : diffEnd A (diffEnd A w) = 0 := funext (diff_diff ha w)
    obtain ⟨a,ha',hak,he⟩ := rec hr (by rw [map_sub,hdw,sub_zero]; exact hd)
      (Submodule.sub_mem _ hz (kd ha ex hl hw hwk))
    refine ⟨w+a,Submodule.add_mem _ hw ha',Submodule.add_mem _ hwk hak,?_⟩
    rwa [map_add,← sub_sub]

omit ha ex hl
def cut (A : Tables p I) : Module.End (ZMod p) (I → ZMod p) where
  toFun := strip A
  map_add' := by intros; funext i; by_cases e : i = A.e <;> simp [strip,e]
  map_smul' := by intros; funext i; by_cases e : i = A.e <;> simp [strip,e]

lemma cut_eq (A : Tables p I) (b : I → ZMod p) :
    cut A b = b - b A.e • pick A.e := by
  funext i; by_cases hi : i = A.e <;> simp [cut,strip,pick,hi]

@[simp] lemma pre_cut (A : Tables p I) (b : I → ZMod p) : pre A (cut A b) = pre A b := by
  simp [cut_eq]

include ex in
lemma cut_mem (hb : b ∈ U) : cut A b ∈ U := by
  rw [cut_eq]; exact U.sub_mem hb (U.smul_mem _ ex.small.unit)

def BaseProj (G : Generator A U V) (P : Module.End (ZMod p) (I → ZMod p)) :=
  ∀ k, k < G.h → ∀ b ∈ U, P (Chain.mon G k b) = if k = 0 then b else 0

include ex in
lemma proj_exists [Fact p.Prime] (G : Generator A U V) : ∃ P, BaseProj G P := by
  classical
  have hinj : Function.Injective (expandPowers G) := by
    intro b c he
    have h : expandPowers G b ∈ V := by
      change (∑ i : Fin G.h, prod A (b i).val (power A G.a i.val)) ∈ V
      apply V.sum_mem
      intro i _
      exact ex.large.mul _ _ (ex.lt.le (b i).property) (pwMem ex.large G.mem _)
    exact (G.basis _ h).unique rfl he.symm
  obtain ⟨g,hg⟩ := (expandPowers G).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨∑ i : Fin G.h, if i.val = 0 then U.subtype.comp ((LinearMap.proj i).comp g) else 0,?_⟩
  intro j hj b hb
  let c : Fin G.h → U := fun i => if i.val = j then ⟨b,hb⟩ else 0
  have e : expandPowers G c = Chain.mon G j b := by
    unfold expandPowers
    change (∑ i : Fin G.h, Chain.mon G i.val (c i).val) = _
    rw [sum_eq_single (⟨j,hj⟩ : Fin G.h)]
    · simp [c]
    · intro i _ hi
      have h : i.val ≠ j := fun e => hi (Fin.ext e)
      simp [c,h,Chain.mon]
    · simp
  have eg : g (expandPowers G c) = c := DFunLike.congr_fun hg c
  rw [← e,LinearMap.sum_apply,sum_eq_single (⟨j,hj⟩ : Fin G.h)]
  · split <;> simp_all [c]
  · intro i _ hi
    have h : i.val ≠ j := fun e => hi (Fin.ext e)
    split <;> simp [eg,c,h]
  · simp

variable {P : Module.End (ZMod p) (I → ZMod p)} (hpj : BaseProj G P)
abbrev EndCo (p : ℕ) (I : Type) := Module.End (ZMod p) (Co p I)
def joinMap [Fact p.Prime] (G : Generator A U V) (L : Readers p I) :
    (I → ZMod p) →ₗ[ZMod p] EndCo p I where
  toFun b := ∑ i ∈ range G.h, if i = 0 then 0 else
    (i.factorial : ZMod p)⁻¹ • ((pre A (Chain.mon G i b)).comp (pull L i))
  map_add' := by
    intro b c
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _; split <;> simp [Chain.mon,LinearMap.add_comp,smul_add]
  map_smul' := by
    intro a b
    rw [RingHom.id_apply,smul_sum]
    apply sum_congr rfl; intro i _; split <;> simp [Chain.mon,LinearMap.smul_comp,smul_comm a]

def scan [Fact p.Prime] (G : Generator A U V) (L : Readers p I)
    (P : Module.End (ZMod p) (I → ZMod p)) : ℕ → EndCo p I
  | 0 => 0
  | n+1 => ∑ i, let b := cut A (P (cut A (pick i)))
    (joinMap G L b - (pre A b).comp (scan G L P n)).comp (slice i)

lemma action (f : (I → ZMod p) →ₗ[ZMod p] EndCo p I) (b : I → ZMod p) (x : Co p I) :
    (∑ i, (f (pick i)).comp (slice i)) (pre A b x) = f (cut A b) x := by
  have e : cut A b = ∑ i, strip A b i • pick i := by
    funext i; simp [cut,pick,sum_apply]
  rw [e,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  apply sum_congr rfl; intro i _
  rw [LinearMap.comp_apply,show slice i (pre A b x) = strip A b i • x from rfl,map_smul,
    map_smul,LinearMap.smul_apply]

lemma scan_pre [Fact p.Prime] (P : Module.End (ZMod p) (I → ZMod p))
    (G : Generator A U V) (L : Readers p I) (n : ℕ) (b : I → ZMod p) (x : Co p I) :
    scan G L P (n+1) (pre A b x) =
      joinMap G L (cut A (P (cut A b))) x - pre A (P (cut A b)) (scan G L P n x) := by
  let f : (I → ZMod p) →ₗ[ZMod p] EndCo p I :=
    { toFun := fun c => joinMap G L (cut A (P (cut A c))) -
        (pre A (cut A (P (cut A c)))).comp (scan G L P n)
      map_add' := by intros; simp [LinearMap.add_comp]; abel
      map_smul' := by intros; simp [LinearMap.smul_comp,smul_sub] }
  refine (action (A := A) f b x).trans ?_
  have e : cut A (cut A b) = cut A b := by
    funext i; by_cases e : i = A.e <;> simp [cut,strip,e]
  simp only [f,LinearMap.coe_mk,AddHom.coe_mk,e,LinearMap.sub_apply,pre_cut,LinearMap.comp_apply]

variable [hp : Fact p.Prime]
include ha ex hpj
lemma scan_h (L : Readers p I) (hb : b ∈ U) (x : Co p I) (n : ℕ) :
    scan G L P (n+1) (pre A b x) =
      joinMap G L (cut A b) x - pre A b (scan G L P n x) := by
  have h := hpj 0 (by have := height_ge ha G hp.out; omega) _ (cut_mem ex hb)
  simp [Chain.mon,power,rp ha] at h
  rw [scan_pre,h,pre_cut,show cut A (cut A b) = cut A b by funext i; by_cases e : i = A.e <;> simp [cut,strip,e]]

lemma scan_v (L : Readers p I) (hb : b ∈ U) (hk : k < G.h) (h : 0 < k)
    (x : Co p I) (n : ℕ) : scan G L P (n+1) (pre A (Chain.mon G k b) x) = 0 := by
  have e : Chain.mon G k b A.e = 0 := by
    rw [Chain.mon,prod_apply]
    apply sum_eq_zero; intro i _
    apply mul_eq_zero_of_right; apply sum_eq_zero; intro j _
    by_cases a : A.d A.e i j = 0
    · simp [a]
    have hj := ha.cop_deg _ _ _ a
    rw [de ha] at hj
    apply mul_eq_zero_of_right
    by_contra hn
    have := hpw ha G.homogeneous k j hn
    have := Nat.mul_pos h G.pos
    omega
  rw [scan_pre,cut_eq A (Chain.mon _ _ _),e,zero_smul,sub_zero,hpj _ hk _ hb,ite_eq_right h.ne']
  simp

omit hpj
include hl
lemma jm (b : I → ZMod p) (x : Co p I) :
    joinMap G L b x = ∑ i ∈ range G.h, if i = 0 then 0 else
      (i.factorial : ZMod p)⁻¹ • pre A (Chain.mon G i b) (pull L i x) := by
  simp only [joinMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply]
  apply sum_congr rfl; intro i _; split <;> simp

lemma jm_pre (b : I → ZMod p) (hc : c ∈ U) (hk : k < G.h) (x : Co p I) :
    joinMap G L b (pre A (Chain.mon G k c) x) =
      if k = 0 then 0 else c A.e • pre A (Chain.mon G k b) x := by
  rw [jm ha ex hl,sum_eq_single k]
  · split
    · rfl
    · rename_i h
      change _ • pre A _ (pull L k (prepend A (Chain.mon G k c) x)) = _
      rw [pull_prepend,hl.strip_eq ha ex (by omega) hk,Chain.mon,hl.apply _ (by omega) hk _ hk c hc,
        ite_eq_left rfl,map_smul,smul_smul,← mul_assoc,inv_mul_cancel₀ (fac G hk).ne_zero,one_mul]
  · intro i hi h
    rw [mem_range] at hi
    split
    · rfl
    rename_i e
    change _ • pre A _ (pull L i (prepend A (Chain.mon G k c) x)) = _
    rw [pull_prepend,hl.strip_eq ha ex (by omega) hi,Chain.mon,hl.apply _ (by omega) hi _ hk c hc,
      ite_eq_right h,zero_smul,map_zero,smul_zero]
  · simp [hk]

lemma inv_pre (b : I → ZMod p) (hx : x ∈ Invisible A) : pre A b x ∈ Invisible A := by
  rintro (_|⟨i,w⟩) hw
  · rfl
  exact mul_eq_zero_of_right _ (hx w (fun e => hw (List.mem_cons_of_mem _ e)))

lemma jm_inv (b : I → ZMod p) (hx : x ∈ Invisible A) : joinMap G L b x ∈ Invisible A := by
  rw [jm ha ex hl]
  apply Submodule.sum_mem; intro i hi
  rw [mem_range] at hi
  split
  · exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (inv_pre ha ex hl _ (pull_inv ha ex hl ⟨by omega,hi⟩ hx))

lemma scan_inv (P : Module.End (ZMod p) (I → ZMod p)) (n : ℕ) (hx : x ∈ Invisible A) :
    scan G L P n x ∈ Invisible A := by
  induction n generalizing x with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,LinearMap.sum_apply]
    apply Submodule.sum_mem; intro i _
    by_cases hi : i = A.e
    · have e : cut A (pick i) = 0 := by
        subst i; rw [cut_eq]; simp [pick]
      simp [e]
    have h : slice i x ∈ Invisible A := fun w hw => hx _ (by simp [Ne.symm hi,hw])
    exact Submodule.sub_mem _ (jm_inv ha ex hl _ h) (inv_pre ha ex hl _ (ih h))

lemma jm_h (b : I → ZMod p) (hc : c ∈ U) (x : Co p I) :
    joinMap G L b (pre A c x) = 0 := by
  simpa [Chain.mon,power,rp ha] using jm_pre ha ex hl b hc
    (show 0 < G.h by have := height_ge ha G hp.out; omega) x

omit ha ex hl
inductive Bad (G : Generator A U V) (r : ℕ) : ℕ → ℕ → Co p I → Prop
  | lo {m n x} (h : x ∈ E G r n) : Bad G r m n x
  | mix {m n k t b x} (hb : b ∈ U) (he : b A.e = 0)
      (hk : k < G.h) (hk' : 0 < k) (ht : k+t ≤ r+1) (hx : x ∈ E G t n) :
      Bad G r (m+1) (n+1) (pre A (Chain.mon G k b) x)
  | hor {m n b x} (hb : b ∈ U) (hx : Bad G r m n x) :
      Bad G r (m+1) (n+1) (pre A b x)
  | add {m n x y} (h : Bad G r m n x) (g : Bad G r m n y) : Bad G r m n (x+y)
  | smul {m n x} (a : ZMod p) (h : Bad G r m n x) : Bad G r m n (a • x)

def B (G : Generator A U V) (r m n : ℕ) : Space p I where
  carrier := {x | Bad G r m n x}
  zero_mem' := .lo (Submodule.zero_mem _)
  add_mem' := Bad.add
  smul_mem' a _ h := .smul a h

variable {m : ℕ}
include ha ex hl
lemma jm_empty (b : I → ZMod p) : joinMap G L b emptyWord = 0 := by
  rw [jm ha ex hl]
  apply sum_eq_zero; intro i _
  have e : pull L i emptyWord = 0 := by
    funext w; rw [pull_apply]; exact map_zero _
  simp [e]

lemma jm_E (hb : b ∈ U) (hx : x ∈ E G r n) : joinMap G L b x ∈ E G r n := by
  refine E_ind (P := fun z => joinMap G L b z ∈ E G r n) hx
    (fun _ h => inv_le _ _ _ (jm_inv ha ex hl _ h)) ?_ ?_ ?_
  · intro y h
    cases h with
    | nil => rw [jm_empty ha ex hl]; exact Submodule.zero_mem _
    | @cons _ _ k t x c hc hk ht hz =>
      change joinMap G L b (pre A (Chain.mon G k c) x) ∈ _
      rw [jm_pre ha ex hl b hc hk]
      split
      · exact Submodule.zero_mem _
      exact Submodule.smul_mem _ _ (prepend_mem hb hk ht (pure_mem hz))
  · intro _ _ h g; rw [map_add]; exact Submodule.add_mem _ h g
  · intro _ _ h; rw [map_smul]; exact Submodule.smul_mem _ _ h

lemma jm_B (hb : b ∈ U) (he : b A.e = 0) (hx : x ∈ E G (r+1) n) :
    joinMap G L b x ∈ B G r (m+1) n := by
  refine E_ind (P := fun z => joinMap G L b z ∈ B G r (m+1) n) hx
    (fun _ h => Bad.lo (inv_le _ _ _ (jm_inv ha ex hl _ h))) ?_ ?_ ?_
  · intro y h
    cases h with
    | nil => rw [jm_empty ha ex hl]; exact Submodule.zero_mem _
    | @cons _ _ k t x c hc hk ht hz =>
      change joinMap G L b (pre A (Chain.mon G k c) x) ∈ B G r (m+1) _
      rw [jm_pre ha ex hl b hc hk]
      split
      · exact Submodule.zero_mem _
      exact Submodule.smul_mem _ _ (Bad.mix hb he hk (by omega) ht (pure_mem hz))
  · intro _ _ h g; rw [map_add]; exact Submodule.add_mem _ h g
  · intro _ _ h; rw [map_smul]; exact Submodule.smul_mem _ _ h

include hpj
lemma scan_E (hx : x ∈ E G r (n+1)) : scan G L P (n+1) x ∈ E G r n := by
  induction n generalizing x r with
  | _ =>
    refine E_ind (P := fun z => scan G L P (_+1) z ∈ E G r _) hx
      (fun _ h => inv_le _ _ _ (scan_inv ha ex hl _ _ h)) ?_ ?_ ?_
    · intro y h
      cases h with
      | @cons _ n k t x b hb hk ht hz =>
        change scan G L P (_+1) (pre A (Chain.mon G k b) x) ∈ _
        by_cases e : k = 0
        · subst k
          rw [Chain.mon,power,rp ha,scan_h ha ex hpj L hb]
          apply Submodule.sub_mem
          · exact jm_E ha ex hl (cut_mem ex hb) (E_mono G (show t ≤ r by omega) _ (pure_mem hz))
          solve
          | simp [scan]
          | rename_i N ih xx
            exact hm ha hb (ih (E_mono G (show t ≤ r by omega) _ (pure_mem hz)))
        rw [scan_v ha ex hpj L hb hk (by omega)]
        exact Submodule.zero_mem _
    · intro _ _ h g; rw [map_add]; exact Submodule.add_mem _ h g
    · intro _ _ h; rw [map_smul]; exact Submodule.smul_mem _ _ h

omit hpj hl in
lemma bad_E (h : Bad G r m n x) : x ∈ E G (r+1) n := by
  induction h with
  | lo h => exact E_mono _ (Nat.le_succ _) _ h
  | mix hb _ hk _ ht hx => exact prepend_mem hb hk ht hx
  | hor hb _ ih => exact hm ha hb ih
  | add _ _ ih ig => exact Submodule.add_mem _ ih ig
  | smul a _ ih => exact Submodule.smul_mem _ _ ih

omit hpj in
lemma bad_ker (h : Bad G r m n x) : x ∈ ker G L (r+1) := by
  induction h with
  | lo h => exact low ha ex hl h
  | mix hb he hk hk' ht hx =>
    apply mem_ker.mpr
    rintro (_|⟨a,v⟩) hv hs u hu
    · simp at hs
    change unscaled G L (prepend A _ _) (a::v) u = 0
    rw [vert ha ex hl hb hk hk' hx hv (by omega) hu,he]
    simp
  | hor hb _ ih =>
    apply mem_ker.mpr
    intro v hv hs
    change unscaled G L (prepend A _ _) v ∈ Invisible A
    rw [horiz ha ex hl hb hv]
    exact Submodule.smul_mem _ _ (inv_pre ha ex hl _ (mem_ker.mp ih v hv hs))
  | add _ _ ih ig => exact Submodule.add_mem _ ih ig
  | smul a _ ih => exact Submodule.smul_mem _ _ ih

omit hpj in
lemma jm_bad (b : I → ZMod p) (hb : b ∈ U) (h : Bad G r m n x) :
    joinMap G L b x ∈ E G r n := by
  induction h with
  | lo h => exact jm_E ha ex hl hb h
  | mix hc he hk hk' ht hx =>
    rw [jm_pre ha ex hl b hc hk,he]; simp
  | hor hc _ _ => rw [jm_h ha ex hl b hc]; simp
  | add _ _ ih ig => rw [map_add]; exact Submodule.add_mem _ ih ig
  | smul a _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

lemma scan_bad (h : Bad G r m n x) : scan G L P n x ∈ E G r (n-1) := by
  induction h with
  | @lo m n x h =>
    cases n
    · simp [scan]
    exact scan_E ha ex hl hpj h
  | mix hb he hk hk' ht hx => rw [scan_v ha ex hpj L hb hk hk']; simp
  | @hor m n b x hb hx ih =>
    rw [scan_h ha ex hpj L hb]
    apply Submodule.sub_mem _ (jm_bad ha ex hl _ (cut_mem ex hb) hx)
    cases n
    · simp [scan]
    exact hm ha hb ih
  | add _ _ ih ig => rw [map_add]; exact Submodule.add_mem _ ih ig
  | smul a _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

lemma scan_row (h : x ∈ row G r n k) : scan G L P (n+1) x ∈ E G r n := by
  refine row_ind (M := (E G r n).comap (scan G L P (n+1))) h
    (fun _ h => scan_E ha ex hl hpj h) ?_
  intro j t hj hj' _ _ z _
  have e := scan_v ha ex hpj L ex.small.unit hj' hj z n
  rw [Chain.mon,lp ha] at e
  change scan G L P (n+1) (pre A _ z) ∈ E G r n
  rw [e]; simp

omit hpj hl
def layer (G : Generator A U V) (r n : ℕ) := row G r n G.h ⊔ B G r (n+1) (n+1)

lemma split_mon (G : Generator A U V) (b : I → ZMod p) (k : ℕ) (x : Co p I) :
    pre A (Chain.mon G k b) x =
    pre A (Chain.mon G k (cut A b)) x + b A.e • T G k x := by
  simp [Chain.mon,cut_eq,lp ha,T]

lemma layer_pos (hb : b ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (ht : k+t ≤ r+1) (hx : x ∈ E G t n) : pre A (Chain.mon G k b) x ∈ layer G r n := by
  rw [split_mon ha ex]
  exact Submodule.add_mem _ (Submodule.mem_sup_right
    (Bad.mix (cut_mem ex hb) (by simp [cut,strip]) hk hk' ht hx))
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ (row_t hk hk' ht hk.le hx)))

lemma layer_pair (hb : b ∈ U) (hc : c ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (ht : k+t ≤ r+1) (hx : x ∈ E G t n) :
    pref A x ((raisePair G ^ k) (outer b c)) -
      c A.e • pre A b (T G k x) ∈ layer G r (n+1) := by
  rw [leading_outer ha hk,map_sum,sum_range_succ',map_nsmul,po]
  rw [Nat.choose_zero_right,one_smul]
  have tw : twist A (G.D*0) c = c := by funext i; simp [twist]
  rw [tw,Nat.sub_zero,power,rp ha,add_sub_assoc]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i hi
    rw [mem_range] at hi
    rw [map_nsmul,po,← Nat.cast_smul_eq_nsmul (R := ZMod p)]
    apply Submodule.smul_mem
    exact layer_pos ha ex hb (by omega) (by omega)
      (show i+1+(k-(i+1)+t) ≤ r+1 by omega)
      (prepend_mem (twMem ha ex.small _ hc) (by omega) le_rfl hx)
  · change pre A b (pre A (Chain.mon G k c) x) - _ ∈ layer G r (n+1)
    rw [split_mon ha ex,map_add,map_smul,add_sub_cancel_right]
    exact Submodule.mem_sup_right (Bad.hor hb
      (Bad.mix (cut_mem ex hc) (by simp [cut,strip]) hk hk' ht hx))

lemma layer_diff (hb : b ∈ U) (hk : k < G.h) (hk' : 0 < k)
    (ht : k+t ≤ r+1) (hx : x ∈ E G t n) :
    diffEnd A (pre A (Chain.mon G k b) x) - pre A b (T G k x) ∈ layer G r (n+1) := by
  have h := lead ha ex hb hk hk' ht hx
  have h' : pref A x ((raisePair G ^ k) (delta A b)) - pre A b (T G k x) ∈ layer G r (n+1) := by
    obtain ⟨f,hf,e⟩ := expansion ex.small hb
    have eb : ∑ i, shiftL A i b A.e • f i = b := by
      funext j
      have he := congrFun (congrFun e j) A.e
      simpa [delta,shiftL,ha.right,sum_apply,outer,mul_comm] using he.symm
    rw [e,map_sum,map_sum]
    rw [show pre A b (T G k x) = pre A (∑ i, shiftL A i b A.e • f i) (T G k x) by rw [eb]]
    rw [map_sum,LinearMap.sum_apply,← sum_sub_distrib]
    apply Submodule.sum_mem; intro i _
    rw [map_smul,LinearMap.smul_apply]
    exact layer_pair ha ex (hf i) (ex.small.left i b hb) hk hk' ht hx
  have a : diffEnd A (pre A (Chain.mon G k b) x) -
      (pref A x ((raisePair G ^ k) (delta A b)) - pre A (Chain.mon G k b) (diffEnd A x))
      ∈ layer G r (n+1) := Submodule.mem_sup_left (row_low h)
  convert (layer G r (n+1)).sub_mem ((layer G r (n+1)).add_mem a h')
    (layer_pos ha ex hb hk hk' ht (show diffEnd A x ∈ E G t (n+1) from raw_diff ha ex.small hx)) using 1
  abel

lemma base_pair (hb : b ∈ U) (h : Bad G r m n x) :
    pref A x (delta A b) ∈ B G r (m+2) (n+2) := by
  obtain ⟨f,hf,e⟩ := expansion ex.small hb
  rw [e,map_sum]
  apply Submodule.sum_mem; intro i _
  rw [po]
  exact Bad.hor (hf i) (Bad.hor (ex.small.left i b hb) h)

def full (G : Generator A U V) (r n : ℕ) :=
  layer G r n ⊔ (B G r n n).map (diffEnd A)

lemma full_h (hb : b ∈ U) (hx : x ∈ full G r n) :
    pre A b x ∈ full G r (n+1) := by
  obtain ⟨a,ha',_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w,hw,y,hy,rfl⟩ := Submodule.mem_sup.mp ha'
  rw [map_add,map_add]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · refine row_ind (M := (full G r (n+1)).comap (pre A b)) hw
        (fun _ h => Submodule.mem_sup_left (Submodule.mem_sup_left (row_low (hm ha hb h)))) ?_
      intro j t hj hj' _ ht x hx
      change pre A b (T G j x) ∈ full G r (n+1)
      have h := layer_diff ha ex (cut_mem ex hb) hj' hj ht hx
      rw [pre_cut] at h
      exact ((full G r (n+1)).sub_mem_iff_right
        (Submodule.mem_sup_right ⟨_,Bad.mix (cut_mem ex hb) (by simp [cut,strip]) hj' hj ht hx,rfl⟩)).mp
          (Submodule.mem_sup_left h)
    exact Submodule.mem_sup_left (Submodule.mem_sup_right (Bad.hor hb hy))
  · have h : diffEnd A (pre A b z) - (pref A z (delta A b) - pre A b (diffEnd A z))
        ∈ full G r (n+1) :=
      Submodule.mem_sup_left (Submodule.mem_sup_left (row_low (inv_le _ _ _ (df ha b z))))
    have u : diffEnd A (pre A b z) ∈ full G r (n+1) :=
      Submodule.mem_sup_right ⟨_,Bad.hor hb hz,rfl⟩
    have v : pref A z (delta A b) ∈ full G r (n+1) :=
      Submodule.mem_sup_left (Submodule.mem_sup_right (base_pair ha ex hb hz))
    exact ((full G r (n+1)).sub_mem_iff_right v).mp
      (((full G r (n+1)).sub_mem_iff_right u).mp h)

lemma spans (hx : x ∈ E G (r+1) (n+1)) : x ∈ full G r n := by
  induction n generalizing x with
  | _ =>
    refine E_ind (P := fun y => y ∈ full G r _) hx
      (fun _ h => Submodule.mem_sup_left (Submodule.mem_sup_left (row_low (inv_le _ _ _ h)))) ?_
      (fun _ _ => Submodule.add_mem _) (fun _ _ => Submodule.smul_mem _ _)
    intro y hy
    cases hy with
    | @cons _ _ j t x b hb hj ht hz =>
      change pre A (Chain.mon G j b) x ∈ full G r _
      by_cases e : j = 0
      · subst j; rw [Chain.mon,power,rp ha]
        have h := E_mono G (show t ≤ r+1 by omega) _ (pure_mem hz)
        solve
        | cases hz; exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (row_low (hm ha hb (pure_mem (.nil _)))))
        | apply full_h ha ex hb; solve_by_elim
      exact Submodule.mem_sup_left (layer_pos ha ex hb hj (by omega) ht (pure_mem hz))

include hl hpj
lemma scan_layer (h : x ∈ layer G r n) : scan G L P (n+1) x ∈ E G r n := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  have bz : Bad G r (n+1) (n+1) z := hz
  have e := scan_bad ha ex hl hpj bz
  rw [Nat.add_sub_cancel] at e
  exact (E G r n).add_mem (scan_row ha ex hl hpj hy) e

lemma contract_mix (hb : b ∈ U) (he : b A.e = 0) (hk : k < G.h) (hk' : 0 < k)
    (ht : k+t ≤ r+1) (hx : x ∈ E G t n) :
    scan G L P (n+2) (diffEnd A (pre A (Chain.mon G k b) x)) -
      pre A (Chain.mon G k b) x ∈ E G r (n+1) := by
  have h := scan_layer ha ex hl hpj (layer_diff ha ex hb hk hk' ht hx)
  have a := scan_v ha ex hpj L ex.small.unit hk hk' x n
  have j := jm_pre ha ex hl b ex.small.unit hk x
  rw [Chain.mon,lp ha] at a j
  rw [map_sub,scan_h ha ex hpj L hb,cut_eq,he,zero_smul,sub_zero] at h
  unfold T at h
  rw [a,map_zero,sub_zero,j,ite_eq_right hk'.ne',show pick A.e A.e = (1 : ZMod p) by simp [pick],
    one_smul] at h
  exact h

omit ha ex hl hpj in
lemma bad0 (h : Bad G r 0 n x) : x ∈ E G r n := by
  generalize e : 0 = m at h
  induction h with
  | lo h => exact h
  | mix | hor => omega
  | add _ _ ih ig => exact Submodule.add_mem _ (ih e) (ig e)
  | smul _ _ ih => exact Submodule.smul_mem _ _ (ih e)

lemma contract (h : Bad G r m n x) :
    scan G L P (n+1) (diffEnd A x) - x ∈ B G r (m-1) n := by
  induction h with
  | lo h =>
    exact Bad.lo (Submodule.sub_mem _ (scan_E ha ex hl hpj (raw_diff ha ex.small h)) h)
  | mix hb he hk hk' ht hx =>
    exact Bad.lo (contract_mix ha ex hl hpj hb he hk hk' ht hx)
  | add _ _ ih ig =>
    rw [map_add,map_add,add_sub_add_comm]
    exact Submodule.add_mem _ ih ig
  | smul a _ ih =>
    rw [map_smul,map_smul,← smul_sub]
    exact Submodule.smul_mem _ a ih
  | @hor m n b x hb hx ih =>
    cases m with
    | zero =>
      have hz := hm ha hb (bad0 hx)
      exact Bad.lo (Submodule.sub_mem _ (scan_E ha ex hl hpj (raw_diff ha ex.small hz)) hz)
    | succ m =>
      have h1 := scan_E ha ex hl hpj (inv_le G r (n+2) (df ha b x))
      rw [map_sub,map_sub,scan_h ha ex hpj L hb] at h1
      have h2 : scan G L P (n+1+1) (pref A x (delta A b)) ∈ E G r (n+1) :=
        by
          have bz : Bad G r (m+1+2) (n+2) (pref A x (delta A b)) := base_pair ha ex hb hx
          have e := scan_bad ha ex hl hpj bz
          rw [show n+2-1 = n+1 by omega] at e
          exact e
      have h3 : joinMap G L (cut A b) (diffEnd A x) ∈ B G r (m+1) (n+1) :=
        jm_B ha ex hl (cut_mem ex hb) (by simp [cut,strip]) (raw_diff ha ex.small (bad_E ha ex hx))
      have h4 : pre A b (scan G L P (n+1) (diffEnd A x) - x) ∈ B G r (m+1) (n+1) :=
        Bad.hor hb ih
      rw [map_sub] at h4
      let M := B G r (m+1) (n+1)
      change _ ∈ M
      convert M.add_mem (M.sub_mem (M.add_mem (Bad.lo h1) (Bad.lo h2)) h3) h4 using 1 <;> first | rfl | abel

lemma eliminate (h : Bad G r m n x)
    (hs : scan G L P (n+1) (diffEnd A x) ∈ E G r n) : x ∈ E G r n := by
  induction m with
  | zero => exact bad0 h
  | succ m ih =>
    exact ih (((B G r m n).sub_mem_iff_right (Bad.lo hs)).mp (contract ha ex hl hpj h))

lemma solve_all (n : ℕ) : Sol G L n := by
  induction n with
  | zero => exact zero_sol _ _
  | succ n ih =>
    intro r x hx hd hk
    obtain ⟨a,ha',_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (spans ha ex hx)
    obtain ⟨w,hw,b,hb,rfl⟩ := Submodule.mem_sup.mp ha'
    have dz : diffEnd A (diffEnd A z) = 0 := funext (diff_diff ha z)
    rw [map_add,dz,add_zero] at hd
    have hk' := ((ker G L (r+1)).add_mem_iff_left
      (kd ha ex hl (bad_E ha ex hz) (bad_ker ha ex hl hz))).mp hk
    have db : diffEnd A b ∈ row G r (n+1) G.h := by
      rw [map_add] at hd
      exact ((row G r (n+1) G.h).add_mem_iff_right (dr ha ex hw)).mp (row_low hd)
    have eb := eliminate ha ex hl hpj hb (scan_row ha ex hl hpj db)
    obtain ⟨y,hy,hyk,he⟩ := row_sol ha ex hl ih
      ((row G r n G.h).add_mem hw (row_low eb)) hd hk'
    refine ⟨z+y,Submodule.add_mem _ (bad_E ha ex hz) hy,
      Submodule.add_mem _ (bad_ker ha ex hl hz) hyk,?_⟩
    rw [map_add,← sub_sub,add_sub_cancel_right]
    exact he

end IndexGeometry.TOP05.HopfSeries.Columns.Kernel

namespace IndexGeometry.TOP05.HopfSeries.Columns
theorem shuffleKernel : shuffleKernelSpec := by
  intro p hp I _ _ A ha U V ex G L hl r n y hy hd hv
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP⟩ := Kernel.proj_exists ex G
  cases n with
  | zero =>
    left
    refine E_ind (P := fun x => x ∈ E G r 0) hy (fun _ h => inv_le _ _ _ h) ?_
      (fun _ _ => Submodule.add_mem _) (fun _ _ => Submodule.smul_mem _ _)
    intro x h; cases h; exact pure_mem (.nil _)
  | succ n =>
    obtain ⟨z,hz,_,he⟩ := Kernel.solve_all ha ex hl hP (n+1) r y hy hd (Kernel.mem_ker.mpr hv)
    exact Or.inr ⟨n,z,rfl,hz,he⟩

end IndexGeometry.TOP05.HopfSeries.Columns
