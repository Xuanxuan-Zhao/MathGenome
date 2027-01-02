import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfCoverTransgression
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfCoverFiltration
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Ring.Subring.Basic

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries.Transgression
open HopfRestrictionSpec Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {A : Tables p I} {U V : SpaceLetter p I} {G : Generator A U V}

lemma period (G : Generator A U V) : 0 < l G := by unfold l; split <;> decide

lemma ord_multiple (G : Generator A U V) (n : ℕ) :
    ord G (l G * n) = ord G (l G) * n := by
  unfold l ord
  split
  · rename_i h; simp [h]; omega
  · simp

lemma seed_mem (ha : Hopf A) (hp : Nat.Prime p) (ex : Extension A U V)
    (G : Generator A U V) : Seed G ∈ E G (ord G (l G)) (l G) := by
  have pre {j t r n : ℕ} {x : Co p I} (hj : j < G.h) (ht : j+t ≤ r)
      (hx : x ∈ E G t n) : prepend A (power A G.a j) x ∈ E G r (n+1) := by
    simpa only [lp ha] using prepend_mem ex.small.unit hj ht hx
  by_cases h : G.h = 2
  · simp only [Seed,l,ord,h]
    simpa [power,show dualProduct A (pick A.e) G.a = G.a from lp ha _] using
      pre (j := 1) (r := 1) (by omega) le_rfl (pure_mem (.nil (G := G) 0))
  have e : G.h = p := by rw [G.height] at *; split at h <;> simp_all
  simp only [Seed,l,ite_eq_right h]
  rw [show ord G 2 = p by simp [ord,e]]
  apply Submodule.sum_mem
  intro i hi
  split
  · exact Submodule.zero_mem _
  rename_i hn
  apply Submodule.smul_mem
  have := mem_range.mp hi
  exact pre (by omega) (by omega : i+(p-i) ≤ p)
    (pre (by omega) le_rfl (pure_mem (.nil 0)))

lemma powers_mem (ha : Hopf A) (hp : Nat.Prime p) (ex : Extension A U V)
    (G : Generator A U V) (n : ℕ) :
    cupPower (l G) (Seed G) n ∈ E G (ord G (l G)*n) (l G*n) := by
  induction n with
  | zero => simp only [Nat.mul_zero,cupPower]; exact pure_mem (.nil _)
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm,Nat.add_comm (l G*n),cupPower]
    exact raw_mul (seed_mem ha hp ex G) ih

lemma principal_of_error (ha : Hopf A) (hp : Nat.Prime p) (ex : Extension A U V)
    {z : Co p I} {n : ℕ}
    (err : z - cupPower (l G) (Seed G) n ∈ E G (ord G (l G)*n-1) (l G*n)) :
    Principal G z (l G*n) := by
  have eq : differential A 0 = 0 := (diffEnd A).map_zero
  rw [Principal,ord_multiple,Nat.mul_div_cancel_left _ (period G)]
  refine ⟨dvd_mul_right _ _,?_,fun _ => ⟨0,Submodule.zero_mem _,by simpa [eq]⟩⟩
  simpa using (E G (ord G (l G)*n) (l G*n)).add_mem
    (E_mono G (Nat.sub_le _ 1) _ err) (powers_mem ha hp ex G n)

lemma seed_one (G : Generator A U V) :
    cupPower (l G) (Seed G) 1 = Seed G := by
  have len : ∀ w, Seed G w ≠ 0 → w.length = l G := by
    intro w hw
    by_cases h : G.h = 2
    · simp only [Seed,ite_eq_left h] at hw
      match w with
      | [] | _::_::_ => simp [prepend,emptyWord] at hw
      | [_] => simp [l,h]
    simp only [Seed,ite_eq_right h,sum_apply] at hw
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hw
    split at hi
    · simp at hi
    match w with
    | [] | [_] | _::_::_::_ => simp [prepend,emptyWord] at hi
    | [_,_] => simp [l,h]
  funext w
  rw [cupPower,cupPower,cup]
  by_cases h : w.length ≤ l G
  · simp [List.take_of_length_le h,List.drop_eq_nil_of_le h,emptyWord]
  have hw : Seed G w = 0 := by by_contra e; exact h (len w e).le
  cases e : w.drop (l G) with
  | nil => exact (h (List.drop_eq_nil_iff.mp e)).elim
  | cons => simp [emptyWord,hw]

lemma seed_principal (ha : Hopf A) (hp : Nat.Prime p) (ex : Extension A U V)
    (G : Generator A U V) : Principal G (Seed G) (l G) := by
  have e := seed_one G
  simpa only [Nat.mul_one] using principal_of_error (G := G) (n := 1) (z := Seed G)
    ha hp ex (by rw [e,sub_self]; exact Submodule.zero_mem _)

lemma strip_mem (hu : Coordinates A U) {b : I → ZMod p} (hb : b ∈ U) :
    strip A b ∈ U := by
  convert U.sub_mem hb (U.smul_mem (b A.e) hu.unit) using 1
  funext i; by_cases h : i = A.e <;> simp [strip,pick,h]

lemma empty_closed (A : Tables p I) : diffEnd A emptyWord = 0 := by
  change differential A emptyWord = 0
  funext w
  match w with
  | [] | [_] => rfl
  | i::j::w =>
    have z : (fun l => emptyWord (p := p) (i::l)) = 0 := rfl
    rw [differential,z,show differential A 0 = 0 from (diffEnd A).map_zero]
    simp [emptyWord]

lemma seed_two (ha : Hopf A) (hp : Nat.Prime p) (ex : Extension A U V)
    (h : G.h = 2) :
    Principal G (Seed G) (l G) ∧ differential A (Seed G) ∈ Forms A U (l G+1) := by
  refine ⟨seed_principal ha hp ex G,?_⟩
  have hz : G.a A.e = 0 := by
    by_contra hn
    exact G.pos.ne' ((G.homogeneous _ hn).symm.trans (de ha))
  have he : strip A G.a = G.a := by
    funext i; by_cases e : i = A.e <;> simp [strip,e,hz]
  have hd : differential A emptyWord = 0 := empty_closed A
  have eq : differential A (Seed G) = fun w => match w with
      | [i,j] => shiftL A i G.a j
      | _ => 0 := by
    funext w
    simp only [Seed,ite_eq_left h]
    match w with
    | [] | [_] => rfl
    | i::j::w =>
      rw [differential]
      simp only [prepend,differential_scalar,hd,he]
      cases w <;> simp [emptyWord,shiftL]
  rw [eq,l,ite_eq_left h]
  refine ⟨?_,?_⟩
  · intro u v hu hv
    match u,v with
    | [],[j] => exact strip_mem ex.small (G.right j (by simpa [eq_comm] using hv))
    | [i],[] => exact strip_mem ex.small (G.left i (by simpa [eq_comm] using hu))
    | [],[] | [],_::_::_ | [_],_::_ | _::_::_,_ =>
      convert U.zero_mem using 1
      funext i; simp [strip]
  · intro w _ hw
    match w with
    | [] | [_] | _::_::_::_ => simp at hw
    | [_,_] => rfl

abbrev Ops (p : ℕ) (I : Type) := Module.End (ZMod p) (Co p I)

/-- Use the anticommutator in length one and the commutator in length two. -/
def bracket (G : Generator A U V) (L : Ops p I) : Module.End (ZMod p) (Ops p I) :=
  if G.h = 2 then LinearMap.mulRight (ZMod p) L + LinearMap.mulLeft (ZMod p) L
  else LinearMap.mulRight (ZMod p) L - LinearMap.mulLeft (ZMod p) L

lemma bracket_pow [Fact p.Prime] (G : Generator A U V) (L B : Ops p I) (t : ℕ) :
    (bracket G L ^ p^t) B = bracket G (L^(p^t)) B := by
  let X : Module.End (ZMod p) (Ops p I) := LinearMap.mulLeft (ZMod p) L
  let Y : Module.End (ZMod p) (Ops p I) := LinearMap.mulRight (ZMod p) L
  let _ : CharP (Module.End (ZMod p) (Ops p I)) p :=
    charP_of_injective_ringHom ((algebraMap (ZMod p) (Module.End (ZMod p) (Ops p I))).injective) p
  have hc : Commute Y X := LinearMap.ext fun b => mul_assoc L b L
  have h (n : ℕ) : (X^n) B = L^n * B ∧ (Y^n) B = B * L^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' X,pow_succ' Y, Module.End.mul_apply,Module.End.mul_apply,ih.1,ih.2]
      change L * (L^n * B) = _ ∧ B * L^n * L = _
      rw [← mul_assoc L,← pow_succ',mul_assoc,← pow_succ]
      exact ⟨rfl,rfl⟩
  unfold bracket
  split
  · change ((Y+X) ^ p^t) B = _
    rw [add_pow_char_pow_of_commute p t hc,LinearMap.add_apply,(h _).1,(h _).2]
    rfl
  · change ((Y-X) ^ p^t) B = _
    rw [sub_pow_char_pow_of_commute (R := Module.End (ZMod p) (Ops p I)) p t hc,LinearMap.sub_apply,(h _).1,(h _).2]
    rfl

lemma bracket_empty [Fact p.Prime] (G : Generator A U V) (L : Ops p I) (t : ℕ) :
    ((bracket G L ^ p^t) (diffEnd A)) emptyWord =
      differential A ((L^(p^t)) emptyWord) := by
  rw [bracket_pow]
  unfold bracket
  split
  · change diffEnd A _ + (L^(p^t)) (diffEnd A emptyWord) = _
    rw [empty_closed,map_zero,add_zero]; rfl
  · change diffEnd A _ - (L^(p^t)) (diffEnd A emptyWord) = _
    rw [empty_closed,map_zero,sub_zero]; rfl

lemma ord_pos (ha : Hopf A) (hp : p.Prime) (G : Generator A U V) :
    0 < ord G (l G) := by
  have := height_ge ha G hp
  unfold ord l; split <;> simp <;> omega

/-- Only the orbit of the seed requires a prescribed top term. -/
structure Leading (G : Generator A U V) (L : Ops p I) : Prop where
  lower : ∀ r s x, x ∈ E G r s → L x ∈ E G (ord G (l G) + r) (l G+s)
  top : ∀ n, L (cupPower (l G) (Seed G) n) - cupPower (l G) (Seed G) (n+1) ∈
    E G (ord G (l G)*(n+1)-1) (l G*(n+1))

lemma iterate_leading (ha : Hopf A) (hp : p.Prime)
    {L : Ops p I} (hL : Leading G L) (n : ℕ) :
    (L^n) emptyWord - cupPower (l G) (Seed G) n ∈ E G (ord G (l G)*n-1) (l G*n) := by
  induction n with
  | zero => simp [cupPower]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    cases n with
    | zero => simpa [cupPower] using hL.top 0
    | succ n =>
      have ht := hL.lower _ _ _ ih
      have e : ord G (l G) + (ord G (l G)*(n+1)-1) =
          ord G (l G)*((n+1)+1)-1 := by
        rw [Nat.mul_succ (ord G (l G)) (n+1),Nat.add_comm (ord G (l G)*(n+1))]
        exact (Nat.add_sub_assoc (Nat.mul_pos (ord_pos ha hp G) (Nat.succ_pos n)) _).symm
      rw [e,show l G + l G*(n+1) = l G*((n+1)+1) by rw [Nat.mul_succ (l G) (n+1),Nat.add_comm]] at ht
      simpa only [map_sub,sub_add_sub_cancel] using Submodule.add_mem _ ht (hL.top (n+1))

/-- It suffices to control the first bracket and stability on base operators.
The index of S records the number of copies of the seed. -/
lemma of_operator (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    {L : Ops p I} (hL : Leading G L) (S : ℕ → Ops p I → Prop)
    (init : S 1 (bracket G L (diffEnd A)))
    (step : ∀ n B, S n B → S (n+1) (bracket G L B))
    (ev : ∀ n B, S n B → B emptyWord ∈ Forms A U (l G*n+1)) :
    (∃ z, Principal G z (l G) ∧ differential A z ∈ Forms A U (l G + 1)) ∧
      ∀ b : ℕ, ∃ k ≥ b, 0 < k ∧ l G ∣ k ∧
        ∃ z, Principal G z k ∧ differential A z ∈ Forms A U (k + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs (m : ℕ) : S (m+1) ((bracket G L ^ (m+1)) (diffEnd A)) := by
    induction m with
    | zero => simpa using init
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact step _ _ ih
  have ht (t : ℕ) : ∃ z, Principal G z (l G*p^t) ∧
      differential A z ∈ Forms A U (l G*p^t+1) := by
    refine ⟨_,principal_of_error ha hp ex (iterate_leading ha hp hL (p^t)),?_⟩
    rw [← bracket_empty G L t]
    apply ev
    simpa only [Nat.sub_add_cancel (show 1 ≤ p^t from pow_pos hp.pos t)] using hs (p^t-1)
  refine ⟨by simpa using ht 0, fun b => ⟨l G*p^b,?_,Nat.mul_pos (period G)
    (pow_pos hp.pos _),dvd_mul_right _ _,ht b⟩⟩
  exact (Nat.lt_two_pow_self (n := b)).le.trans
    ((Nat.pow_le_pow_left hp.two_le b).trans (Nat.le_mul_of_pos_left _ (period G)))
variable (A) in
lemma leibniz (s : ℕ) (x y : List I → ZMod p) (w : List I) :
    differential A (cup s x y) w =
      cup (s+1) (differential A x) y w + (-1)^s * cup s x (differential A y) w := by
  induction s generalizing x w with
  | zero =>
    have h : differential A x (w.take 1) = 0 := by cases w <;> simp [differential]
    simp [cup, h]
    exact differential_scalar A (x []) y w
  | succ s ih =>
    match w with
    | [] => simp [cup, differential]
    | [i] => simp [cup, differential]
    | i :: j :: w =>
      rw [differential]
      have e : (fun l => cup (s+1) x y (i :: l)) = cup s (fun l => x (i :: l)) y := by
        funext l
        simp [cup]
      rw [e, ih]
      simp only [cup, List.take_succ_cons, List.drop_succ_cons, differential, pow_succ,
        sub_mul, Finset.sum_mul, mul_assoc]
      ring

def Result (G : Generator A U V) : Prop :=
  (∃ z, Principal G z (l G) ∧ differential A z ∈ Forms A U (l G + 1)) ∧
    ∀ b : ℕ, ∃ k ≥ b, 0 < k ∧ l G ∣ k ∧
      ∃ z, Principal G z k ∧ differential A z ∈ Forms A U (k + 1)

lemma closed_lift (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    {z : Co p I} (hz : z - Seed G ∈ E G (ord G (l G)-1) (l G))
    (hd : differential A z ∈ Invisible A) : Result G := by
  have h (n : ℕ) : differential A (cupPower (l G) z n) ∈ Invisible A := by
    induction n with
    | zero => rw [cupPower,show differential A emptyWord = 0 from empty_closed A]
              exact Submodule.zero_mem _
    | succ n ih =>
      intro w hw
      rw [cupPower,leibniz,inv_cup_left hd _ _ w hw,inv_cup_right ih _ _ w hw]
      ring
  let L : Ops p I := {
    toFun := cup (l G) z
    map_add' := by intros; funext w; simp [cup,mul_add]
    map_smul' := by intros; funext w; simp [cup,mul_left_comm] }
  have hl : Leading G L := by
    constructor
    · intro r s x hx
      exact raw_mul (show z ∈ E G (ord G (l G)) (l G) by
        simpa using Submodule.add_mem _ (E_mono G (Nat.sub_le _ 1) _ hz) (seed_mem ha hp ex G)) hx
    intro n
    have e := raw_mul hz (powers_mem ha hp ex G n)
    rw [show ord G (l G)-1 + ord G (l G)*n = ord G (l G)*(n+1)-1 by
          rw [Nat.mul_succ,Nat.add_comm (_-1),Nat.add_sub_assoc (ord_pos ha hp G)],
        show l G + l G*n = l G*(n+1) by rw [Nat.mul_succ,Nat.add_comm]] at e
    convert e using 1
    funext w
    simp [L,cupPower,cup,sub_mul]
  have eq (n : ℕ) : (L^n) emptyWord = cupPower (l G) z n := by
    induction n with
    | zero => simp [cupPower]
    | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,cupPower]; rfl
  have aux (n : ℕ) : ∃ x, Principal G x (l G*n) ∧ differential A x ∈ Forms A U (l G*n+1) := by
    refine ⟨_,principal_of_error ha hp ex (iterate_leading ha hp hl n),?_⟩
    rw [eq]; exact Invisible_Forms A _ _ (h n)
  exact ⟨by simpa using aux 1, fun b => ⟨l G*(b+1),
    Nat.le_succ b |>.trans (Nat.le_mul_of_pos_left _ (period G)),
    Nat.mul_pos (period G) (Nat.succ_pos b),dvd_mul_right _ _,aux _⟩⟩

lemma primitive_two (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    (h : G.h = 2) (prim : ∀ i j, i ≠ A.e → j ≠ A.e → shiftL A i G.a j = 0) :
    Result G := by
  apply closed_lift ha hp ex (z := Seed G) (by simp)
  intro w hw
  rw [Seed,ite_eq_left h,diff_prefix ha _ _ _ hw,
    show differential A emptyWord = 0 from empty_closed A]
  match w with
  | [] | [_] => simp [prepend,prefixPair]
  | i::j::w =>
    simp only [List.mem_cons,not_or] at hw
    simp [prefixPair,prepend,delta,prim i j (Ne.symm hw.1) (Ne.symm hw.2.1)]

section Contraction
variable (G : Generator A U V)
def parityLetter (i : I) : ZMod p := (-1)^(A.deg i * G.D)
def cut (i k : I) : ZMod p := if k = A.e then 0 else ∑ a, G.a a * A.d i a k

def homotopy (x : List I → ZMod p) : List I → ZMod p
  | [] => 0
  | i :: w => (∑ a, cut G i a * x (a :: w)) +
      parityLetter G i * homotopy (fun u => x (i :: u)) w

def defect (i j k : I) :=
  (∑ a, A.m i j a * cut G a k) -
  (∑ a, cut G i a * A.m a j k) - parityLetter G i * (∑ a, cut G j a * A.m i a k)

def commutator (x : List I → ZMod p) (w : List I) :=
  differential A (homotopy G x) w - homotopy G (differential A x) w
variable (A)
omit [DecidableEq I] in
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
variable {A}

lemma homotopy_sub (x y : List I → ZMod p) (w : List I) :
    homotopy G (fun l => x l - y l) w = homotopy G x w - homotopy G y w := by
  induction w generalizing x y with
  | nil => simp [homotopy]
  | cons i l ih =>
    rw [homotopy, homotopy, homotopy, ih (fun u => x (i :: u)) (fun u => y (i :: u))]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

lemma homotopy_sum (f : I → ZMod p) (x : I → List I → ZMod p) (w : List I) :
    homotopy G (fun l => ∑ a, f a * x a l) w =
      ∑ a, f a * homotopy G (x a) w := by
  induction w generalizing x with
  | nil => simp [homotopy]
  | cons i l ih =>
    rw [homotopy, ih (fun a u => x a (i :: u))]
    simp only [homotopy, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (A)
def front (i : I) (x : List I → ZMod p) : List I → ZMod p
  | [] => 0
  | j :: w => ∑ a, A.m i j a * x (a :: w)

omit [DecidableEq I] in
lemma diff_head (i : I) (x : List I → ZMod p) (l : List I) :
    differential A x (i :: l) = front A i x l - differential A (fun u => x (i :: u)) l := by
  cases l <;> simp [front,differential]

variable {A}

lemma comm_head (i : I) (x : List I → ZMod p) (l : List I) :
    commutator G x (i :: l) =
      front A i (homotopy G x) l - parityLetter G i * homotopy G (front A i x) l -
      (∑ a, cut G i a * front A a x l) -
      parityLetter G i * commutator G (fun u => x (i :: u)) l := by
  have he : (fun u => homotopy G x (i :: u)) = (fun u =>
      (∑ a, cut G i a * x (a :: u)) + parityLetter G i * homotopy G (fun v => x (i :: v)) u) :=
    funext fun _ => by rw [homotopy]
  have hd : (fun u => differential A x (i :: u)) = (fun u =>
      front A i x u - differential A (fun v => x (i :: v)) u) := funext (diff_head _ _ _)
  unfold commutator
  rw [diff_head, he, cobar_add, diff_sum A _ (fun a u => x (a :: u)),
    differential_scalar, homotopy, hd, homotopy_sub]
  simp only [diff_head A _ x, mul_sub, Finset.sum_sub_distrib]
  ring

variable {G}

lemma comm_pair (ha : Hopf A) (G : Generator A U V) (i j : I) (x : List I → ZMod p) (w : List I) :
    commutator G x (i :: j :: w) =
      (∑ k, defect G i j k * x (k :: w)) -
      parityLetter G i * commutator G (fun u => x (i :: u)) (j :: w) := by
  rw [comm_head,front,homotopy]
  have hh : (fun l => front A i x (j :: l)) = (fun l => ∑ a, A.m i j a * x (a :: l)) :=
    funext fun l => by rw [front]
  rw [hh,homotopy_sum G _ (fun a u => x (a :: u))]
  have he (a : I) : A.m i j a * (parityLetter G a * homotopy G (fun u => x (a :: u)) w) =
      parityLetter G i * (parityLetter G j * (A.m i j a * homotopy G (fun u => x (a :: u)) w)) := by
    by_cases hm : A.m i j a = 0
    · simp [hm]
    · unfold parityLetter; rw [← ha.mul_deg i j a hm,Nat.add_mul,pow_add]; ring
  simp only [homotopy,front,defect,mul_add,Finset.sum_add_distrib,he,sub_mul,
    Finset.sum_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k a => A.m i j a * (cut G a k * x (k :: w))),
      Finset.sum_comm (f := fun k a => cut G i a * (A.m a j k * x (k :: w)))]
  rw [Finset.sum_comm (f := fun k a => parityLetter G i * (cut G j a * (A.m i a k * x (k :: w))))]
  ring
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

variable (G)
lemma hom_scalar (a : ZMod p) (x : Co p I) (w : List I) :
    homotopy G (fun l => a * x l) w = a * homotopy G x w := by
  induction w generalizing x with
  | nil => simp [homotopy]
  | cons i l ih =>
    rw [homotopy,homotopy,ih (fun u => x (i :: u))]
    simp [mul_add,mul_sum,mul_left_comm]

def homEnd : Ops p I where
  toFun := homotopy G
  map_add' x y := by
    funext w
    have h := homotopy_sub G (fun l => x l + y l) y w
    simpa using! (sub_eq_iff_eq_add.mp h.symm)
  map_smul' a x := funext (hom_scalar G a x)

def leftCup (n : ℕ) (z : Co p I) : Ops p I where
  toFun := cup n z
  map_add' := by intros; funext w; simp [cup,mul_add]
  map_smul' := by intros; funext w; simp [cup,mul_left_comm]

def advance : Ops p I := leftCup 1 (Seed G) -
  (diffEnd A * homEnd G - homEnd G * diffEnd A)

lemma advance_apply (x : Co p I) (w : List I) :
    advance G x w = cup 1 (Seed G) x w - commutator G x w := rfl

lemma first_bracket (ha : Hopf A) (h : G.h = 2) :
    bracket G (advance G) (diffEnd A) = leftCup 2 (differential A (Seed G)) := by
  have dd : diffEnd A * diffEnd A = 0 := LinearMap.ext fun x => funext (diff_diff ha x)
  rw [bracket,ite_eq_left h]
  let D := diffEnd A
  let H := homEnd G
  let Z := leftCup 1 (Seed G)
  change D * (Z - (D*H-H*D)) + (Z - (D*H-H*D)) * D = _
  have hd : D*D = 0 := dd
  rw [mul_sub,mul_sub,← mul_assoc D D,hd,zero_mul,sub_mul,sub_mul,
    mul_assoc H D,hd,mul_zero,mul_assoc D H]
  rw [show D * Z - (0 - D * (H * D)) + (Z * D - (D * (H * D) - 0)) =
    D * Z + Z * D by abel]
  apply LinearMap.ext
  intro x
  funext w
  change differential A (cup 1 (Seed G) x) w + cup 1 (Seed G) (differential A x) w = _
  rw [leibniz]
  simp
  rfl
end Contraction

section Residue
variable (G : Generator A U V)

def reduced := delta A G.a - outer G.a (pick A.e) - outer (pick A.e) G.a

lemma generator_zero (ha : Hopf A) : G.a A.e = 0 := by
  by_contra hn
  exact G.pos.ne' ((G.homogeneous _ hn).symm.trans (de ha))

lemma reduced_base [Fact p.Prime] (ha : Hopf A) (ex : Extension A U V) :
    reduced G ∈ pairs G 0 := by
  refine outer_span (U := U) _ ?_ ?_ _ fun b hb c hc =>
    pair_mem (mono_zero ha G hb) (mono_zero ha G hc) le_rfl
  · intro i
    by_cases hi : i = A.e
    · convert U.zero_mem using 1
      funext j; simp [reduced,delta,outer,hi,generator_zero G ha,pick,shiftL,ha.left]
    convert U.sub_mem (G.left i hi) (U.smul_mem (G.a i) ex.small.unit) using 1
    funext j; simp [reduced,delta,outer,pick,hi]
  · intro j
    by_cases hj : j = A.e
    · convert U.zero_mem using 1
      funext i; simp [reduced,delta,outer,hj,generator_zero G ha,pick,shiftL,ha.right]
    convert U.sub_mem (G.right j hj) (U.smul_mem (G.a j) ex.small.unit) using 1
    funext i; simp [reduced,delta,outer,pick,hj,shiftL,shiftR,mul_comm]

lemma cut_action (ha : Hopf A) (f : I → ZMod p) (i : I) :
    ∑ k, cut G i k * f k = prod A G.a f i - G.a i * f A.e := by
  have e (k : I) : cut G i k = (∑ a, G.a a * A.d i a k) - pick A.e k * G.a i := by
    by_cases h : k = A.e <;> simp [cut,h,pick,rc ha]
  simp only [e,sub_mul,sum_sub_distrib,sum_mul,prod_apply,mul_sum]
  congr 1
  · rw [sum_comm]; simp [mul_assoc]
  · simp [pick]

lemma cross_left (ha : Hopf A) (z : Arr p I) (i j : I) :
    crossPair A (outer G.a (pick A.e)) z i j = prod A G.a (fun k => z k j) i := by
  simp only [crossPair,LinearMap.coe_mk,AddHom.coe_mk,outer,pick,mul_ite,mul_one,
    mul_zero,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,
    ite_true,de ha,Nat.mul_zero,pow_zero,ha.counit]
  simp [prod_apply,mul_sum,mul_assoc,mul_left_comm,mul_comm]

lemma cross_right (ha : Hopf A) (z : Arr p I) (i j : I) :
    crossPair A (outer (pick A.e) G.a) z i j = parityLetter G i * prod A G.a (z i) j := by
  simp [crossPair,outer,pick,ha.counit,ite_mul,mul_ite]
  simp only [prod_apply,mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases e : G.a u = 0
  · simp [e]
  rw [G.homogeneous _ e]
  unfold parityLetter
  ring

lemma defect_action (ha : Hopf A) (f : I → ZMod p) (hf : f A.e = 0) (i j : I) :
    ∑ k, defect G i j k * f k = crossPair A (reduced G) (delta A f) i j +
      G.a i * f j + parityLetter G i * f i * G.a j := by
  have e (a : I) : ∑ k, cut G a k * f k = prod A G.a f a := by
    simp [cut_action G ha,hf]
  have h (g : I → I → ZMod p) (b : I → ZMod p) :
      ∑ k, (∑ a, b a * g a k) * f k = ∑ a, b a * ∑ k, g a k * f k := by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have dl : delta A f A.e j = f j := by simp [delta,shiftL,ha.left]
  have dr : delta A f i A.e = f i := by simp [delta,shiftL,ha.right]
  simp only [defect,sub_mul,sum_sub_distrib,mul_assoc (parityLetter G i),← mul_sum]
  rw [h (fun a k => cut G a k),h (fun a k => A.m a j k),h (A.m i)]
  simp only [e]
  change delta A (prod A G.a f) i j - (∑ a, cut G i a * delta A f a j) -
    parityLetter G i * (∑ a, cut G j a * delta A f i a) = _
  rw [delta_prod ha,cut_action G ha (fun a => delta A f a j),cut_action G ha,
    dl,dr,reduced,map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,
    Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,cross_left G ha,cross_right G ha]
  ring
end Residue

section Signed
def parity (G : Generator A U V) (x : Co p I) (w : List I) :=
  (-1 : ZMod p)^(w.length + (w.map A.deg).sum * G.D) * x w

lemma parity_cons (G : Generator A U V) (x : Co p I) (i : I) (w : List I) :
    parity G x (i :: w) = -parityLetter G i * parity G (fun u => x (i :: u)) w := by
  unfold parity parityLetter
  rw [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,
    show w.length+1+(A.deg i*G.D+(w.map A.deg).sum*G.D) =
      1+A.deg i*G.D+(w.length+(w.map A.deg).sum*G.D) by omega, pow_add,pow_add]
  ring

omit [Fintype I] [DecidableEq I] in
lemma cup_assoc (n m : ℕ) (x y z : List I → ZMod p) :
    cup (n+m) (cup n x y) z = cup n x (cup m y z) := by
  funext w
  simp [cup, List.take_take, List.drop_drop, List.drop_take, mul_assoc]
lemma comm_smul (ha : Hopf A) (G : Generator A U V) (a : ZMod p) (x : List I → ZMod p) (w : List I) :
    commutator G (fun l => a * x l) w = a * commutator G x w := by
  induction w generalizing x with
  | nil => simp [commutator,differential,homotopy]
  | cons i l ih =>
    cases l with
    | nil => simp [commutator,differential,homotopy]
    | cons j w =>
      rw [comm_pair ha, comm_pair ha, ih (fun u => x (i :: u)),mul_sub,Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
      · ring

lemma comm_cup (ha : Hopf A) (G : Generator A U V) (s : ℕ) (x y : List I → ZMod p) (w : List I) :
    commutator G (cup s x y) w =
      cup (s+1) (commutator G x) y w + cup s (parity G x) (commutator G y) w := by
  induction s generalizing x w with
  | zero =>
    have h : commutator G x (w.take 1) = 0 := by
      cases w <;> simp [commutator,differential,homotopy]
    simp [cup,h,parity]
    exact comm_smul ha G (x []) y w
  | succ s ih =>
    match w with
    | [] => simp [cup,commutator,differential,homotopy]
    | [i] => simp [cup,commutator,differential,homotopy]
    | i :: j :: w =>
      rw [comm_pair ha]
      have e : (fun l => cup (s+1) x y (i :: l)) = cup s (fun l => x (i :: l)) y := by
        funext l
        simp [cup]
      rw [e,ih]
      simp only [cup,List.take_succ_cons,List.drop_succ_cons,parity_cons,comm_pair ha,
        sub_mul,Finset.sum_mul,mul_assoc]
      ring
def homogeneousBar (A : Tables p I) (l d : ℕ) (x : List I → ZMod p) :=
  ∀ w, x w ≠ 0 → w.length = l ∧ (w.map A.deg).sum = d

lemma cut_degree (ha : Hopf A) (G : Generator A U V) (i k : I) (h : cut G i k ≠ 0) :
    A.deg i = G.D + A.deg k := by
  unfold cut at h
  split at h
  · contradiction
  · obtain ⟨a,_,he⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [← ha.cop_deg _ _ _ (right_ne_zero_of_mul he),G.homogeneous _ (left_ne_zero_of_mul he)]
lemma defect_degree (ha : Hopf A) (G : Generator A U V) (i j k : I) (h : defect G i j k ≠ 0) :
    A.deg i + A.deg j = G.D + A.deg k := by
  by_contra hn
  apply h
  unfold defect
  have h₁ : ∑ a, A.m i j a * cut G a k = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_contra e
    exact hn ((ha.mul_deg i j a (left_ne_zero_of_mul e)).trans
      (cut_degree ha _ _ _ (right_ne_zero_of_mul e)))
  have h₂ : ∑ a, cut G i a * A.m a j k = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_contra e
    have := cut_degree ha _ _ _ (left_ne_zero_of_mul e)
    have := ha.mul_deg _ _ _ (right_ne_zero_of_mul e)
    omega
  have h₃ : ∑ a, cut G j a * A.m i a k = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_contra e
    have := cut_degree ha _ _ _ (left_ne_zero_of_mul e)
    have := ha.mul_deg _ _ _ (right_ne_zero_of_mul e)
    omega
  rw [h₁,h₂,h₃]; ring

variable {x y : List I → ZMod p} {s' l d d' : ℕ}

lemma comm_homogeneous (ha : Hopf A) (G : Generator A U V) (hx : homogeneousBar A l d x) :
    homogeneousBar A (l+1) (d+G.D) (commutator G x) := by
  suffices h : ∀ (w : List I) (u : List I),
      commutator G (fun v => x (u ++ v)) w ≠ 0 →
      (u ++ w).length = l+1 ∧ ((u ++ w).map A.deg).sum = d + G.D by
    simpa [homogeneousBar] using fun w => h w []
  intro w
  induction w with
  | nil => simp [commutator,differential,homotopy]
  | cons i w ih =>
    cases w with
    | nil => simp [commutator,differential,homotopy]
    | cons j w =>
      intro u he
      rw [comm_pair ha] at he
      by_cases hh : ∑ k, defect G i j k * x (u ++ k :: w) = 0
      · rw [hh,zero_sub,neg_ne_zero] at he
        simpa using ih (u ++ [i]) (by simpa using right_ne_zero_of_mul he)
      obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
      have hw := hx _ (right_ne_zero_of_mul hk)
      have hd := defect_degree ha _ _ _ _ (left_ne_zero_of_mul hk)
      simp only [List.length_append,List.length_cons,List.map_append,List.map_cons,
        List.sum_append,List.sum_cons] at hw ⊢
      omega

omit [Fintype I] [DecidableEq I] in
lemma cup_homogeneous (hx : homogeneousBar A l d x) (hy : homogeneousBar A s' d' y) :
    homogeneousBar A (l+s') (d+d') (cup l x y) := by
  intro w h
  obtain ⟨h₁,h₂⟩ := hx _ (left_ne_zero_of_mul h)
  obtain ⟨h₃,h₄⟩ := hy _ (right_ne_zero_of_mul h)
  rw [← List.take_append_drop l w,List.length_append,List.map_append,List.sum_append,
    h₁,h₂,h₃,h₄]
  exact ⟨rfl,rfl⟩

end Signed

def residual (G : Generator A U V) (n : ℕ) (x : Co p I) :=
  advance G x - cup n (parity G x) (Seed G)

lemma bracket_cup (ha : Hopf A) (G : Generator A U V) (h : G.h = 2)
    (n : ℕ) (x : Co p I) (hx : parity G x = -x) :
    bracket G (advance G) (leftCup n x) = leftCup (n+1) (residual G n x) := by
  rw [bracket,ite_eq_left h]
  apply LinearMap.ext
  intro y
  funext w
  change cup n x (advance G y) w + advance G (cup n x y) w =
    cup (n+1) (residual G n x) y w
  have e := congrFun (cup_assoc 1 n (Seed G) x y) w
  rw [Nat.add_comm 1] at e
  have f := congrFun (cup_assoc n 1 x (Seed G) y) w
  rw [advance_apply,comm_cup ha,hx]
  simp only [residual,hx,cup,Pi.neg_apply,Pi.sub_apply,advance_apply] at e f ⊢
  simp only [sub_mul,neg_mul,e,f]
  ring

lemma seed_letter (h : G.h = 2) (i : I) (w : List I) (ha : Hopf A) :
    Seed G (i::w) = G.a i * emptyWord w := by
  by_cases e : i = A.e <;> simp [Seed,h,prepend,strip,e,generator_zero G ha]

lemma residual_cons (ha : Hopf A) (h : G.h = 2) (n : ℕ) (x : Co p I) (b : I → ZMod p)
    (w : List I) (hw : A.e ∉ w) :
    residual G (n+1) (prepend A b x) w =
      (-prefixPair A x (crossPair A (reduced G) (delta A (strip A b))) -
        prepend A (twist A G.D b) (residual G n x)) w := by
  match w with
  | [] | [_] =>
    simp [residual,advance_apply,commutator,cup,differential,homotopy,prepend,
      prefixPair,Seed,h,parity,emptyWord]
  | i::j::w =>
    simp only [List.mem_cons,not_or] at hw
    have hi := Ne.symm hw.1
    have hj := Ne.symm hw.2.1
    have he := defect_action G ha (strip A b) (by simp [strip]) i j
    have ep (u : List I) : parity G (prepend A b x) (i::u) =
        -parityLetter G i * (strip A b i * parity G x u) := by
      rw [parity_cons]
      simp [parity,prepend,mul_left_comm]
    have ec : commutator G (fun l => prepend A b x (i::l)) (j::w) =
        strip A b i * commutator G x (j::w) := comm_smul ha G _ x _
    simp only [residual,Pi.sub_apply,Pi.neg_apply,advance_apply,comm_pair ha,
      cup,List.take_succ_cons,List.drop_succ_cons,List.take_zero,List.drop_zero,
      ep,seed_letter h _ _ ha,emptyWord,prefixPair,ite_eq_right (not_or.mpr ⟨hi,hj⟩),prepend]
    simp only [← mul_assoc,← sum_mul,he,comm_smul ha G (strip A b i) x]
    simp only [strip,ite_eq_right hi,ite_eq_right hj,twist,parityLetter]
    ring

lemma mono_left (ha : Hopf A) (hu : Coordinates A U)
    {k : ℕ} {f b : I → ZMod p} (hb : b ∈ U) (hf : MonoLetter G k f) :
    MonoLetter G k (prod A b f) := by
  obtain ⟨c,hc',rfl⟩ := hf
  exact ⟨_,hu.mul _ _ hb hc',(pa ha _ _ _).symm⟩

lemma cross_zero (ha : Hopf A) (hu : Coordinates A U)
    {r : ℕ} {y z : Arr p I} (hy : y ∈ pairs G 0) (hz : z ∈ pairs G r) :
    crossPair A y z ∈ pairs G r := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hx
  | mem y hy =>
    obtain ⟨k,l,f,g,hkl,⟨b,hb,rfl⟩,⟨c,hc',rfl⟩,rfl⟩ := hy
    obtain rfl : k = 0 := by omega
    obtain rfl : l = 0 := by omega
    rw [power,rp ha,rp ha]
    induction hz using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    | mem z hz =>
      obtain ⟨i,j,f,g,hij,⟨u,hu',rfl⟩,hg,rfl⟩ := hz
      have e : outer (prod A u (power A G.a i)) g =
          ∑ n ∈ univ.image A.deg, outer (prod A (component A n u) (power A G.a i)) g := by
        conv_lhs => rw [splitDeg ha u]
        funext a d; simp [outer,map_sum,LinearMap.sum_apply,sum_apply,sum_mul]
      rw [e,map_sum]
      apply Submodule.sum_mem
      intro n _
      rw [cross_outer (hm ha (hc u n) (hpw ha G.homogeneous i))]
      exact pair_mem (mono_left ha hu hb ⟨_,hu.graded _ _ hu',rfl⟩)
        (mono_left ha hu (twMem ha hu _ hc') hg) hij

lemma stripped_mono (ha : Hopf A) (hu : Coordinates A U)
    {j : ℕ} {b : I → ZMod p} (hb : b ∈ U) :
    MonoLetter G j (strip A (prod A b (power A G.a j))) := by
  cases j with
  | zero => rw [power,rp ha]; exact mono_zero ha G (strip_mem hu hb)
  | succ j =>
    refine ⟨b,hb,?_⟩
    funext i
    by_cases e : i = A.e
    · subst i
      rw [strip,ite_eq_left rfl,prod_apply]
      symm
      apply sum_eq_zero
      intro a _
      rw [mul_sum]
      apply sum_eq_zero
      intro k _
      by_cases he : power A G.a (j+1) k = 0
      · simp [he]
      have hk := hpw ha G.homogeneous (j+1) k he
      have hd := Nat.mul_pos (Nat.succ_pos j) G.pos
      have : A.d A.e a k = 0 := by
        by_contra hn
        have e := ha.cop_deg _ _ _ hn
        rw [de ha] at e
        exact hd.ne' (hk.symm.trans (Nat.eq_zero_of_add_eq_zero_left e))
      simp [this]
    simp [strip,e]

lemma hom_inv (G : Generator A U V) {x : Co p I} (hx : x ∈ Invisible A) :
    homEnd G x ∈ Invisible A := by
  intro w hw
  change homotopy G x w = 0
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.mem_cons,not_or] at hw
    rw [homotopy,ih (x := fun u => x (i::u))
      (fun u hu => hx _ (by simp [hw.1,hu])) hw.2,mul_zero,add_zero]
    apply sum_eq_zero
    intro a _
    by_cases he : a = A.e
    · simp [cut,he]
    rw [hx _ (by simp [Ne.symm he,hw.2]),mul_zero]

lemma empty_residual (h : G.h = 2) : residual G 0 emptyWord = 0 := by
  have he : homEnd G emptyWord = 0 := by
    funext w
    change homotopy G emptyWord w = 0
    cases w with
    | nil => rfl
    | cons i w =>
      rw [homotopy,show (fun u => emptyWord (p := p) (i::u)) = 0 from rfl,
        show homotopy G 0 = 0 from map_zero (homEnd G)]
      simp [emptyWord]
  rw [residual,advance,LinearMap.sub_apply,LinearMap.sub_apply,Module.End.mul_apply,
    Module.End.mul_apply,he,empty_closed,map_zero,map_zero,sub_zero,sub_zero]
  apply sub_eq_zero.mpr
  funext w
  change cup 1 _ _ w = _
  match w with
  | [] | [_] | _::_::_ => simp [cup,parity,Seed,h,prepend,emptyWord]

lemma residual_mem [Fact p.Prime] (ha : Hopf A) (ex : Extension A U V)
    (h : G.h = 2) {r n : ℕ} {x : Co p I} (hx : x ∈ E G r n) :
    residual G n x ∈ E G r (n+1) := by
  refine E_ind (P := fun x => residual G n x ∈ E G r (n+1)) hx ?_ ?_ ?_ ?_
  · intro x he
    apply inv_le
    exact (Invisible A).sub_mem ((Invisible A).sub_mem (inv_cup_right he 1 (Seed G))
      ((Invisible A).sub_mem (inv_diff ha (hom_inv G he)) (hom_inv G (inv_diff ha he))))
      (inv_cup_left (x := parity G x) (fun w hw => by simp [parity,he w hw]) _ _)
  · intro y hy
    clear hx
    induction hy with
    | nil => rw [empty_residual h]; exact Submodule.zero_mem _
    | @cons r n j t y b hb hj ht hy ih =>
      obtain ⟨c,hc',he⟩ := stripped_mono (G := G) (j := j) ha ex.small hb
      have hd := delta_monomial ha ex.small G hc' j
      rw [← he] at hd
      have hr := pair_prepend (cross_zero ha ex.small (reduced_base G ha ex) hd)
        hj ht (pure_mem hy)
      obtain ⟨d,hd',he'⟩ := mono_twist ha ex.small
        (show MonoLetter G j (prod A b (power A G.a j)) from ⟨b,hb,rfl⟩) G.D
      have hs := prepend_mem hd' hj ht ih
      rw [← he'] at hs
      exact of_agree (inv_le _ _ _) (Submodule.sub_mem _ (Submodule.neg_mem _ hr) hs)
        (residual_cons ha h n y _)
  · intro x y hx hy
    convert Submodule.add_mem _ hx hy using 1
    funext w
    simp [residual,cup,parity,mul_add,add_mul]
    ring
  · intro c x hx
    convert Submodule.smul_mem _ c hx using 1
    funext w
    simp [residual,cup,parity]
    ring

lemma parity_mem (ha : Hopf A) (hu : Coordinates A U)
    {r n : ℕ} {x : Co p I} (hx : x ∈ E G r n) : parity G x ∈ E G r n := by
  refine E_ind (P := fun x => parity G x ∈ E G r n) hx ?_ ?_ ?_ ?_
  · intro x he
    exact inv_le _ _ _ (fun w hw => by simp [parity,he w hw])
  · intro y hy
    clear hx
    induction hy with
    | nil =>
      convert pure_mem (Pure.nil (G := G) _) using 1
      funext w; cases w <;> simp [parity,emptyWord]
    | @cons r n j t y b hb hj ht hy ih =>
      obtain ⟨d,hd,he⟩ := mono_twist ha hu
        (show MonoLetter G j (prod A b (power A G.a j)) from ⟨b,hb,rfl⟩) G.D
      have hs := prepend_mem hd hj ht ih
      rw [← he] at hs
      convert Submodule.neg_mem _ hs using 1
      funext w
      cases w with
      | nil => simp [parity,prepend]
      | cons i w =>
        rw [parity_cons]
        by_cases hi : i = A.e <;> simp [parity,prepend,strip,hi,twist,parityLetter,
          prod_apply,dualProduct,mul_left_comm,mul_comm,mul_assoc]
  · intro x y hx hy
    convert Submodule.add_mem _ hx hy using 1
    funext w; simp [parity,mul_add]
  · intro c x hx
    convert Submodule.smul_mem _ c hx using 1
    funext w; simp [parity,mul_left_comm]

lemma seed_weight (ha : Hopf A) (h : G.h = 2) : homogeneousBar A 1 G.D (Seed G) := by
  intro w hw
  match w with
  | [] => simp [Seed,h,prepend] at hw
  | [i] =>
    rw [seed_letter h _ _ ha] at hw
    simp [G.homogeneous _ (left_ne_zero_of_mul hw)]
  | i::j::w => simp [seed_letter h _ _ ha,emptyWord] at hw

lemma parity_weight (hp : p.Prime) (h : G.h = 2) {n m : ℕ} {x : Co p I}
    (hx : homogeneousBar A (n+m) (n*G.D) x) :
    parity G x = (-1 : ZMod p)^m • x := by
  have e : (-1 : ZMod p) ^ (1 + G.D*G.D) = 1 := by
    have h' : G.D % 2 = 1 ∨ p = 2 := by
      by_contra hn
      have he := G.height
      rw [ite_eq_right hn] at he
      exact hn (.inr (he.symm.trans h))
    rcases h' with hd|rfl
    · have ho : Odd G.D := Nat.odd_iff.mpr hd
      rw [pow_add,pow_mul,ho.neg_one_pow,ho.neg_one_pow]; simp
    · rw [show (-1 : ZMod 2) = 1 by decide]; simp
  funext w
  by_cases hw : x w = 0
  · simp [parity,hw]
  obtain ⟨hl,hd⟩ := hx w hw
  simp only [parity,hl,hd,Pi.smul_apply,smul_eq_mul]
  rw [show n+m+n*G.D*G.D = n*(1+G.D*G.D)+m by ring,pow_add,
    Nat.mul_comm n,pow_mul,e,one_pow,one_mul]

lemma right_power (h : G.h = 2) (n : ℕ) :
    cup n (cupPower 1 (Seed G) n) (Seed G) = cupPower 1 (Seed G) (n+1) := by
  induction n with
  | zero =>
    funext w
    match w with
    | [] | [_] | _::_::_ => simp [cupPower,cup,emptyWord,Seed,h,prepend]
  | succ n ih =>
    conv_lhs => rw [cupPower,Nat.add_comm n,cup_assoc]
    rw [ih]; rfl

lemma advance_leading [hp : Fact p.Prime] (ha : Hopf A) (ex : Extension A U V)
    (h : G.h = 2) : Leading G (advance G) := by
  have hl : l G = 1 := by simp [l,h]
  have ho : ord G (l G) = 1 := by simp [hl,ord]
  constructor
  · intro r s x hx
    have ht := raw_mul (parity_mem ha ex.small hx) (seed_mem ha hp.out ex G)
    rw [Nat.add_comm r,Nat.add_comm s] at ht
    have he := residual_mem ha ex h hx
    rw [← hl, Nat.add_comm s] at he
    simpa [residual] using Submodule.add_mem _ (E_mono G (Nat.le_add_left _ _) _ he) ht
  · intro n
    rw [ho,hl,one_mul,Nat.add_sub_cancel]
    have hw : homogeneousBar A (n+0) (n*G.D) (cupPower 1 (Seed G) n) := by
      induction n with
      | zero =>
        intro w hw; cases w <;> simp_all [cupPower,emptyWord]
      | succ n ih =>
        rw [cupPower,Nat.succ_mul,Nat.add_comm n,Nat.add_comm (n*G.D)]
        exact cup_homogeneous (seed_weight ha h) ih
    have he := powers_mem ha hp.out ex G n
    rw [ho,hl,one_mul] at he
    have hr := residual_mem ha ex h he
    simpa only [residual,parity_weight hp.out h hw,pow_zero,one_smul,right_power h] using hr

lemma first_weight (ha : Hopf A) (h : G.h = 2) :
    homogeneousBar A 2 G.D (differential A (Seed G)) := by
  intro w hw
  match w with
  | [] | [_] => exact (hw rfl).elim
  | i::j::w =>
    have e : (fun l => Seed G (i::l)) = fun l => G.a i * emptyWord l :=
      funext (seed_letter h i · ha)
    rw [differential,e,differential_scalar,
      show differential A emptyWord = 0 from empty_closed A] at hw
    simp only [Pi.zero_apply,mul_zero,sub_zero] at hw
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hw
    have ht := seed_weight ha h _ (right_ne_zero_of_mul hk)
    simpa [← ha.mul_deg i j k (left_ne_zero_of_mul hk),add_assoc] using ht

lemma residual_weight (ha : Hopf A) (h : G.h = 2)
    {n d : ℕ} {x : Co p I} (hx : homogeneousBar A n d x) :
    homogeneousBar A (n+1) (d+G.D) (residual G n x) := by
  have ht : homogeneousBar A n d (parity G x) :=
    fun w hw => hx _ (right_ne_zero_of_mul hw)
  intro w hw
  rw [residual,Pi.sub_apply,advance_apply] at hw
  by_cases e : cup n (parity G x) (Seed G) w = 0
  · rw [e,sub_zero] at hw
    by_cases he : commutator G x w = 0
    · rw [he,sub_zero] at hw
      rw [Nat.add_comm n,Nat.add_comm d]
      exact cup_homogeneous (seed_weight ha h) hx w hw
    exact comm_homogeneous ha G hx w he
  exact cup_homogeneous ht (seed_weight ha h) w e

theorem height_two (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    (h : G.h = 2) : Result G := by
  let : Fact p.Prime := ⟨hp⟩
  have hl : l G = 1 := by simp [l,h]
  let S (n : ℕ) (B : Ops p I) := ∃ x ∈ E G 0 (n+1),
    homogeneousBar A (n+1) (n*G.D) x ∧ B = leftCup (n+1) x
  apply of_operator ha hp ex (advance_leading ha ex h) S
  · refine ⟨_,?_,?_,first_bracket G ha h⟩
    · rw [E_base ha G ex]
      simpa [hl] using (seed_two ha hp ex h).2
    · simpa using first_weight ha h
  · rintro n B ⟨x,hx,hw,rfl⟩
    have he : parity G x = -x := by simpa using parity_weight hp h hw
    exact ⟨_,residual_mem ha ex h hx,by rw [Nat.succ_mul]; exact residual_weight ha h hw,
      bracket_cup ha G h (n+1) x he⟩
  · rintro n B ⟨x,hx,hw,rfl⟩
    rw [hl,one_mul,← E_base ha G ex]
    change cup (n+1) x emptyWord ∈ _
    simpa using raw_mul hx (pure_mem (Pure.nil (G := G) 0))

section Even
variable {z : Co p I}

/-- Insert a two-letter cochain at each slot with alternating sign. -/
def insertPair (T : I → I → I → ZMod p) (x : Co p I) : Co p I
  | [] => 0
  | [_] => 0
  | i::j::w => (∑ a, T i j a * x (a::w)) - insertPair T (fun u => x (i::u)) (j::w)

variable (T : I → I → I → ZMod p)

lemma insert_add (x y : Co p I) (w : List I) :
    insertPair T (x+y) w = insertPair T x w + insertPair T y w := by
  induction w generalizing x y with
  | nil => simp [insertPair]
  | cons i w ih =>
    cases w with
    | nil => simp [insertPair]
    | cons j w =>
      rw [insertPair,insertPair,insertPair,show (fun u => (x+y) (i::u)) = (fun u => x (i::u)) + (fun u => y (i::u)) from rfl,ih (fun u => x (i::u)) (fun u => y (i::u))]
      simp [mul_add,sum_add_distrib]; ring

lemma insert_scalar (c : ZMod p) (x : Co p I) (w : List I) :
    insertPair T (fun u => c * x u) w = c * insertPair T x w := by
  induction w generalizing x with
  | nil => simp [insertPair]
  | cons i w ih =>
    cases w with
    | nil => simp [insertPair]
    | cons j w =>
      rw [insertPair,insertPair,ih (fun u => x (i::u))]
      simp [mul_sub,mul_sum,mul_left_comm]

def insEnd : Ops p I where
  toFun := insertPair T
  map_add' x y := funext (insert_add T x y)
  map_smul' c x := funext (insert_scalar T c x)

lemma insert_cup (s : ℕ) (x y : Co p I) (w : List I) :
    insertPair T (cup s x y) w = cup (s+1) (insertPair T x) y w +
      (-1)^s * cup s x (insertPair T y) w := by
  induction s generalizing x w with
  | zero =>
    have h : insertPair T x (w.take 1) = 0 := by cases w <;> simp [insertPair]
    simp [cup,h]; exact insert_scalar T (x []) y w
  | succ s ih =>
    match w with
    | [] | [_] => simp [cup,insertPair]
    | i::j::w =>
      rw [insertPair]
      have e : (fun l => cup (s+1) x y (i :: l)) = cup s (fun l => x (i :: l)) y := by
        funext l; simp [cup]
      rw [e,ih]
      simp only [cup,List.take_succ_cons,List.drop_succ_cons,insertPair,pow_succ,
        sub_mul,sum_mul,mul_assoc]
      ring

def evenStep (A : Tables p I) (z : Co p I) : Ops p I :=
  leftCup 2 z + (diffEnd A * insEnd T + insEnd T * diffEnd A)

lemma even_first (ha : Hopf A) (h : G.h ≠ 2) (z : Co p I) :
    bracket G (evenStep T A z) (diffEnd A) = leftCup 3 (differential A z) := by
  rw [bracket,ite_eq_right h]
  let D := diffEnd A
  let H := insEnd T
  let Z := leftCup 2 z
  change D * (Z + (D*H+H*D)) - (Z + (D*H+H*D)) * D = _
  have hd : D*D = 0 := LinearMap.ext fun x => funext (diff_diff ha x)
  rw [mul_add,mul_add,← mul_assoc D D,hd,zero_mul,add_mul,add_mul,
    mul_assoc H D,hd,mul_zero,mul_assoc D H,zero_add,add_zero,add_sub_add_right_eq_sub]
  apply LinearMap.ext
  intro x
  funext w
  change differential A (cup 2 z x) w - cup 2 z (differential A x) w = _
  rw [leibniz]
  simp
  rfl

def evenError (A : Tables p I) (z : Co p I) (s : ℕ) (x : Co p I) :=
  evenStep T A z x - cup s x z

lemma even_cup (A : Tables p I) (z : Co p I) (s : ℕ) (x y : Co p I) :
    evenStep T A z (cup s x y) =
      cup (s+2) (evenError T A z s x) y + cup s x (evenStep T A z y) := by
  have d (s : ℕ) (x y : Co p I) : diffEnd A (cup s x y) =
      cup (s+1) (diffEnd A x) y + ((-1 : ZMod p)^s) • cup s x (diffEnd A y) :=
    funext (leibniz A s x y)
  have u (s : ℕ) (x y : Co p I) : insEnd T (cup s x y) =
      cup (s+1) (insEnd T x) y + ((-1 : ZMod p)^s) • cup s x (insEnd T y) :=
    funext (insert_cup T s x y)
  have e := cup_assoc 2 s z x y
  rw [Nat.add_comm 2] at e
  have f := cup_assoc s 2 x z y
  funext w
  have e' := congrFun e w
  have f' := congrFun f w
  simp only [evenError,evenStep,LinearMap.add_apply,Module.End.mul_apply,d,u,map_add,map_smul]
  simp only [leftCup,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,cup,pow_succ,add_mul,sub_mul] at e' f' ⊢
  simp only [e',f']
  ring_nf
  simp [Nat.mul_comm s 2,pow_mul]

lemma error_product (A : Tables p I) (z : Co p I) (s t : ℕ) (x y : Co p I) :
    evenError T A z (s+t) (cup s x y) =
    cup (s+2) (evenError T A z s x) y + cup s x (evenError T A z t y) := by
  unfold evenError
  rw [even_cup,cup_assoc]
  funext w
  simp only [evenError,cup,Pi.sub_apply,Pi.add_apply]
  ring

lemma insert_inv (ht : ∀ i j, T i j A.e = 0) {x : Co p I} (hx : x ∈ Invisible A) :
    insEnd T x ∈ Invisible A := by
  intro w hw
  change insertPair T x w = 0
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    cases w with
    | nil => rfl
    | cons j w =>
      simp only [List.mem_cons,not_or] at hw
      rw [insertPair,ih (x := fun u => x (i::u))
        (fun u hu => hx _ (by simp [hw.1,hu])) (by simpa using hw.2),sub_zero]
      apply sum_eq_zero
      intro a _
      by_cases he : a = A.e
      · simp [he,ht]
      rw [hx _ (by simp [Ne.symm he,hw.2.2]),mul_zero]

lemma error_unit (A : Tables p I) (z : Co p I)
    (hz : ∀ w, z w ≠ 0 → w.length = 2) : evenError T A z 0 emptyWord = 0 := by
  have he : insEnd T emptyWord = 0 := by
    funext w
    change insertPair T emptyWord w = 0
    match w with
    | [] | [_] => rfl
    | i::j::w =>
      rw [insertPair,show (fun u => emptyWord (p := p) (i::u)) = 0 from rfl,
        show insertPair T 0 = 0 from map_zero (insEnd T)]
      simp [emptyWord]
  rw [evenError,evenStep,LinearMap.add_apply,LinearMap.add_apply,Module.End.mul_apply,
    Module.End.mul_apply,he,empty_closed,map_zero,map_zero,add_zero,add_zero]
  apply sub_eq_zero.mpr
  funext w
  change cup 2 z emptyWord w = _
  by_cases h : w.length ≤ 2
  · simp [cup,emptyWord,List.take_of_length_le h,List.drop_eq_nil_of_le h]
  have hw : z w = 0 := by by_contra e; exact h (hz w e).le
  simp only [cup,hw,List.drop_zero,mul_zero]
  cases e : w.drop 2 with
  | nil => exact (h (List.drop_eq_nil_iff.mp e)).elim
  | cons => simp [emptyWord]

def letter (A : Tables p I) (b : I → ZMod p) := prepend A b emptyWord

lemma letter_cup (A : Tables p I) (b : I → ZMod p) (x : Co p I) :
    cup 1 (letter A b) x = prepend A b x := by
  funext w
  cases w <;> simp [cup,letter,prepend,emptyWord]

lemma error_mem (ha : Hopf A) (ht : ∀ i j, T i j A.e = 0)
    (hz : ∀ w, z w ≠ 0 → w.length = 2)
    (locality : ∀ j < G.h, ∀ b ∈ U, evenError T A z 1
      (letter A (prod A b (power A G.a j))) ∈ E G j 3)
    {r n : ℕ} {x : Co p I} (hx : x ∈ E G r n) : evenError T A z n x ∈ E G r (n+2) := by
  refine E_ind (P := fun x => evenError T A z n x ∈ E G r (n+2)) hx ?_ ?_ ?_ ?_
  · intro x he
    apply inv_le
    exact (Invisible A).sub_mem ((Invisible A).add_mem (inv_cup_right he 2 z)
      ((Invisible A).add_mem (inv_diff ha (insert_inv T ht he))
        (insert_inv T ht (inv_diff ha he)))) (inv_cup_left he _ _)
  · intro y hy
    clear hx
    induction hy with
    | nil => rw [error_unit T A z hz]; exact Submodule.zero_mem _
    | @cons r n j t y b hb hj ht hy ih =>
      have hm : letter A (prod A b (power A G.a j)) ∈ E G j 1 :=
        prepend_mem hb hj le_rfl (pure_mem (.nil 0))
      rw [← letter_cup,Nat.add_comm n 1,error_product]
      apply E_mono G ht
      apply Submodule.add_mem
      · rw [show 1+n+2 = 3+n by omega]
        exact raw_mul (locality j hj b hb) (pure_mem hy)
      rw [Nat.add_assoc]
      exact raw_mul hm ih
  · intro x y hx hy
    convert Submodule.add_mem _ hx hy using 1
    funext w; simp [evenError,cup,add_mul]; ring
  · intro c x hx
    convert Submodule.smul_mem _ c hx using 1
    funext w; simp [evenError,cup]; ring

lemma powers_right (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    (G : Generator A U V) (n : ℕ) :
    cup (l G*n) (cupPower (l G) (Seed G) n) (Seed G) =
      cupPower (l G) (Seed G) (n+1) := by
  induction n with
  | zero =>
    have he := seed_one G
    rw [he]
    funext w; simp [cup,cupPower,emptyWord]
  | succ n ih =>
    conv_lhs => rw [cupPower,Nat.mul_succ,Nat.add_comm,cup_assoc]
    rw [ih]; rfl

lemma length_two_reduction (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    (h : G.h ≠ 2) (ht : ∀ i j, T i j A.e = 0)
    (hz : ∀ w, z w ≠ 0 → w.length = 2)
    (hz' : z - Seed G ∈ E G (p-1) 2) (hd : differential A z ∈ Forms A U 3)
    (locality : ∀ j < G.h, ∀ b ∈ U, evenError T A z 1
      (letter A (prod A b (power A G.a j))) ∈ E G j 3) :
    Result G := by
  let : Fact p.Prime := ⟨hp⟩
  have hl : l G = 2 := by simp [l,h]
  have he : G.h = p := by rw [G.height] at h ⊢; split at h <;> simp_all
  have ho : ord G (l G) = p := by simp [hl,ord,he]
  have hs := seed_mem ha hp ex G
  rw [ho,hl] at hs
  have hz'' : z ∈ E G p 2 := by
    simpa using Submodule.add_mem _ (E_mono G (Nat.sub_le _ 1) _ hz') hs
  have hL : Leading G (evenStep T A z) := by
    constructor
    · intro r s x hx
      have hr := error_mem T ha ht hz locality hx
      have hm := raw_mul hx hz''
      rw [ho,hl,Nat.add_comm p,Nat.add_comm 2]
      simpa [evenError] using Submodule.add_mem _ (E_mono G (Nat.le_add_right _ _) _ hr) hm
    · intro n
      have hm := powers_mem ha hp ex G n
      have eq := powers_right ha hp ex G n
      rw [ho,hl] at hm
      rw [hl] at eq
      have ht' := raw_mul hm hz'
      rw [ho,hl,Nat.mul_succ,Nat.mul_succ,← eq,Nat.add_sub_assoc hp.pos]
      convert Submodule.add_mem _ (E_mono G (Nat.le_add_right _ _) _
        (error_mem T ha ht hz locality hm)) ht' using 1
      funext w
      simp [evenError,cup,mul_sub]
  let S (n : ℕ) (B : Ops p I) := ∃ x ∈ E G 0 (2*n+1), B = leftCup (2*n+1) x
  apply of_operator ha hp ex hL S
  · exact ⟨_,by rw [E_base ha G ex]; exact hd,even_first T ha h z⟩
  · rintro n B ⟨x,hx,rfl⟩
    have hm := Submodule.neg_mem _ (error_mem T ha ht hz locality hx)
    unfold S
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega]
    refine ⟨_,hm,?_⟩
    rw [bracket,ite_eq_right h]
    apply LinearMap.ext
    intro y
    change cup (2*n+1) x (evenStep T A z y) - evenStep T A z (cup (2*n+1) x y) = _
    rw [even_cup]
    funext w
    change _ = cup _ _ _ w
    simp [cup]
  · rintro n B ⟨x,hx,rfl⟩
    rw [hl,← E_base ha G ex]
    change cup (2*n+1) x emptyWord ∈ _
    simpa using raw_mul hx (pure_mem (Pure.nil (G := G) 0))
end Even

section Triple
abbrev Triple (p : ℕ) (I : Type) := I → I → I → ZMod p
def faceL (A : Tables p I) (z : Arr p I) : Triple p I :=
  fun i j k => delta A (fun a => z a k) i j
def faceR (A : Tables p I) (z : Arr p I) : Triple p I :=
  fun i j k => delta A (z i) j k
def twPair (A : Tables p I) (n : ℕ) (z : Arr p I) : Arr p I :=
  fun i j => (-1)^((A.deg i + A.deg j)*n) * z i j

def tripleMul (A : Tables p I) : Triple p I →ₗ[ZMod p] Triple p I →ₗ[ZMod p] Triple p I where
  toFun t := {
    toFun := fun q i j k => ∑ a, ∑ b, A.d i a b *
      crossPair A (twPair A (A.deg b) (t a)) (q b) j k
    map_add' := by intros; funext; simp [mul_add,sum_add_distrib]
    map_smul' := by intros; funext; simp [mul_sum,mul_left_comm] }
  map_add' := by
    intros; ext; simp [twPair,crossPair,mul_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro c t
    have e (n : ℕ) (x : Arr p I) : twPair A n (c • x) = c • twPair A n x := by
      funext i j; simp [twPair,mul_left_comm]
    ext; simp [e,mul_left_comm,mul_sum]

lemma triple_alt (A : Tables p I) (t q : Triple p I) (i j k : I) :
    tripleMul A t q i j k = ∑ u, ∑ v, A.d k u v *
      crossPair A (fun a c => t a c u) (twPair A (A.deg u) (fun b d => q b d v)) i j := by
  simp only [tripleMul,crossPair,LinearMap.coe_mk,AddHom.coe_mk,twPair,mul_sum]
  conv_rhs =>
    arg 2; ext u
    rw [sum_comm]
    arg 2; ext a
    rw [sum_comm]
    arg 2; ext b
    rw [sum_comm]
    arg 2; ext c
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext a
    rw [sum_comm]
    arg 2; ext b
    rw [sum_comm]
    arg 2; ext c
    rw [sum_comm]
  iterate 6 apply sum_congr rfl; intro _ _
  simp only [Nat.add_mul,pow_add]
  ring

lemma twist_delta (ha : Hopf A) (n : ℕ) (f : I → ZMod p) :
    twPair A n (delta A f) = delta A (twist A n f) := by
  funext i j
  simp only [twPair,twist,delta,shiftL,mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases e : A.m i j k = 0
  · simp [e]
  rw [ha.mul_deg i j k e]; ring

lemma faceR_mul (ha : Hopf A) (z q : Arr p I) :
    faceR A (crossPair A z q) = tripleMul A (faceR A z) (faceR A q) := by
  funext i j k
  have e : crossPair A z q i = ∑ a, ∑ b, A.d i a b • prod A (twist A (A.deg b) (z a)) (q b) := by
    funext l
    simp only [crossPair,LinearMap.coe_mk,AddHom.coe_mk,twist,prod_apply,sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_sum]
    iterate 4 apply sum_congr rfl; intro _ _
    simp only [Nat.mul_comm]
    ring
  change shift A true j (crossPair A z q i) k = _
  rw [e]
  simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul,tripleMul,
    LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change _ * delta A (prod A _ _) j k = _ *
    crossPair A (twPair A _ (delta A (z a))) (delta A (q b)) j k
  rw [twist_delta ha,delta_prod ha]

lemma faceL_mul (ha : Hopf A) (z q : Arr p I) :
    faceL A (crossPair A z q) = tripleMul A (faceL A z) (faceL A q) := by
  funext i j k
  have e : (fun l => crossPair A z q l k) = ∑ u, ∑ v, A.d k u v •
      prod A (fun a => z a u) (twist A (A.deg u) (fun b => q b v)) := by
    funext l
    simp only [crossPair,LinearMap.coe_mk,AddHom.coe_mk,twist,prod_apply,sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_sum]
    conv_rhs =>
      arg 2; ext u
      rw [sum_comm]
      arg 2; ext a
      rw [sum_comm]
    conv_rhs =>
      rw [sum_comm]
      arg 2; ext a
      rw [sum_comm]
    iterate 4 apply sum_congr rfl; intro _ _
    ring
  rw [triple_alt]
  change shift A true i (fun l => crossPair A z q l k) j = _
  rw [e]
  simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change _ * delta A (prod A _ _) i j = _ *
    crossPair A (delta A (fun l => z l a)) (twPair A _ (delta A (fun l => q l b))) i j
  rw [twist_delta ha,delta_prod ha]

lemma face_eq (ha : Hopf A) (f : I → ZMod p) :
    faceL A (delta A f) = faceR A (delta A f) := by
  funext i j k
  simp only [faceL,faceR,delta,shiftL,mul_sum,← mul_assoc]
  rw [sum_comm,sum_comm (f := fun a b => A.m j k a * A.m i a b * f b)]
  exact sum_congr rfl fun b _ => by rw [← sum_mul,← sum_mul,ha.assoc]

def row (f : I → ZMod p) (z : Arr p I) : Triple p I := fun i => f i • z
def col (z : Arr p I) (f : I → ZMod p) : Triple p I := fun i j k => z i j * f k

lemma unit_row (ha : Hopf A) (z : Arr p I) (t : Triple p I) (i j k : I) :
    tripleMul A (row (pick A.e) z) t i j k =
      crossPair A (twPair A (A.deg i) z) (t i) j k := by
  have e (a b : I) : twPair A (A.deg b) (row (pick A.e) z a) =
      (pick A.e a : ZMod p) • twPair A (A.deg b) z := by
    funext i j; simp [row,twPair,mul_left_comm]
  simp only [tripleMul,LinearMap.coe_mk,AddHom.coe_mk,e,map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  simp [tripleMul,e,pick,ha.counit,mul_ite,ite_mul]

lemma unit_col (ha : Hopf A) (z : Arr p I) (t : Triple p I) (i j k : I) :
    tripleMul A (col z (pick A.e)) t i j k =
      crossPair A z (fun a b => t a b k) i j := by
  rw [triple_alt]
  have e (a : I) : (fun i j => col z (pick A.e) i j a) = (pick A.e a : ZMod p) • z := by
    funext i j; simp [col,mul_comm]
  simp only [e,map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  simp [e,pick,ha.counit,ite_mul,mul_ite,twPair,de ha]
  rw [show twPair A 0 (fun b d => t b d k) = (fun b d => t b d k) by funext b d; simp [twPair]]

def triples (G : Generator A U V) (r : ℕ) : Submodule (ZMod p) (Triple p I) :=
  Submodule.span (ZMod p) {w | ∃ k l f y, k+l ≤ r ∧ MonoLetter G k f ∧ y ∈ pairs G l ∧ w = row f y}

lemma row_mem {k l r : ℕ} {f : I → ZMod p} {y : Arr p I} (hf : MonoLetter G k f)
    (hy : y ∈ pairs G l) (h : k+l ≤ r) : row f y ∈ triples G r :=
  Submodule.subset_span ⟨k,l,f,y,h,hf,hy,rfl⟩

lemma faceR_mem [Fact p.Prime] (ha : Hopf A) (hu : Coordinates A U)
    {r : ℕ} {z : Arr p I} (hz : z ∈ pairs G r) : faceR A z ∈ triples G r := by
  induction hz using Submodule.span_induction with
  | zero =>
    convert (triples G r).zero_mem using 1
    funext i j k; simp [faceR,delta,shiftL]
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1
    funext i j k; simp [faceR,delta,shiftL,mul_add,sum_add_distrib]
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    funext i j k; simp [faceR,delta,shiftL,mul_sum,mul_left_comm]
  | mem z hz =>
    obtain ⟨k,l,f,g,hkl,hf,⟨c,hc',rfl⟩,rfl⟩ := hz
    convert row_mem hf (delta_monomial ha hu G hc' l) hkl using 1
    funext i j k; simp [faceR,row,delta,outer,shiftL,mul_sum,mul_left_comm]

lemma twPair_mem (ha : Hopf A) (hu : Coordinates A U)
    {r : ℕ} {z : Arr p I} (hz : z ∈ pairs G r) (n : ℕ) : twPair A n z ∈ pairs G r := by
  induction hz using Submodule.span_induction with
  | zero =>
    convert (pairs G r).zero_mem using 1
    funext i j; simp [twPair]
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1
    funext i j; simp [twPair,mul_add]
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    funext i j; simp [twPair,mul_left_comm]
  | mem z hz =>
    obtain ⟨k,l,f,g,hkl,hf,hg,rfl⟩ := hz
    convert pair_mem (mono_twist ha hu hf n) (mono_twist ha hu hg n) hkl using 1
    funext i j; simp [twPair,twist,outer,Nat.add_mul,pow_add]; ring

lemma triple_row {n : ℕ} {b : I → ZMod p} (hb : Homogeneous A n b)
    (a : I → ZMod p) (x y : Arr p I) :
    tripleMul A (row a x) (row b y) =
      row (prod A a b) (crossPair A (twPair A n x) y) := by
  have e (i j : I) : twPair A (A.deg j) (row a x i) = a i • twPair A (A.deg j) x := by
    funext u v; simp [twPair,row,mul_left_comm]
  funext i j k
  simp only [tripleMul,LinearMap.coe_mk,AddHom.coe_mk,e,map_smul,LinearMap.smul_apply]
  simp only [row,map_smul,Pi.smul_apply,smul_eq_mul,prod_apply,mul_sum,sum_mul]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  by_cases h : b t = 0
  · simp [h]
  rw [hb _ h]; ring

lemma triple_zero (ha : Hopf A) (hu : Coordinates A U)
    {r : ℕ} {y z : Triple p I} (hy : y ∈ triples G 0) (hz : z ∈ triples G r) :
    tripleMul A y z ∈ triples G r := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hx
  | mem y hy =>
    obtain ⟨k,l,f,g,hkl,⟨b,hb,rfl⟩,hg,rfl⟩ := hy
    obtain rfl : k = 0 := by omega
    obtain rfl : l = 0 := by omega
    rw [power,rp ha]
    induction hz using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    | mem z hz =>
      obtain ⟨i,j,f,v,hij,⟨u,hu',rfl⟩,hv,rfl⟩ := hz
      have e : row (prod A u (power A G.a i)) v =
          ∑ n ∈ univ.image A.deg, row (prod A (component A n u) (power A G.a i)) v := by
        conv_lhs => rw [splitDeg ha u]
        funext a d m; simp [row,map_sum,LinearMap.sum_apply,sum_apply,sum_mul]
      rw [e,map_sum]
      apply Submodule.sum_mem
      intro n _
      rw [triple_row (hm ha (hc u n) (hpw ha G.homogeneous i))]
      exact row_mem (mono_left ha hu hb ⟨_,hu.graded _ _ hu',rfl⟩)
        (cross_zero ha hu (twPair_mem ha hu hg _) hv) hij

def values3 (A : Tables p I) (x : Co p I) : Triple p I := fun i j k =>
  if i = A.e ∨ j = A.e ∨ k = A.e then 0 else x [i,j,k]

lemma values3_base (ha : Hopf A) (hu : Coordinates A U)
    {x : Co p I} (hx : x ∈ E G 0 3) : values3 A x ∈ triples G 0 := by
  refine E_ind (P := fun x => values3 A x ∈ triples G 0) hx ?_ ?_ ?_ ?_
  · intro x h
    convert (triples G 0).zero_mem using 1
    funext i j k
    simp only [values3]
    split
    · rfl
    rename_i hn
    exact h _ (by simpa [eq_comm] using hn)
  · intro x h
    cases h with
    | @cons _ _ j t y b hb hj ht hy =>
      obtain rfl : j = 0 := by omega
      obtain rfl : t = 0 := by omega
      cases hy with
      | @cons _ _ k u z c hc hk hu' hz =>
        obtain rfl : k = 0 := by omega
        obtain rfl : u = 0 := by omega
        cases hz with
        | @cons _ _ m v w d hd hm hv hw =>
          obtain rfl : m = 0 := by omega
          cases hw
          have he (a : I → ZMod p) : dualProduct A a (power A G.a 0) = a := rp ha a
          rw [he,he,he]
          convert row_mem (mono_zero ha G (strip_mem hu hb))
            (pair_mem (mono_zero ha G (strip_mem hu hc)) (mono_zero ha G (strip_mem hu hd))
              le_rfl) le_rfl using 1
          funext i j k
          by_cases hi : i = A.e <;> by_cases hj : j = A.e <;> by_cases hk : k = A.e <;>
            simp [values3,row,outer,strip,hi,hj,hk,prepend,emptyWord]
  · intro x y hx hy
    convert Submodule.add_mem _ hx hy using 1
    funext i j k; simp [values3]; split <;> simp
  · intro c x hx
    convert Submodule.smul_mem _ c hx using 1
    funext i j k; simp [values3,mul_ite]

def co3 (A : Tables p I) (z : Triple p I) : Co p I
  | [i,j,k] => if i = A.e ∨ j = A.e ∨ k = A.e then 0 else z i j k
  | _ => 0

lemma co3_mem {r : ℕ} {z : Triple p I} (hz : z ∈ triples G r) (hr : r < G.h) :
    co3 A z ∈ E G r 3 := by
  induction hz using Submodule.span_induction with
  | zero =>
    convert (E G r 3).zero_mem using 1
    funext w; match w with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ => simp [co3]
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1
    funext w; match w with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [co3]
    | [_,_,_] => simp [co3]; split <;> simp
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    funext w; match w with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ => simp [co3,mul_ite]
  | mem z hz =>
    obtain ⟨k,l,f,y,hkl,⟨b,hb,rfl⟩,hy,rfl⟩ := hz
    convert prepend_mem hb (by omega : k < G.h) hkl
      (pair_prepend hy (by omega) le_rfl (pure_mem (.nil 0))) using 1
    funext w; match w with
    | [] | [_] | [_,_] => simp [co3,prepend,prefixPair]
    | [i,j,k] =>
      by_cases hi : i = A.e <;> by_cases hj : j = A.e <;> by_cases hk : k = A.e <;>
        simp [co3,prepend,prefixPair,row,strip,hi,hj,hk,emptyWord,prod_apply,dualProduct]
    | i::j::k::l::w => simp [co3,prepend,prefixPair,emptyWord]

def co2 (z : Arr p I) : Co p I
  | [i,j] => z i j
  | _ => 0

def boundary (A : Tables p I) (z : Arr p I) :=
  faceL A z - faceR A z + col z (pick A.e) - row (pick A.e) z

def Normal (A : Tables p I) (z : Arr p I) :=
  ∀ i, z A.e i = 0 ∧ z i A.e = 0

lemma boundary_values (ha : Hopf A) {z : Arr p I} (hz : Normal A z) :
    boundary A z = values3 A (differential A (co2 z)) := by
  funext i j k
  have e (l : I) := hz l
  by_cases hi : i = A.e
  · subst i
    simp [boundary,values3,faceL,faceR,delta,shiftL,ha.left,col,row,pick,(e _).1]
  by_cases hj : j = A.e
  · subst j
    simp [boundary,values3,faceL,faceR,delta,shiftL,ha.left,ha.right,col,row,pick,hi,(e _).2]
  by_cases hk : k = A.e
  · subst k
    simp [boundary,values3,faceL,faceR,delta,shiftL,ha.right,col,row,pick,hi,(e _).2]
  simp [boundary,values3,faceL,faceR,delta,shiftL,col,row,pick,hi,hj,hk,differential,co2]

def pairAction (A : Tables p I) (z : Arr p I) :
    (I → ZMod p) →ₗ[ZMod p] Arr p I :=
  (crossPair A z).comp ({
    toFun := delta A
    map_add' := by intros; funext; simp [delta,shiftL,mul_add,sum_add_distrib]
    map_smul' := by intros; funext; simp [delta,shiftL,mul_sum,mul_left_comm] } : (I → ZMod p) →ₗ[ZMod p] Arr p I)

def pairCut (A : Tables p I) (z : Arr p I) (i j k : I) :=
  pairAction A z (strip A (pick k)) i j

lemma cut_sum (A : Tables p I) (z : Arr p I) (f : I → ZMod p) (i j : I) :
    ∑ a, pairCut A z i j a * f a = pairAction A z (strip A f) i j := by
  have e : strip A f = ∑ a, f a • strip A (pick a) := by
    funext k; by_cases h : k = A.e <;> simp [strip,pick,h,sum_apply]
  rw [e,map_sum]
  simp [sum_apply,pairCut,mul_comm]

lemma pairCut_e (A : Tables p I) (z : Arr p I) (i j : I) : pairCut A z i j A.e = 0 := by
  have e : strip A (pick A.e : I → ZMod p) = 0 := by
    funext k; by_cases h : k = A.e <;> simp [strip,pick,h]
  simp [pairCut,e]

lemma action_unit (ha : Hopf A) (z : Arr p I) : pairAction A z (pick A.e) = z := by
  have e (i j : I) : delta A (pick A.e) i j = if i = A.e ∧ j = A.e then 1 else 0 := by
    by_cases h : i = A.e
    · simp [h,delta,shiftL,ha.left,pick]
    simp [delta,shiftL,pick,prod_unit ha i j (.inl h),h]
  funext i j
  change crossPair A z (delta A (pick A.e)) i j = _
  simp [crossPair,e,ite_and,mul_ite,ite_mul,de ha,rc ha]

lemma cut_formula (ha : Hopf A) (z : Arr p I) (f : I → ZMod p) (i j : I) :
    ∑ a, pairCut A z i j a * f a =
      crossPair A z (delta A f) i j - f A.e * z i j := by
  have e : strip A f = f - f A.e • pick A.e := by
    funext k; by_cases h : k = A.e <;> simp [strip,h,pick]
  rw [cut_sum,e,map_sub,map_smul,action_unit ha]
  rfl

def co1 (f : I → ZMod p) : Co p I
  | [i] => f i
  | _ => 0

def raw3 (z : Triple p I) : Co p I
  | [i,j,k] => z i j k
  | _ => 0

lemma error_letter (A : Tables p I) (z : Arr p I)
    (T : I → I → I → ZMod p) (f : I → ZMod p) :
    evenError T A (co2 z) 1 (co1 f) = raw3 (fun i j k =>
      z i j * f k +
      ((∑ a, A.m i j a * ∑ b, T a k b * f b) - (∑ a, A.m j k a * ∑ b, T i a b * f b) +
      ((∑ a, T i j a * delta A f a k) - (∑ a, T j k a * delta A f i a))) -
      f i * z j k) := by
  have e : differential A (co1 f) = co2 (delta A f) := by
    funext w
    match w with
    | [] | [_] => rfl
    | i::j::w =>
      have e : (fun u => co1 f (i::u)) = fun u => f i * emptyWord u := by
        funext u; cases u <;> simp [co1,emptyWord]
      rw [differential,e,differential_scalar,
        show differential A emptyWord = 0 from empty_closed A]
      cases w <;> simp [co1,co2,delta,shiftL]
  have u : insertPair T (co1 f) = co2 (fun i j => ∑ a, T i j a * f a) := by
    have h : insertPair T (emptyWord : Co p I) = 0 := by
      funext w
      match w with
      | [] | [_] => rfl
      | i::j::w =>
        rw [insertPair,show (fun u => emptyWord (p := p) (i::u)) = 0 from rfl,
          show insertPair T 0 = 0 from map_zero (insEnd T)]
        simp [emptyWord]
    funext w
    match w with
    | [] | [_] => rfl
    | i::j::w =>
      have e : (fun u => co1 f (i::u)) = fun u => f i * emptyWord u := by
        funext u; cases u <;> simp [co1,emptyWord]
      rw [insertPair,e,insert_scalar,h]
      cases w <;> simp [co1,co2]
  funext w
  change cup 2 (co2 z) (co1 f) w + (differential A (insertPair T (co1 f)) w +
    insertPair T (differential A (co1 f)) w) - cup 1 (co1 f) (co2 z) w = _
  rw [e,u]
  match w with
  | [] | [_] | [_,_] | [_,_,_] => simp [raw3,co1,co2,cup,differential,insertPair]
  | i::j::k::l::w =>
    have hd (y : Arr p I) : differential A (co2 y) (i::j::k::l::w) = 0 := by
      rw [differential,differential,differential,
        show (fun u => co2 y (i::j::k::u)) = 0 from rfl,
        show differential A 0 = 0 from (diffEnd A).map_zero]
      simp [co2]
    have ht (y : Arr p I) : insertPair T (co2 y) (i::j::k::l::w) = 0 := by
      rw [insertPair,insertPair,insertPair,
        show (fun u => co2 y (i::j::k::u)) = 0 from rfl,
        show insertPair T 0 = 0 from (insEnd T).map_zero]
      simp [co2]
    rw [hd,ht]; simp [co1,co2,raw3,cup]

lemma error_action (ha : Hopf A) {z : Arr p I} (ht : ∀ n, twPair A n z = z)
    {f : I → ZMod p} (hf : f A.e = 0) :
    evenError (pairCut A z) A (co2 z) 1 (co1 f) =
      raw3 (tripleMul A (boundary A z) (faceR A (delta A f))) := by
  rw [error_letter]
  congr 1
  funext i j k
  have e : (fun a b => delta A (fun c => delta A f c k) a b) =
      (fun a b => faceR A (delta A f) a b k) := by
    rw [← face_eq ha]; rfl
  have h₁ : delta A f A.e k = f k := by simp [delta,shiftL,ha.left]
  have h₂ : delta A f i A.e = f i := by simp [delta,shiftL,ha.right]
  simp only [cut_formula ha z f,hf,zero_mul,sub_zero]
  rw [cut_formula ha z (fun a => delta A f a k),cut_formula ha z (delta A f i),h₁,h₂]
  unfold boundary
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply]
  rw [unit_col ha,unit_row ha,ht,← faceR_mul ha]
  rw [← face_eq ha,← faceL_mul ha,face_eq ha]
  rw [← e]
  change _ = (∑ a, A.m i j a * crossPair A z (delta A f) a k) -
    (∑ a, A.m j k a * crossPair A z (delta A f) i a) +
      crossPair A z (delta A (fun c => delta A f c k)) i j -
      crossPair A z (delta A (delta A f i)) j k
  ring

lemma raw3_mem {r : ℕ} {z : Triple p I} (hz : z ∈ triples G r) (hr : r < G.h) :
    raw3 z ∈ E G r 3 := by
  apply of_agree (inv_le _ _ _) (co3_mem hz hr)
  intro w hw
  match w with
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl
  | [i,j,k] =>
    have hn : ¬(i = A.e ∨ j = A.e ∨ k = A.e) := by simpa [eq_comm] using hw
    simp [raw3,co3,hn]

theorem of_corrected_pair (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    (h : G.h ≠ 2) {z : Arr p I} (hz : Normal A z) (ht : ∀ n, twPair A n z = z)
    (hz' : co2 z - Seed G ∈ E G (p-1) 2) (hd : differential A (co2 z) ∈ Forms A U 3) :
    Result G := by
  let : Fact p.Prime := ⟨hp⟩
  apply length_two_reduction (pairCut A z) ha hp ex h (pairCut_e _ _) _ hz' hd
  · intro j hj b hb
    have e : letter A (prod A b (power A G.a j)) =
        co1 (strip A (prod A b (power A G.a j))) := by
      funext w; match w with
      | [] | [_] | _::_::_ => simp [letter,prepend,co1,emptyWord]
    rw [e,error_action ha ht (by simp [strip])]
    apply raw3_mem _ hj
    apply triple_zero ha ex.small
    · rw [boundary_values ha hz]
      apply values3_base ha ex.small
      rw [E_base ha G ex]
      exact hd
    obtain ⟨c,hc',ec⟩ := stripped_mono (G := G) (j := j) ha ex.small hb
    rw [ec]
    exact faceR_mem ha ex.small (delta_monomial ha ex.small G hc' j)
  · intro w hw
    match w with
    | [] | [_] | _::_::_::_ => simp [co2] at hw
    | [_,_] => rfl
end Triple

section Witt
variable {R S : Type} [Ring R] [Ring S]

/-- Positive divided binomial, the negative of the carry in Witt addition. -/
def carry (p : ℕ) (x y : R) : R :=
  ∑ i ∈ range p, if i = 0 then 0 else (p.choose i / p) • (x^i * y^(p-i))

lemma carry_map (p : ℕ) (f : R →+* S) (x y : R) :
    f (carry p x y) = carry p (f x) (f y) := by
  unfold carry
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

lemma carry_mul {B : Type} [CommRing B] (hp : p.Prime) (x y : B) :
    (p : B) * carry p x y = (x+y)^p - x^p - y^p := by
  rw [carry,mul_sum,add_pow,sum_range_succ]
  have h : ∑ i ∈ range p, x^i * y^(p-i) * (p.choose i : B) =
      (∑ i ∈ range p, (p : B) * (if i = 0 then 0 else
        (p.choose i / p) • (x^i * y^(p-i)))) + y^p := by
    conv_rhs => rhs; rw [← show ∑ i ∈ range p, (if i = 0 then y^p else 0) = y^p by simp [hp.pos]]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases e : i = 0
    · simp [e]
    simp only [ite_eq_right e,add_zero,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,
      Nat.mul_div_cancel' (hp.dvd_choose_self e (mem_range.mp hi))]
    ring
  rw [h]
  simp

open MvPolynomial in
lemma carry_law {B : Type} [CommRing B] (hp : p.Prime) (x y z : B) :
    carry p x y + carry p (x+y) z = carry p y z + carry p x (y+z) ∧
    carry p x y = carry p y x := by
  let a : MvPolynomial (Fin 3) ℤ := X 0
  let b : MvPolynomial (Fin 3) ℤ := X 1
  let c : MvPolynomial (Fin 3) ℤ := X 2
  have hn : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := by
    intro he
    have e := congrArg (MvPolynomial.constantCoeff (σ := Fin 3) (R := ℤ)) he
    simpa [hp.ne_zero] using e
  have h : carry p a b + carry p (a+b) c = carry p b c + carry p a (b+c) := by
    apply mul_left_cancel₀ hn
    simp only [mul_add,carry_mul hp,add_assoc]
    ring
  have e : carry p a b = carry p b a := by
    apply mul_left_cancel₀ hn
    rw [carry_mul hp,carry_mul hp,add_comm a]
    ring
  let f := eval₂Hom (Int.castRingHom B) (fun i : Fin 3 => if i = 0 then x else if i = 1 then y else z)
  have fa : f a = x := by simp [f,a]
  have fb : f b = y := by simp [f,b]
  have fc : f c = z := by simp [f,c]
  simpa only [map_add,carry_map,fa,fb,fc] using And.intro (congrArg f h) (congrArg f e)

def doubleCenter (s : Set R) : Subring R :=
  Subring.centralizer s ⊓ Subring.centralizer (Subring.centralizer s : Set R)

abbrev centerComm (s : Set R) : CommRing (doubleCenter s) :=
  { (inferInstance : Ring (doubleCenter s)) with
    mul_comm := fun x y => Subtype.ext ((Subring.mem_centralizer_iff.mp y.property.2) _ x.property.1) }

end Witt

section Central
def box (a b c : I → ZMod p) := row a (outer b c)
def chi (b c x y : ℕ) := b*x + c*x + c*y
lemma twist_hom {a : I → ZMod p} {m : ℕ} (ha : Homogeneous A m a) (n : ℕ) :
    twist A n a = ((-1 : ZMod p)^(m*n)) • a := by
  funext i; by_cases h : a i = 0
  · simp [twist,h]
  simp [twist,ha i h]

lemma box_mul {a b c x y z : I → ZMod p} {B C X Y : ℕ}
    (hb : Homogeneous A B b) (hc' : Homogeneous A C c)
    (hx : Homogeneous A X x) (hy : Homogeneous A Y y) :
    tripleMul A (box a b c) (box x y z) = ((-1 : ZMod p)^chi B C X Y) •
      box (prod A a x) (prod A b y) (prod A c z) := by
  have e : twPair A X (outer b c) = ((-1 : ZMod p)^((B+C)*X)) • outer b c := by
    funext i j
    by_cases h : b i = 0
    · simp [twPair,outer,h]
    by_cases g : c j = 0
    · simp [twPair,outer,g]
    simp [twPair,outer,hb i h,hc' j g]
  unfold box
  rw [triple_row hx,e,map_smul,LinearMap.smul_apply,cross_outer hy,twist_hom hc',
    map_smul,LinearMap.smul_apply]
  funext i j k
  simp only [row,outer,Pi.smul_apply,smul_eq_mul,chi,Nat.add_mul,pow_add]
  ring

lemma swap_hom (ha : Hopf A) {a b : I → ZMod p} {m n : ℕ}
    (ha' : Homogeneous A m a) (hb : Homogeneous A n b) :
    prod A a b = ((-1 : ZMod p)^(n*m)) • prod A b a := by
  rw [swap ha ha',twist_hom hb,map_smul,LinearMap.smul_apply]

lemma box_comm (ha : Hopf A) {a b c x y z u v w : I → ZMod p}
    {B C D X Y Z M N : ℕ}
    (ha' : Homogeneous A D a) (hb : Homogeneous A B b) (hc' : Homogeneous A C c)
    (hx : Homogeneous A X x) (hy : Homogeneous A Y y) (hz : Homogeneous A Z z)
    (hu : Homogeneous A M u) (hv : Homogeneous A N v)
    (he : central p (D+B+C)) :
    tripleMul A (box a b c) (tripleMul A (box x y z) (box u v w)) =
    tripleMul A (box x y z) (tripleMul A (box a b c) (box u v w)) := by
  rw [box_mul hy hz hu hv,box_mul hb hc' hu hv,map_smul,map_smul,
    box_mul hb hc' (hm ha hx hu) (hm ha hy hv),
    box_mul hy hz (hm ha ha' hu) (hm ha hb hv)]
  rw [← pa ha a,← pa ha b,← pa ha c,swap_hom ha ha' hx,swap_hom ha hb hy,swap_hom ha hc' hz]
  simp only [map_smul,LinearMap.smul_apply,pa ha]
  have ep : (-1 : ZMod p)^(chi Y Z M N + chi B C (X+M) (Y+N) + X*D + Y*B + Z*C) =
      (-1 : ZMod p)^(chi B C M N + chi Y Z (D+M) (B+N)) := by
    have eq : chi Y Z M N + chi B C (X+M) (Y+N) + X*D + Y*B + Z*C +
          2*(D*Y+D*Z+B*Z) =
        chi B C M N + chi Y Z (D+M) (B+N) + (D+B+C)*(X+Y+Z) := by unfold chi; ring
    have h := congrArg (fun n => (-1 : ZMod p)^n) eq
    rw [pow_add _ _ (2*_),pow_mul,neg_one_sq,one_pow,mul_one,pow_add _ _ ((D+B+C)*_),sign he,mul_one] at h
    exact h
  funext i j k
  simp only [box,row,outer,Pi.smul_apply,smul_eq_mul]
  rw [pow_add,pow_add _ _ (Y*B),pow_add _ _ (X*D),pow_add,pow_add _ _ (chi Y Z (D+M) (B+N))] at ep
  rw [show ∀ r s t u v l m n : ZMod p, r * (s * (t * l * (u * m * (v * n)))) =
      r*s*t*u*v*(l*(m*n)) by intros; ring,ep]
  ring

def Balanced (A : Tables p I) (t : Triple p I) :=
  ∀ i j k, t i j k ≠ 0 → central p (A.deg i + A.deg j + A.deg k)

lemma pick_hom (A : Tables p I) (i : I) : Homogeneous A (A.deg i) (pick i) := by
  intro a h
  by_cases e : a = i
  · rw [e]
  simp [pick,e] at h

lemma expand_box (t : Triple p I) :
    t = ∑ a, ∑ b, ∑ c, t a b c • box (pick a) (pick b) (pick c) := by
  funext i j k
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,box,row,outer]
  simp [pick,ite_mul,mul_ite]

abbrev End3 (p : ℕ) (I : Type) := Module.End (ZMod p) (Triple p I)
abbrev Z3 (A : Tables p I) := doubleCenter (Set.range (tripleMul A))
lemma triple_center (ha : Hopf A) {t : Triple p I} (ht : Balanced A t) :
    tripleMul A t ∈ Z3 A := by
  constructor
  · apply Subring.mem_centralizer_iff.mpr
    rintro _ ⟨y,rfl⟩
    apply LinearMap.ext
    intro z
    symm
    simp only [Module.End.mul_apply]
    rw [expand_box t]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    by_cases e : t i j k = 0
    · simp [e]
    congr 1
    rw [expand_box y]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    congr 1
    rw [expand_box z]
    simp only [map_sum,map_smul]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    exact congrArg (fun l => z u v w • l) (box_comm ha (pick_hom _ _) (pick_hom _ _)
      (pick_hom _ _) (pick_hom _ _) (pick_hom _ _) (pick_hom _ _) (pick_hom _ _)
      (pick_hom _ _) (ht i j k e))
  · exact Subring.mem_centralizer_iff.mpr fun g hg =>
      (Subring.mem_centralizer_iff.mp hg _ ⟨t,rfl⟩).symm

section Law
variable {R : Type} [Ring R]
def carry3 (p : ℕ) (x y r : R) := carry p x y + carry p (x+y) r

lemma collect_carry {B : Type} [CommRing B] (hp : p.Prime) (x y z r s : B) :
    carry3 p x y r + carry3 p (x+y+r) z s =
    carry3 p x y z + (carry p r s + carry p (x+y+z) (r+s)) := by
  have e := (carry_law hp (x+y) r z).1
  rw [(carry_law hp r z 0).2,add_comm r z,← (carry_law hp (x+y) z r).1] at e
  unfold carry3
  rw [show x+y+r+z = x+y+z+r by abel]
  have f := (carry_law hp (x+y+z) r s).1
  rw [← f,← add_assoc,add_assoc (carry p x y),e]
  abel

lemma carry_boundary {B : Type} [CommRing B] (hp : p.Prime) (x y z r s u v : B)
    (h : r+s = u+v) :
    carry3 p (x+y+r) z s - carry3 p x (y+z+u) v +
      carry3 p x y r - carry3 p y z u = carry p r s - carry p u v := by
  have e : carry3 p x (y+z+u) v = carry3 p (y+z+u) x v := by
    unfold carry3
    rw [(carry_law hp x (y+z+u) 0).2,add_comm x]
  have f : carry3 p x y z = carry3 p y z x := by
    unfold carry3
    rw [(carry_law hp x y z).1,(carry_law hp x (y+z) 0).2]
  rw [e,show ∀ a b c d : B, a-b+c-d = (c+a)-(d+b) by intros; abel,
    collect_carry hp,collect_carry hp,f,h,show x+y+z = y+z+x by abel]
  abel

lemma carry3_map {S : Type} [Ring S] (f : R →+* S) (x y z : R) :
    f (carry3 p x y z) = carry3 p (f x) (f y) (f z) := by simp [carry3,carry_map]

lemma carry_end (hp : p.Prime) (x y z r s u v : R) (h : r+s = u+v)
    (D : Set R) (hx : x ∈ doubleCenter D) (hy : y ∈ doubleCenter D) (hz : z ∈ doubleCenter D)
    (hr : r ∈ doubleCenter D) (hs : s ∈ doubleCenter D) (hu : u ∈ doubleCenter D)
    (hv : v ∈ doubleCenter D) :
    carry3 p (x+y+r) z s - carry3 p x (y+z+u) v +
      carry3 p x y r - carry3 p y z u = carry p r s - carry p u v := by
  letI : CommRing (doubleCenter D) := centerComm D
  have e := carry_boundary hp (⟨x,hx⟩ : doubleCenter D) ⟨y,hy⟩ ⟨z,hz⟩ ⟨r,hr⟩ ⟨s,hs⟩
    ⟨u,hu⟩ ⟨v,hv⟩ (Subtype.ext h)
  have t := congrArg (doubleCenter D).subtype e
  simp only [map_add,map_sub,carry3_map,carry_map] at t
  exact t
end Law

section Transport
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module (ZMod p) X] [Module (ZMod p) Y]
variable (f : X →ₗ[ZMod p] Y)

lemma transport_power (x : Module.End (ZMod p) X) (y : Module.End (ZMod p) Y)
    (h : ∀ u, f (x u) = y (f u)) (n : ℕ) (u : X) :
    f ((x^n) u) = (y^n) (f u) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

lemma transport_carry (x y : Module.End (ZMod p) X) (a b : Module.End (ZMod p) Y)
    (hx : ∀ u, f (x u) = a (f u)) (hy : ∀ u, f (y u) = b (f u)) (u : X) :
    f (carry p x y u) = carry p a b (f u) := by
  simp only [carry,LinearMap.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp
  rw [LinearMap.smul_apply,map_nsmul,LinearMap.smul_apply,Module.End.mul_apply,
    Module.End.mul_apply,transport_power f x a hx,transport_power f y b hy]

lemma transport_three (x y z : Module.End (ZMod p) X) (a b c : Module.End (ZMod p) Y)
    (hx : ∀ u, f (x u) = a (f u)) (hy : ∀ u, f (y u) = b (f u))
    (hz : ∀ u, f (z u) = c (f u)) (u : X) :
    f (carry3 p x y z u) = carry3 p a b c (f u) := by
  simp only [carry3,LinearMap.add_apply,map_add]
  rw [transport_carry f x y a b hx hy,
    transport_carry f (x+y) z (a+b) c (by intro v; simp [hx,hy]) hz]
end Transport

abbrev End2 (p : ℕ) (I : Type) := Module.End (ZMod p) (Arr p I)

def XY (A : Tables p I) (f : I → ZMod p) := outer f (pick A.e)
def YZ (A : Tables p I) (f : I → ZMod p) := outer (pick A.e) f
def one2 (A : Tables p I) : Arr p I := XY A (pick A.e)
def one3 (A : Tables p I) : Triple p I := col (one2 A) (pick A.e)
def corrected (G : Generator A U V) : Arr p I :=
  carry3 p (crossPair A (XY A G.a)) (crossPair A (YZ A G.a)) (crossPair A (reduced G)) (one2 A)

def fl (A : Tables p I) : Arr p I →ₗ[ZMod p] Triple p I where
  toFun := faceL A
  map_add' := by intros; funext; simp [faceL,delta,shiftL,mul_add,sum_add_distrib]
  map_smul' := by intros; funext; simp [faceL,delta,shiftL,mul_sum,mul_left_comm]

def fr (A : Tables p I) : Arr p I →ₗ[ZMod p] Triple p I where
  toFun := faceR A
  map_add' := by intros; funext; simp [faceR,delta,shiftL,mul_add,sum_add_distrib]
  map_smul' := by intros; funext; simp [faceR,delta,shiftL,mul_sum,mul_left_comm]

def fc (A : Tables p I) : Arr p I →ₗ[ZMod p] Triple p I where
  toFun z := col z (pick A.e)
  map_add' := by intros; funext; simp [col,add_mul]
  map_smul' := by intros; funext; simp [col,mul_assoc]

def fu (A : Tables p I) : Arr p I →ₗ[ZMod p] Triple p I where
  toFun := row (pick A.e)
  map_add' := by intros; funext; simp [row,mul_add]
  map_smul' := by intros; funext; simp [row,mul_left_comm]

lemma fc_mul (ha : Hopf A) (z q : Arr p I) :
    fc A (crossPair A z q) = tripleMul A (fc A z) (fc A q) := by
  funext i j k
  change col _ _ _ _ _ = tripleMul A (col z (pick A.e)) (col q (pick A.e)) i j k
  rw [unit_col ha]
  have e : (fun a b => col q (pick A.e) a b k) = (pick A.e k : ZMod p) • q := by
    funext a b; simp [col,mul_comm]
  rw [e,map_smul]; simp [col,mul_comm]

lemma fu_mul (ha : Hopf A) (z q : Arr p I) :
    fu A (crossPair A z q) = tripleMul A (fu A z) (fu A q) := by
  funext i j k
  change row _ _ _ _ _ = tripleMul A (row (pick A.e) z) (row (pick A.e) q) i j k
  rw [unit_row ha]
  by_cases h : i = A.e
  · rw [h,de ha,show twPair A 0 z = z by funext i j; simp [twPair]]
    simp [row,pick]
  simp [row,pick,h]

lemma delta_one (ha : Hopf A) : delta A (pick A.e) = one2 A := by
  funext i j
  by_cases hi : i = A.e
  · simp [hi,delta,shiftL,ha.left,one2,XY,outer,pick]
  simp [delta,shiftL,one2,XY,outer,pick,hi,prod_unit ha i j (.inl hi)]

lemma fl_x (A : Tables p I) (f : I → ZMod p) :
    fl A (XY A f) = fc A (delta A f) := by
  funext i j k
  simp [fl,fc,faceL,col,XY,outer,delta,shiftL,sum_mul,mul_assoc]

lemma fr_y (A : Tables p I) (f : I → ZMod p) :
    fr A (YZ A f) = fu A (delta A f) := by
  funext i j k
  simp [fr,fu,faceR,row,YZ,outer,delta,shiftL,mul_sum,mul_left_comm]

lemma fl_y (ha : Hopf A) (f : I → ZMod p) :
    fl A (YZ A f) = fu A (YZ A f) := by
  funext i j k
  have e := congrFun (congrFun (delta_one ha) i) j
  change delta A (fun a => pick A.e a * f k) i j = pick A.e i * (pick A.e j * f k)
  simp only [delta,shiftL,one2,XY,outer] at e ⊢
  rw [← mul_assoc,← e,sum_mul]; simp [mul_assoc]

lemma fr_x (ha : Hopf A) (f : I → ZMod p) :
    fr A (XY A f) = fc A (XY A f) := by
  funext i j k
  have e := congrFun (congrFun (delta_one ha) j) k
  change delta A (fun a => f i * pick A.e a) j k = f i * pick A.e j * pick A.e k
  simp only [delta,shiftL,one2,XY,outer] at e ⊢
  rw [mul_assoc,← e,mul_sum]; simp [mul_left_comm]

lemma mid_eq (A : Tables p I) (f : I → ZMod p) :
    fc A (YZ A f) = fu A (XY A f) := by
  funext i j k; simp [fc,fu,YZ,XY,row,col,outer,mul_assoc]

lemma carry_face (G : Generator A U V) (f : Arr p I →ₗ[ZMod p] Triple p I)
    (hf : ∀ z q, f (crossPair A z q) = tripleMul A (f z) (f q)) (he : f (one2 A) = one3 A) :
    f (corrected G) =
      carry3 p (tripleMul A (f (XY A G.a))) (tripleMul A (f (YZ A G.a)))
        (tripleMul A (f (reduced G))) (one3 A) := by
  rw [corrected,transport_three f _ _ _ _ _ _ (hf _) (hf _) (hf _),he]

lemma delta_split (G : Generator A U V) :
    delta A G.a = XY A G.a + YZ A G.a + reduced G := by
  unfold reduced XY YZ
  abel

lemma relation3 (ha : Hopf A) (G : Generator A U V) :
    fc A (reduced G) + fl A (reduced G) = fu A (reduced G) + fr A (reduced G) := by
  have he : fl A (delta A G.a) = fr A (delta A G.a) := face_eq ha _
  rw [delta_split G,map_add,map_add,map_add,map_add,fl_x,fl_y ha,fr_x ha,fr_y,
    delta_split G,map_add,map_add,map_add,map_add,mid_eq] at he
  apply add_left_cancel (a := fc A (XY A G.a) + fu A (XY A G.a) + fu A (YZ A G.a))
  convert he using 1 <;> abel

def PairWeight (A : Tables p I) (d : ℕ) (z : Arr p I) :=
  ∀ i j, z i j ≠ 0 → A.deg i + A.deg j = d

lemma wt_X (ha : Hopf A) (G : Generator A U V) : PairWeight A G.D (XY A G.a) := by
  intro i j h
  by_cases e : j = A.e
  · rw [e,de ha,Nat.add_zero]; exact G.homogeneous _ (left_ne_zero_of_mul h)
  simp [XY,outer,pick,e] at h

lemma wt_Y (ha : Hopf A) (G : Generator A U V) : PairWeight A G.D (YZ A G.a) := by
  intro i j h
  by_cases e : i = A.e
  · rw [e,de ha,Nat.zero_add]; exact G.homogeneous _ (right_ne_zero_of_mul h)
  simp [YZ,outer,pick,e] at h

lemma wt_R (ha : Hopf A) (G : Generator A U V) : PairWeight A G.D (reduced G) := by
  intro i j h
  by_contra hn
  have e : delta A G.a i j = 0 := by
    apply sum_eq_zero
    intro k _
    by_contra e
    exact hn ((ha.mul_deg i j _ (left_ne_zero_of_mul e)).trans
      (G.homogeneous _ (right_ne_zero_of_mul e)))
  have hx : XY A G.a i j = 0 := by by_contra hw; exact hn (wt_X ha G _ _ hw)
  have hy : YZ A G.a i j = 0 := by by_contra hw; exact hn (wt_Y ha G _ _ hw)
  change delta A G.a i j - XY A G.a i j - YZ A G.a i j ≠ 0 at h
  simp [e,hx,hy] at h

lemma all_balanced (ha : Hopf A) {n : ℕ} (hc' : central p n)
    {z : Arr p I} (hw : PairWeight A n z) :
    Balanced A (fc A z) ∧ Balanced A (fu A z) ∧ Balanced A (fl A z) ∧ Balanced A (fr A z) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k h
    by_cases e : k = A.e
    · rw [e,de ha,Nat.add_zero,hw i j (left_ne_zero_of_mul h)]; exact hc'
    simp [fc,col,pick,e] at h
  · intro i j k h
    by_cases e : i = A.e
    · rw [e,de ha,Nat.zero_add,hw j k (right_ne_zero_of_mul (show pick A.e i * z j k ≠ 0 from h))]
      exact hc'
    simp [fu,row,pick,e] at h
  · intro i j k h
    change ∑ a, A.m i j a * z a k ≠ 0 at h
    obtain ⟨a,_,e⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [ha.mul_deg _ _ _ (left_ne_zero_of_mul e), hw a k (right_ne_zero_of_mul e)]
    exact hc'
  · intro i j k h
    change ∑ a, A.m j k a * z i a ≠ 0 at h
    obtain ⟨a,_,e⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [Nat.add_assoc,ha.mul_deg _ _ _ (left_ne_zero_of_mul e),hw i a (right_ne_zero_of_mul e)]
    exact hc'

lemma central_gen (h : G.h ≠ 2) : central p G.D := by
  rw [G.height] at h
  split at h
  · contradiction
  unfold central; tauto

lemma corrected_boundary (ha : Hopf A) (hp : p.Prime) (h : G.h ≠ 2) :
    boundary A (corrected G) =
      carry p (tripleMul A (fc A (reduced G))) (tripleMul A (fl A (reduced G))) (one3 A) -
      carry p (tripleMul A (fu A (reduced G))) (tripleMul A (fr A (reduced G))) (one3 A) := by
  obtain ⟨hx,hy,_,_⟩ := all_balanced ha (central_gen h) (wt_X ha G)
  obtain ⟨_,hz,_,_⟩ := all_balanced ha (central_gen h) (wt_Y ha G)
  obtain ⟨hr,hu,hs,hv⟩ := all_balanced ha (central_gen h) (wt_R ha G)
  have law := carry_end hp _ _ _ _ _ _ _
    (by rw [← map_add,← map_add,relation3 ha G]) _
    (triple_center ha hx) (triple_center ha hy) (triple_center ha hz)
    (triple_center ha hr) (triple_center ha hs) (triple_center ha hu) (triple_center ha hv)
  have c : fc A (one2 A) = one3 A := rfl
  have u : fu A (one2 A) = one3 A := by
    funext i j k; simp [fu,one2,one3,col,row,XY,outer,mul_assoc]
  have e : fl A (one2 A) = one3 A := by rw [one2,fl_x,delta_one ha,c]
  have g : fr A (one2 A) = one3 A := by rw [one2,fr_x ha]; exact c
  change fl A _ - fr A _ + fc A _ - fu A _ = _
  rw [carry_face G (fl A) (faceL_mul ha) e,carry_face G (fr A) (faceR_mul ha) g,
    carry_face G (fc A) (fc_mul ha) c,carry_face G (fu A) (fu_mul ha) u,
    fl_x,fl_y ha,fr_x ha,fr_y,delta_split G]
  simp only [map_add,mid_eq]
  exact DFunLike.congr_fun law (one3 A)

lemma col_base (ha : Hopf A) (hu : Coordinates A U) {z : Arr p I}
    (hz : z ∈ pairs G 0) {f : I → ZMod p} (hf : f ∈ U) :
    col z f ∈ triples G 0 := by
  induction hz using Submodule.span_induction with
  | zero =>
    convert (triples G 0).zero_mem using 1
    funext i j k; simp [col]
  | add a b _ _ h₁ h₂ =>
    convert Submodule.add_mem _ h₁ h₂ using 1
    funext i j k; simp [col,add_mul]
  | smul c a _ h =>
    convert Submodule.smul_mem _ c h using 1
    funext i j k; simp [col,mul_assoc]
  | mem a h =>
    obtain ⟨i,j,x,y,hij,hx,hy,rfl⟩ := h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    convert row_mem hx (pair_mem hy (mono_zero ha G hf) le_rfl) le_rfl using 1
    funext i j k; simp [col,row,outer,mul_assoc]

lemma fl_base [Fact p.Prime] (ha : Hopf A) (hu : Coordinates A U) {z : Arr p I}
    (hz : z ∈ pairs G 0) : fl A z ∈ triples G 0 := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c a _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem a h =>
    obtain ⟨i,j,x,y,hij,⟨b,hb,rfl⟩,⟨c,hc',rfl⟩,rfl⟩ := h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [power,rp ha,rp ha]
    convert col_base ha hu (delta_base ha hu G hb) hc' using 1
    funext i j k; simp [fl,faceL,col,outer,delta,shiftL,sum_mul,mul_assoc]

lemma carry_stable {M : Type} [AddCommGroup M] [Module (ZMod p) M] (W : Submodule (ZMod p) M)
    {a b : Module.End (ZMod p) M}
    (ha : ∀ x ∈ W, a x ∈ W) (hb : ∀ x ∈ W, b x ∈ W)
    {e : M} (he : e ∈ W) : carry p a b e ∈ W := by
  have h (L : Module.End (ZMod p) M) (hl : ∀ x ∈ W, L x ∈ W) (x : M) (hx : x ∈ W)
      (n : ℕ) : (L^n) x ∈ W := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',Module.End.mul_apply]; exact hl _ ih
  rw [carry,LinearMap.sum_apply]
  apply W.sum_mem
  intro i _
  split
  · simp
  rw [LinearMap.smul_apply,Module.End.mul_apply]
  exact W.toAddSubmonoid.nsmul_mem (h a ha _ (h b hb _ he _) _) _

lemma boundary_base [Fact p.Prime] (ha : Hopf A) (ex : Extension A U V) (h : G.h ≠ 2) :
    boundary A (corrected G) ∈ triples G 0 := by
  rw [corrected_boundary ha (Fact.out : p.Prime) h]
  have hu := ex.small
  have hr := reduced_base G ha ex
  have he : one3 A ∈ triples G 0 :=
    col_base ha hu (pair_mem (mono_zero ha G hu.unit) (mono_zero ha G hu.unit) le_rfl) hu.unit
  have H {a b : Triple p I} (ha' : a ∈ triples G 0) (hb : b ∈ triples G 0) :
      carry p (tripleMul A a) (tripleMul A b) (one3 A) ∈ triples G 0 :=
    carry_stable _ (fun _ => triple_zero ha hu ha') (fun _ => triple_zero ha hu hb) he
  exact Submodule.sub_mem _ (H (col_base ha hu hr hu.unit) (fl_base ha hu hr))
    (H (row_mem (mono_zero ha G hu.unit) hr le_rfl) (faceR_mem ha hu hr))

lemma base_diff [Fact p.Prime] (ha : Hopf A) (ex : Extension A U V) (h : G.h ≠ 2)
    (hn : Normal A (corrected G)) :
    differential A (co2 (corrected G)) ∈ Forms A U 3 := by
  rw [← E_base ha G ex]
  have he := boundary_base ha ex h
  rw [boundary_values ha hn] at he
  apply of_agree (inv_le _ _ _) (co3_mem he (by rw [G.height]; split <;>
    have := (Fact.out : p.Prime).pos <;> omega))
  intro w hw
  match w with
  | [] | [_] | [_,_] => simp [differential,co2,co3]
  | [i,j,k] =>
    have e : ¬ (i = A.e ∨ j = A.e ∨ k = A.e) := by simpa [eq_comm] using hw
    simp [co3,values3,e]
  | i::j::k::l::w =>
    rw [differential,differential,differential,
      show (fun u => co2 (corrected G) (i::j::k::u)) = 0 from rfl,
      show differential A 0 = 0 from (diffEnd A).map_zero]
    simp [co2,co3]

lemma tw_pair_mul (ha : Hopf A) (n : ℕ) (z y : Arr p I) :
    twPair A n (crossPair A z y) = crossPair A (twPair A n z) (twPair A n y) := by
  funext i j
  simp only [twPair,crossPair,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  by_cases e : A.d i a b = 0
  · simp [e]
  by_cases f : A.d j c d = 0
  · simp [f]
  rw [← ha.cop_deg _ _ _ e,← ha.cop_deg _ _ _ f,
    show A.deg a+A.deg b+(A.deg c+A.deg d) = A.deg a+A.deg c+(A.deg b+A.deg d) by omega,
    Nat.add_mul,pow_add]
  ring

lemma corrected_tw (ha : Hopf A) (h : G.h ≠ 2) (n : ℕ) :
    twPair A n (corrected G) = corrected G := by
  let L : Module.End (ZMod p) (Arr p I) := {
    toFun := twPair A n
    map_add' := by intros; funext; simp [twPair,mul_add]
    map_smul' := by intros; funext; simp [twPair,mul_left_comm] }
  have e {z : Arr p I} (hz : PairWeight A G.D z) :
      ∀ y, L (crossPair A z y) = crossPair A z (L y) := by
    intro y
    have ht : twPair A n z = z := by
      funext i j
      by_cases he : z i j = 0
      · simp [twPair,he]
      simp [twPair,hz i j he,sign (central_gen h)]
    exact (tw_pair_mul ha n z y).trans (by rw [ht]; rfl)
  have hu : L (one2 A) = one2 A := by
    funext i j
    change twPair A n (one2 A) i j = _
    by_cases hi : i = A.e <;> by_cases hj : j = A.e <;>
      simp [one2,XY,twPair,outer,pick,hi,hj,de ha]
  change L (corrected G) = _
  rw [corrected,transport_three L _ _ _ _ _ _ (e (wt_X ha G)) (e (wt_Y ha G)) (e (wt_R ha G)),hu]

lemma de_cop (ha : Hopf A) (i j : I) :
    A.d A.e i j = if i = A.e then (if j = A.e then 1 else 0) else 0 := by
  by_cases e : i = A.e
  · simp [e,ha.counit,eq_comm]
  rw [ite_eq_right e]
  by_contra hn
  have h := ha.cop_deg _ _ _ hn
  rw [de ha] at h
  exact e ((ha.connected _).mp (by omega))

def slice (A : Tables p I) (s : Bool) : Arr p I →ₗ[ZMod p] (I → ZMod p) where
  toFun z := if s then z A.e else fun i => z i A.e
  map_add' := by intros; cases s <;> rfl
  map_smul' := by intros; cases s <;> rfl

lemma slice_mul (ha : Hopf A) (s : Bool) (z y : Arr p I) :
    slice A s (crossPair A z y) = prod A (slice A s z) (slice A s y) := by
  funext i
  cases s <;> simp [slice,crossPair,de_cop ha,de ha,ite_mul,mul_ite,prod_apply,mul_sum,
    mul_left_comm,mul_comm,mul_assoc]

lemma carry_zero_right {R : Type} [Ring R] (p : ℕ) (x : R) : carry p x 0 = 0 := by
  apply sum_eq_zero
  intro i hi
  have he : p-i ≠ 0 := (Nat.sub_pos_of_lt (mem_range.mp hi)).ne'
  simp [zero_pow he]

lemma carry_zero_left {R : Type} [Ring R] (p : ℕ) (x : R) : carry p 0 x = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases e : i = 0 <;> simp [e]

lemma corrected_normal (ha : Hopf A) (G : Generator A U V) : Normal A (corrected G) := by
  have hr (s : Bool) : slice A s (reduced G) = 0 := by
    funext i
    cases s <;> simp [slice,reduced,outer,delta,shiftL,ha.left,ha.right,pick,generator_zero G ha]
  have ht (s : Bool) : slice A s (corrected G) = 0 := by
    rw [corrected,transport_three _ _ _ _ _ _ _ (slice_mul ha s _) (slice_mul ha s _)
      (slice_mul ha s _),hr,map_zero,carry3,carry_zero_right,add_zero]
    cases s with
    | false =>
      have h : slice A false (YZ A G.a) = 0 := by
        funext i; simp [slice,YZ,outer,generator_zero G ha]
      rw [h,map_zero,carry_zero_right]; rfl
    | true =>
      have h : slice A true (XY A G.a) = 0 := by
        funext i; simp [slice,XY,outer,generator_zero G ha]
      rw [h,map_zero,carry_zero_left]; rfl
  intro i
  exact ⟨congrFun (ht true) i,congrFun (ht false) i⟩

lemma x_outer (ha : Hopf A) (h : G.h ≠ 2) (f g : I → ZMod p) :
    crossPair A (XY A G.a) (outer f g) = outer (prod A f G.a) g := by
  funext i j
  rw [XY,cross_left G ha,← comm ha G.homogeneous (central_gen h)]
  have e : (fun k => outer f g k j) = g j • f := by funext k; simp [outer,mul_comm]
  rw [e,map_smul]; simp [outer,mul_comm]

lemma y_outer (ha : Hopf A) (h : G.h ≠ 2) (f g : I → ZMod p) :
    crossPair A (YZ A G.a) (outer f g) = outer f (prod A g G.a) := by
  funext i j
  rw [YZ,cross_right G ha,← comm ha G.homogeneous (central_gen h)]
  have e : outer f g i = f i • g := rfl
  rw [e,map_smul]
  simp [outer,parityLetter,Nat.mul_comm _ G.D,sign (central_gen h)]

lemma xy_step (ha : Hopf A) (h : G.h ≠ 2) {r : ℕ} {z : Arr p I} (hz : z ∈ pairs G r) :
    (crossPair A (XY A G.a) + crossPair A (YZ A G.a)) z ∈ pairs G (r+1) := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx
  | mem z hz =>
    obtain ⟨i,j,f,g,hij,hf,hg,rfl⟩ := hz
    rw [LinearMap.add_apply,x_outer ha h,y_outer ha h]
    exact Submodule.add_mem _ (pair_mem (mono_next ha hf) hg (by omega))
      (pair_mem hf (mono_next ha hg) (by omega))

lemma correction_mem [Fact p.Prime] (ha : Hopf A) (ex : Extension A U V) (h : G.h ≠ 2) :
    carry p (crossPair A (XY A G.a) + crossPair A (YZ A G.a))
      (crossPair A (reduced G)) (one2 A) ∈ pairs G (p-1) := by
  have hr (n : ℕ) : (crossPair A (reduced G) ^ n) (one2 A) ∈ pairs G 0 := by
    induction n with
    | zero =>
      rw [pow_zero,Module.End.one_apply]
      exact pair_mem (mono_zero ha G ex.small.unit) (mono_zero ha G ex.small.unit) le_rfl
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact cross_zero ha ex.small (reduced_base G ha ex) ih
  have ht (z : Arr p I) (hz : z ∈ pairs G 0) (n : ℕ) :
      ((crossPair A (XY A G.a) + crossPair A (YZ A G.a)) ^ n) z ∈ pairs G n := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',Module.End.mul_apply]; exact xy_step ha h ih
  rw [carry,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  split
  · simp
  rw [LinearMap.smul_apply,Module.End.mul_apply]
  have le : pairs G i ≤ pairs G (p-1) := by
    apply Submodule.span_mono
    rintro z ⟨k,l,f,g,hkl,hf,hg,rfl⟩
    exact ⟨k,l,f,g,hkl.trans (Nat.le_sub_one_of_lt (mem_range.mp hi)),hf,hg,rfl⟩
  exact (pairs G (p-1)).toAddSubmonoid.nsmul_mem (le (ht _ (hr _) i)) _

lemma xy_power (ha : Hopf A) (h : G.h ≠ 2) (i j : ℕ) :
    (crossPair A (XY A G.a)^i * crossPair A (YZ A G.a)^j) (one2 A) =
      outer (power A G.a i) (power A G.a j) := by
  have e (n : ℕ) : (crossPair A (YZ A G.a)^n) (one2 A) =
      outer (pick A.e) (power A G.a n) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,y_outer ha h]; rfl
  rw [Module.End.mul_apply,e]
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,x_outer ha h]; rfl

lemma carry_seed (ha : Hopf A) (h : G.h ≠ 2) (w : List I) (hw : A.e ∉ w) :
    co2 (carry p (crossPair A (XY A G.a)) (crossPair A (YZ A G.a)) (one2 A)) w =
      Seed G w := by
  rw [Seed,ite_eq_right h,carry,LinearMap.sum_apply,sum_apply]
  have e (f : ℕ → Arr p I) : co2 (∑ i ∈ range p, f i) w =
      ∑ i ∈ range p, co2 (f i) w := by
    match w with
    | [] | [_] | [_,_] | _::_::_::_ => simp [co2,sum_apply]
  rw [e]
  apply sum_congr rfl
  intro i _
  split
  · match w with
    | [] | [_] | [_,_] | _::_::_::_ => simp [co2]
  rw [LinearMap.smul_apply,xy_power ha h]
  match w with
  | [] | [_] | _::_::_::_ => simp [co2,prepend,emptyWord]
  | [i,j] =>
    simp only [List.mem_cons,not_or] at hw
    simp [co2,prepend,emptyWord,strip,Ne.symm hw.1,Ne.symm hw.2.1,outer,nsmul_eq_mul]

lemma corrected_leading [hp : Fact p.Prime] (ha : Hopf A) (ex : Extension A U V)
    (h : G.h ≠ 2) : co2 (corrected G) - Seed G ∈ E G (p-1) 2 := by
  have e : G.h = p := by rw [G.height] at h ⊢; split at h <;> simp_all
  have hr : p-1 < G.h := by rw [e]; exact Nat.sub_lt hp.out.pos Nat.one_pos
  apply of_agree (inv_le _ _ _) (pair_prepend (correction_mem ha ex h) hr le_rfl
    (pure_mem (.nil 0)))
  intro w hw
  rw [Pi.sub_apply,← carry_seed ha h w hw,corrected,carry3,LinearMap.add_apply]
  match w with
  | [] | [_] | _::_::_::_ => simp [co2,prefixPair,emptyWord]
  | [i,j] =>
    simp only [List.mem_cons,not_or] at hw
    simp [co2,prefixPair,emptyWord,Ne.symm hw.1,Ne.symm hw.2.1]

theorem height_ne_two (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    (h : G.h ≠ 2) : Result G := by
  let : Fact p.Prime := ⟨hp⟩
  exact of_corrected_pair ha hp ex h (corrected_normal ha G) (corrected_tw ha h)
    (corrected_leading ha ex h) (base_diff ha ex h (corrected_normal ha G))
end Central
end IndexGeometry.TOP05.HopfSeries.Transgression

namespace IndexGeometry.TOP05.HopfSeries
open HopfRestrictionSpec

theorem coverTransgression :
    ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
      (A : Tables p I), Hopf A → ∀ U V, Extension A U V → ∀ G : Generator A U V,
        (∃ z, Principal G z (l G) ∧ differential A z ∈ Forms A U (l G + 1)) ∧
        ∀ b : ℕ, ∃ k ≥ b, 0 < k ∧ l G ∣ k ∧
          ∃ z, Principal G z k ∧ differential A z ∈ Forms A U (k + 1) := by
  intro p hp I _ _ A ha U V ex G
  by_cases h : G.h = 2
  · exact Transgression.height_two ha hp ex h
  · exact Transgression.height_ne_two ha hp ex h

end IndexGeometry.TOP05.HopfSeries
