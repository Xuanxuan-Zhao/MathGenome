import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.List.Lex
import Mathlib.Data.Finset.Max
import Mathlib.Order.WithBot
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalOddIndependence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddProductTests

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddIndependence
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n d : ℕ}

-- The single-letter tests below adapt the split parent's arithmetic.
/-- In the odd prime case, once the leftmost positive power is strictly
below the top, admissibility forces all remaining powers below the top. -/
lemma odd_tail (hp : 2 < p) (hn : 0 < n) {i : ℕ} {w : Word}
    (hi : i ≠ 0) (ha : admissible p (i::w)) (hs : 2*i < n + weight p w) :
    strict p n (i::w) := by
  induction w using WellFounded.induction (measure (fun u : Word => u.length)).wf generalizing i with
  | h w ih =>
    have hp' : p ≠ 2 := by omega
    rw [strict,ite_eq_right hp']
    refine ⟨hs,?_⟩
    rw [admissible,ite_eq_right hi] at ha
    have aux (j : ℕ) : 2*j*(p-1) + 2*j = 2*(p*j) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.mul_assoc,Nat.mul_comm j]
    cases w with
    | nil => trivial
    | cons j v =>
      by_cases hj : j = 0
      · subst j
        rw [strict,ite_eq_right hp']
        refine ⟨by omega,?_⟩
        cases v with
        | nil => trivial
        | cons k t =>
          simp only [follows,ite_true,List.headD_cons] at ha
          obtain ⟨hb,hk⟩ := ha
          rw [admissible,ite_eq_left rfl,List.headD_cons] at hk
          simp only [weight,shift,ite_eq_right hp',ite_true,ite_eq_right hk.1.2] at hs
          exact ih t (by change t.length < (0::k::t).length; simp) hk.1.2 hk.2 (by have := aux k; omega)
      · rw [follows,ite_eq_right hj] at ha
        rw [weight,shift,ite_eq_right hp',ite_eq_right hj] at hs
        exact ih v (by change v.length < (j::v).length; simp) hj ha.2 (by have := aux j; omega)
/-- A new generator at an odd prime is either a top power on the old
fiber or that power preceded by the Bockstein. -/
lemma odd_new (hp : 2 < p) (hn : 0 < n) {w : Word}
    (ha : admissible p w) (hs : strict p (n+1) w) (h : ¬strict p n w) :
    ∃ (i : ℕ) (v : Word), i ≠ 0 ∧ 2*i = degree p n v ∧
      admissible p v ∧ strict p (n+1) v ∧ (w = i::v ∨ w = 0::i::v) := by
  have hp' : p ≠ 2 := by omega
  have step {i : ℕ} {v : Word} (hi : i ≠ 0) (a : admissible p (i::v))
      (s : strict p (n+1) (i::v)) (t : ¬strict p n (i::v)) :
      2*i = degree p n v := by
    rw [strict,ite_eq_right hp'] at s
    have := mt (odd_tail hp hn hi a) t
    unfold degree; omega
  cases w with
  | nil => exact (h trivial).elim
  | cons i v =>
    by_cases hi : i = 0
    · subst i
      cases v with
      | nil => exact (h ⟨by simp [hp',hn],trivial⟩).elim
      | cons j v =>
        rw [admissible,ite_eq_left rfl,List.headD_cons] at ha
        have ht : ¬strict p n (j::v) := fun e => h ⟨by simp [hp']; omega,e⟩
        exact ⟨j,v,ha.1.2,step ha.1.2 ha.2 hs.2 ht,ha.2.2,hs.2.2,Or.inr rfl⟩
    exact ⟨i,v,hi,step hi ha hs h,ha.2,hs.2,Or.inl rfl⟩
/-- The converse to odd_new. A top power in degree n yields two new
generators at n+1, one with and one without the leading Bockstein. -/
lemma odd_pair (hp : 2 < p) (hn : 0 < n) {w : Word}
    (ha : admissible p w) (hs : strict p (n+1) w) {i : ℕ} (he : 2*i = degree p n w) :
    (admissible p (i::w) ∧ strict p (n+1) (i::w) ∧ ¬strict p n (i::w)) ∧
    (admissible p (0::i::w) ∧ strict p (n+1) (0::i::w) ∧ ¬strict p n (0::i::w)) := by
  have hp' : p ≠ 2 := by omega
  unfold degree at he
  have hi : i ≠ 0 := by omega
  have aux (j : ℕ) : 2*j*(p-1) + 2*j = 2*(p*j) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ p),
      Nat.mul_assoc,Nat.mul_comm j]
  have hf : follows p i w := by
    cases w with
    | nil => trivial
    | cons j v =>
      by_cases hj : j = 0
      · subst j
        cases v with
        | nil => simp [follows]; omega
        | cons k t =>
          rw [admissible,ite_eq_left rfl,List.headD_cons] at ha
          have h := hs.2.1
          rw [ite_eq_right hp'] at h
          simp only [weight,shift,ite_eq_right hp',ite_true,ite_eq_right ha.1.2] at he
          simp only [follows,ite_true,List.headD_cons]
          have := aux k
          omega
      · rw [follows,ite_eq_right hj]
        rw [weight,shift,ite_eq_right hp',ite_eq_right hj] at he
        rw [strict,ite_eq_right hp'] at hs
        have := aux j
        omega
  have hi' : admissible p (i::w) := by
    rw [admissible,ite_eq_right hi]; exact ⟨hf,ha⟩
  have h1 : strict p (n+1) (i::w) := by
    rw [strict,ite_eq_right hp']; exact ⟨by omega,hs⟩
  have h2 : ¬strict p n (i::w) := by rw [strict,ite_eq_right hp']; omega
  refine ⟨⟨hi',h1,h2⟩,?_,?_,fun h => h2 h.2⟩
  · rw [admissible,ite_eq_left rfl,List.headD_cons]
    exact ⟨⟨hp',hi⟩,hi'⟩
  · rw [strict,ite_eq_right hp']
    exact ⟨by omega,h1⟩

abbrev Gen (p n : ℕ) := {w : Word // admissible p w ∧ strict p n w}
abbrev EvenGen (p n : ℕ) := {w : Gen p n // Even (degree p n w.val)}

def tower (p n : ℕ) (w : Word) : ℕ → Word
  | 0 => w
  | k+1 => let v := tower p n w k
           (degree p n v / 2) :: v

lemma strict_next (w : Word) (h : strict p n w) : strict p (n+1) w := by
  induction w with
  | nil => trivial
  | cons i w ih => exact ⟨by have := h.1; omega, ih h.2⟩

lemma top_degree (hp : 2 < p) (hn : 0 < n) {w : Word} {i : ℕ}
    (e : 2*i = degree p n w) : degree p n (i::w) = p * degree p n w := by
  have hi : i ≠ 0 := by unfold degree at e; omega
  have t : 2*i*(p-1) + 2*i = p * (2*i) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.mul_comm p]
  rw [← e] 
  unfold degree at *
  rw [weight,shift,ite_eq_right (by omega : p ≠ 2),ite_eq_right hi]
  omega

lemma tower_info (hp : 2 < p) (hn : 0 < n) (w : EvenGen p n) (k : ℕ) :
    let v := tower p n w.val.val k
    admissible p v ∧ strict p (n+1) v ∧ Even (degree p n v) ∧
    degree p n v = p^k * degree p n w.val.val := by
  induction k with
  | zero => exact ⟨w.val.property.1, strict_next _ w.val.property.2, w.property, by simp [tower]⟩
  | succ k ih =>
    obtain ⟨a,s,e,h⟩ := ih
    have t := Nat.two_mul_div_two_of_even e
    obtain ⟨⟨a',s',_⟩,_⟩ := odd_pair hp hn a s t
    refine ⟨a',s',?_,?_⟩
    · rw [tower, top_degree hp hn t]
      exact e.mul_left _
    · rw [tower, top_degree hp hn t,h,pow_succ',mul_assoc]

lemma tower_not_strict (hp : 2 < p) (hn : 0 < n) (w : EvenGen p n) (k : ℕ) :
    ¬ strict p n (tower p n w.val.val (k+1)) := by
  obtain ⟨a,s,e,_⟩ := tower_info hp hn w k
  exact (odd_pair hp hn a s (Nat.two_mul_div_two_of_even e)).1.2.2

lemma tower_unique (hp : 2 < p) (hn : 0 < n) {v w : EvenGen p n} {j k : ℕ}
    (h : tower p n v.val.val j = tower p n w.val.val k) : v = w ∧ j = k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨Subtype.ext (Subtype.ext h),rfl⟩
    | succ k => exact (tower_not_strict hp hn w k (h ▸ (show strict p n
        (tower p n v.val.val 0) from v.val.property.2))).elim
  | succ j ih =>
    cases k with
    | zero => exact (tower_not_strict hp hn v j (by rw [h]; exact w.val.property.2)).elim
    | succ k =>
      rw [tower,tower] at h
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj h).2
      exact ⟨rfl,rfl⟩

lemma even_decompose (hp : 2 < p) (hn : 0 < n) {u : Word}
    (ha : admissible p u) (hs : strict p (n+1) u) (he : Even (degree p n u)) :
    ∃ w : EvenGen p n, ∃ k, u = tower p n w.val.val k := by
  induction u using WellFounded.induction (measure (fun u : Word => u.length)).wf with
  | h u ih =>
    by_cases t : strict p n u
    · exact ⟨⟨⟨u,ha,t⟩,he⟩,0,rfl⟩
    obtain ⟨i,v,hi,e,a,s,rfl|rfl⟩ := odd_new hp hn ha hs t
    · obtain ⟨w,k,rfl⟩ := ih v (by change v.length < (i::v).length; simp) a s
        ⟨i,by omega⟩
      refine ⟨w,k+1,?_⟩
      rw [tower, ← e, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    · have hd := top_degree hp hn e
      have ev : Even (degree p n (i::v)) := hd.symm ▸
        (show Even (p * degree p n v) from Even.mul_left ⟨i,by omega⟩ p)
      obtain ⟨k,hk⟩ := ev
      obtain ⟨l,hl⟩ := he
      unfold degree at hk hl
      rw [weight,shift,ite_eq_right (by omega : p ≠ 2),ite_eq_left rfl] at hl
      omega

/-- Old generators, transgressions of positive-height p-power towers,
and the extra classes from the Bocksteins of those transgressions. -/
inductive Index (p n : ℕ) where
  | old (w : Gen p n)
  | trans (w : EvenGen p n) (k : ℕ)
  | secondary (w : EvenGen p n) (k : ℕ)

def encode : Index p n → Word
  | .old w => w.val
  | .trans w k => tower p n w.val.val (k+1)
  | .secondary w k => 0 :: tower p n w.val.val (k+1)

lemma new_info (hp : 2 < p) (hn : 0 < n) (w : EvenGen p n) (k : ℕ) :
    let v := tower p n w.val.val (k+1)
    admissible p (0::v) ∧ strict p (n+1) (0::v) ∧ ¬strict p n (0::v) := by
  obtain ⟨a,s,e,_⟩ := tower_info hp hn w k
  exact (odd_pair hp hn a s (Nat.two_mul_div_two_of_even e)).2

def generator (hp : 2 < p) (hn : 0 < n) (x : Index p n) : Gen p (n+1) :=
  ⟨encode x, by
    cases x with
    | old w => exact ⟨w.property.1, strict_next _ w.property.2⟩
    | trans w k =>
      obtain ⟨a,s,_⟩ := tower_info hp hn w (k+1)
      exact ⟨a,s⟩
    | secondary w k =>
      obtain ⟨a,s,_⟩ := new_info hp hn w k
      exact ⟨a,s⟩⟩

lemma distinct_species (hp : 2 < p) (hn : 0 < n) (v w : EvenGen p n) (j k : ℕ) :
    tower p n v.val.val (j+1) ≠ 0 :: tower p n w.val.val (k+1) := by
  intro h
  rw [tower] at h
  have h0 := (List.cons.inj h).1
  have he := Nat.two_mul_div_two_of_even (tower_info hp hn v j).2.2.1
  unfold degree at he h0
  omega

theorem generator_bijective (hp : 2 < p) (hn : 0 < n) :
    Function.Bijective (generator hp hn) := by
  constructor
  · intro x y h
    have e : encode x = encode y := congrArg Subtype.val h
    cases x <;> cases y <;> simp only [encode] at e
    · exact congrArg Index.old (Subtype.ext e)
    · rename_i v w k
      exact (tower_not_strict hp hn w k (e ▸ v.property.2)).elim
    · rename_i v w k
      exact ((new_info hp hn w k).2.2 (e ▸ v.property.2)).elim
    · rename_i v j w
      exact (tower_not_strict hp hn v j (e.symm ▸ w.property.2)).elim
    · obtain ⟨rfl,hk⟩ := tower_unique hp hn e
      rw [Nat.succ.inj hk]
    · exact (distinct_species hp hn _ _ _ _ e).elim
    · rename_i v j w
      exact ((new_info hp hn v j).2.2 (e.symm ▸ w.property.2)).elim
    · exact (distinct_species hp hn _ _ _ _ e.symm).elim
    · obtain ⟨rfl,hk⟩ := tower_unique hp hn (List.cons.inj e).2
      rw [Nat.succ.inj hk]
  · rintro ⟨u,a,s⟩
    by_cases h : strict p n u
    · exact ⟨.old ⟨u,a,h⟩,rfl⟩
    obtain ⟨i,v,hi,e,av,sv,hv⟩ := odd_new hp hn a s h
    obtain ⟨w,k,rfl⟩ := even_decompose hp hn av sv ⟨i,by omega⟩
    have he : tower p n w.val.val (k+1) = i :: tower p n w.val.val k := by
      rw [tower, ← e, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rcases hv with rfl|rfl
    · exact ⟨.trans w k,Subtype.ext he⟩
    · exact ⟨.secondary w k,Subtype.ext (congrArg (List.cons 0) he)⟩

variable {P : Powers.{0} p} {B : Beta.{0} p}

lemma grade_comp {m k : ℕ} (a : m = k) (b : k = d) (x : Group p n m) :
    regrade b (regrade a x) = regrade (a.trans b) x := by
  subst k d; rfl

lemma eval_pos (hp : p ≠ 2) (x : Group p n n) (w : Word) {i : ℕ} (hi : i ≠ 0) :
    act (powers P B n hp) x (i::w) =
      regrade (by simp only [deg,degree,weight,shift,ite_eq_right hp,ite_eq_right hi]; omega)
        (P _ i _ (act (powers P B n hp) x w)) := by
  rw [act]
  conv => lhs; arg 2; unfold powers; rw [dite_eq_right hi]
  rw [grade_comp]; rfl

lemma eval_zero (hp : p ≠ 2) (x : Group p n n) (w : Word) :
    act (powers P B n hp) x (0::w) =
      regrade (by simp only [degree,weight,shift,ite_eq_right hp,ite_true]; omega)
        (B _ _ (act (powers P B n hp) x w)) := by
  rw [act]
  conv => lhs; arg 2; unfold powers; rw [dite_eq_left rfl]
  rw [grade_comp]; rfl

def TopLaw (P : Powers.{0} p) (c : Cups p (space p n)) : Prop :=
  ∀ i (x : Group p n (2*i)), P _ i (2*i) x =
    regrade (by unfold deg; rw [Nat.succ_mul,Nat.mul_comm (p-1)]; ring) (iterateCup c x (p-1))

lemma top_law_exists (h : Laws P) (n : ℕ) : ∃ c : Cups p (space p n), IsCup c ∧ TopLaw P c := by
  obtain ⟨c,hc,ht,_⟩ := h.2.2.2.2.2.1 (space p n)
  exact ⟨c,hc,ht⟩

lemma top_law_cast {c : Cups p (space p n)} (h : TopLaw P c) {i m : ℕ}
    (e : 2*i=m) (x : Group p n m) :
    P _ i m x = regrade (by subst m; unfold deg; rw [Nat.succ_mul,Nat.mul_comm (p-1)]; ring)
      (iterateCup c x (p-1)) := by
  subst m; exact h i x

/-- Each step of a tower on the fiber is the actual p-fold cup power. -/
theorem tower_eval (hp : 2 < p) (hn : 0 < n) {c : Cups p (space p n)}
    (h : TopLaw P c) (x : Group p n n) (w : EvenGen p n) (k : ℕ) :
    let A := powers P B n (by omega)
    let v := tower p n w.val.val k
    act A x (tower p n w.val.val (k+1)) =
      regrade (by
        have e := Nat.two_mul_div_two_of_even (tower_info hp hn w k).2.2.1
        rw [tower, top_degree hp hn e, Nat.sub_add_cancel (by omega : 1 ≤ p)])
        (iterateCup c (act A x v) (p-1)) := by
  intro A v
  have e := Nat.two_mul_div_two_of_even (tower_info hp hn w k).2.2.1
  have hi : degree p n v / 2 ≠ 0 := by
    change 2*(degree p n v / 2) = degree p n v at e
    unfold degree at *
    omega
  unfold A
  change act _ x ((degree p n v / 2) :: v) = _
  rw [eval_pos _ _ _ hi,top_law_cast h e,grade_comp]

open CategoryTheory
open P202Specs.RelativeSingularChains (Pair)

section Transgression
variable {X : Pair.{0}} (g : absPair X.sub ⟶ space p n) (f : X ⟶ space p (n+1))

/-- The scalar records the accumulated signs on the base side. -/
def Trans {a b : ℕ} (r : ℤ) (x : Group p n a) (y : Group p (n+1) b) : Prop :=
  ∃ e : b = a+1, Boundary X (hPull g (ZMod p) a x)
    (regrade e (r • hPull f (ZMod p) b y))

variable {g f} {a b : ℕ} {r : ℤ} {x : Group p n a} {y : Group p (n+1) b}

lemma Trans.cast {j k : ℕ} (ha : a = j) (hb : b = k) (h : Trans g f r x y) :
    Trans g f r (regrade ha x) (regrade hb y) := by
  subst j k; exact h

lemma Trans.power (hP : Laws P) (i : ℕ) (h : Trans g f r x y) :
    Trans g f r (P _ i _ x) (P _ i _ y) := by
  obtain ⟨e,h⟩ := h
  subst b
  refine ⟨by unfold deg; omega,?_⟩
  have t := hP.2.2.2.2.1 X i a _ _ h
  change Boundary X (P _ i a (hPull g (ZMod p) a x))
    (regrade _ (P _ i (a+1) (r • hPull f (ZMod p) (a+1) y))) at t
  rw [map_zsmul,hP.1,hP.1] at t
  exact t

def BetaBoundary (B : Beta.{0} p) : Prop :=
  (∀ {U V : Pair.{0}} (q : U ⟶ V) m z,
    B U m (hPull q (ZMod p) m z) = hPull q (ZMod p) (m+1) (B V m z)) ∧
  ∀ (U : Pair.{0}) m (z : Coh p (absPair U.sub) m) t, Boundary U z t →
    Boundary U (B _ m z) (-(B U (m+1) t))

lemma Trans.beta (hB : BetaBoundary B) (h : Trans g f r x y) :
    Trans g f (-r) (B _ _ x) (B _ _ y) := by
  obtain ⟨e,h⟩ := h
  subst b
  refine ⟨rfl,?_⟩
  have t := hB.2 X a _ _ h
  change Boundary X (B _ a (hPull g (ZMod p) a x))
    (-(B _ (a+1) (r • hPull f (ZMod p) (a+1) y))) at t
  rw [map_zsmul,hB.1,hB.1,← neg_zsmul] at t
  exact t

def sign : Word → ℤ
  | [] => 1
  | i :: w => if i = 0 then -sign w else sign w

lemma sign_unit (w : Word) : sign w = 1 ∨ sign w = -1 := by
  induction w with
  | nil => exact Or.inl rfl
  | cons i w ih =>
    rw [sign]; split <;> omega

lemma trans_word (hp : p ≠ 2) (hP : Laws P) (hB : BetaBoundary B)
    {u : Group p n n} {v : Group p (n+1) (n+1)} (h : Trans g f 1 u v) (w : Word) :
    Trans g f (sign w) (act (powers P B n hp) u w) (act (powers P B (n+1) hp) v w) := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    by_cases hi : i = 0
    · subst i
      rw [sign,ite_eq_left rfl,eval_zero,eval_zero]
      exact Trans.cast _ _ (ih.beta hB)
    · rw [sign,ite_eq_right hi,eval_pos _ _ _ hi,eval_pos _ _ _ hi]
      exact Trans.cast _ _ (ih.power hP i)
end Transgression

theorem species_degrees (hp : 2 < p) (hn : 0 < n) (w : EvenGen p n) (k : ℕ) :
    let D := p^(k+1) * degree p n w.val.val
    degree p (n+1) (encode (.trans w k)) = D+1 ∧
    degree p (n+1) (encode (.secondary w k)) = D+2 := by
  intro D
  have h : degree p n (tower p n w.val.val (k+1)) = D :=
    (tower_info hp hn w (k+1)).2.2.2
  unfold degree at h ⊢
  simp only [encode,weight,shift,ite_eq_right (by omega : p ≠ 2),ite_true]
  omega

theorem secondary_eval (hp : p ≠ 2) (v : Group p (n+1) (n+1)) (w : EvenGen p n) (k : ℕ) :
    let A := powers P B (n+1) hp
    act A v (encode (.secondary w k)) =
      regrade (by simp only [encode,degree,weight,shift,ite_eq_right hp,ite_true]; omega)
        (B _ _ (act A v (encode (.trans w k)))) :=
  eval_zero hp _ _

theorem betaBoundary_of_formula (h : IsBeta B) : BetaBoundary B := by
  obtain ⟨s,_,_,hs⟩ := h
  refine ⟨?_,OddPower.bockstein_boundary hs⟩
  intro U V q m z
  exact Bockstein.pull_natural q (hs U m) (hs V m) z

theorem word_boundary (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B)
    (ι : Family.{0}) {X : Pair.{0}} (g : absPair X.sub ⟶ space p n)
    (f : X ⟶ space p (n+1))
    (h : Boundary X (hPull g (ZMod p) n (ι (ZMod p) n))
      (hPull f (ZMod p) (n+1) (ι (ZMod p) (n+1)))) (w : Word) :
    Trans g f (sign w) (act (powers P B n hp) (ι (ZMod p) n) w)
      (act (powers P B (n+1) hp) (ι (ZMod p) (n+1)) w) := by
  apply trans_word hp hP (betaBoundary_of_formula hB)
  refine ⟨rfl,?_⟩
  rw [one_smul]
  exact h

theorem top_law (hP : Laws P) {c : Cups p (space p n)} (hc : IsCup c) : TopLaw P c := by
  obtain ⟨c',hc',ht⟩ := top_law_exists hP n
  rw [OddPower.cup_unique hc hc']
  exact ht


/-- Below the first possible secondary degree, all generators are detected
at the level of indices by desuspension to an old word or a tower. -/
theorem below_secondary (hp : 2 < p) (hn : 0 < n) (v : Gen p (n+1))
    (hd : degree p (n+1) v.val < p*n+2) :
    strict p n v.val ∨ ∃ w : EvenGen p n, ∃ k, v.val = tower p n w.val.val (k+1) := by
  obtain ⟨x,rfl⟩ := (generator_bijective hp hn).2 v
  cases x with
  | old w => exact Or.inl w.property.2
  | trans w k => exact Or.inr ⟨w,k,rfl⟩
  | secondary w k =>
    change degree p (n+1) (encode (.secondary w k)) < p*n+2 at hd
    rw [(species_degrees hp hn w k).2] at hd
    have hpow : p ≤ p^(k+1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    have h := Nat.mul_le_mul hpow (show n ≤ degree p n w.val.val from Nat.le_add_right _ _)
    omega

section Stable
variable {j : ℕ}

lemma sign_weight (hp : p ≠ 2) (w : Word) : sign w = (-1 : ℤ)^weight p w := by
  induction w with
  | nil => simp [sign,weight]
  | cons i w ih =>
    rw [sign,ih,weight,pow_add,shift,ite_eq_right hp]
    split
    · simp
    · rw [Nat.mul_assoc, pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow, one_mul]

end Stable
section Cone
open JointGeometry.Spectra.Specs P202Specs.RelativeSingularChains
open CategoryTheory.Limits HomologicalComplex P202Specs.ChainLES
open OrdinarySpec SmashSpec BocksteinSpec
set_option backward.defeqAttrib.useBackward true
variable {X : BasedSpace.{0}}

abbrev conePair (X : BasedSpace.{0}) := Ordinary.imagePair (.id X)

lemma cone_maps (X : BasedSpace.{0}) (hx : Nonempty (Spaces.basedCells X)) :
    ∃ g : absPair (conePair X).sub ⟶ pt X,
    ∃ φ : sequence sing (conePair X) ⟶ coneSeq (.id X),
      φ.τ₁ = projection sing (absPair (conePair X).sub) ≫ relativeMap sing g ∧
      φ.τ₃ ≫ Ordinary.coneProjection (.id X) = relativeMap sing (Ordinary.collapseMap (.id X)) := by
  have : T2Space X := hx.some.val.hausdorff
  let P := conePair X
  let C := mappingCone (.id X)
  let e : X.space ≅ P.sub := TopCat.isoOfHomeo (Ordinary.coneClosed (.id X)).isEmbedding.toHomeomorph
  let g : absPair P.sub ⟶ pt X := ⟨e.inv,by intro x h; exact False.elim h⟩
  let a := projection sing (absPair P.sub) ≫ relativeMap sing g
  let b := projection sing (pt C)
  have h : a ≫ push (coneInclusion (.id X)) = inclusion sing P ≫ b := by
    apply (cancel_epi (sing.map e.hom)).mp
    unfold a
    rw [projection_map,← Category.assoc,← Category.assoc,← sing.map_comp]
    change (sing.map (e.hom ≫ e.inv) ≫ projection sing (pt X)) ≫ _ = _
    rw [e.hom_inv_id,sing.map_id,Category.id_comp]
    unfold push
    rw [projection_map]
    unfold P202Specs.RelativeSingularChains.inclusion
    rw [← Category.assoc,← sing.map_comp]
    rfl
  let c := cokernel.map _ _ a b h.symm
  have hc : projection sing P ≫ c = b ≫ (coneSeq (.id X)).g := cokernel.π_desc _ _ _
  refine ⟨g,ShortComplex.Hom.mk a b c h hc.symm,rfl,?_⟩
  change c ≫ _ = _
  apply (cancel_epi (projection sing P)).mp
  rw [← Category.assoc,hc,Category.assoc,Ordinary.coneProjection_eq,projection_map]
  unfold b push
  rw [projection_map]
  rfl

lemma collapse_inj (hx : Nonempty (Spaces.basedCells X)) (p d : ℕ) :
    Function.Injective (hPull (Ordinary.collapseMap (.id X)) (ZMod p) d) := by
  obtain ⟨D,hD⟩ := Ordinary.coneGood (.id X) hx.some
  have hi := (Ordinary.collapseIso (.id X) D hD (ZMod p)).2
  have ht := (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp hi (d : ℤ))
  exact (ModuleCat.mono_iff_injective _).mp (inferInstanceAs (Mono
    (back (relativeMap sing (Ordinary.collapseMap (.id X))) (ZMod p) d)))

lemma back_comp {U V W : Ch.{0}} (a : U ⟶ V) (b : V ⟶ W) (p d : ℕ) :
    back (a ≫ b) (ZMod p) d = back b (ZMod p) d ≫ back a (ZMod p) d := by
  unfold back
  rw [op_comp,CategoryTheory.Functor.map_comp,homologyMap_comp]

lemma cone_delta {g : absPair (conePair X).sub ⟶ pt X}
    (φ : sequence sing (conePair X) ⟶ coneSeq (.id X))
    (ha : φ.τ₁ = projection sing (absPair (conePair X).sub) ≫ relativeMap sing g)
    (hb : φ.τ₃ ≫ Ordinary.coneProjection (.id X) = relativeMap sing (Ordinary.collapseMap (.id X)))
    {x : H X (ZMod p) d} {y : H (suspension X) (ZMod p) (d+1)} (hs : Suspended x y) :
    connecting (Ordinary.pairs (conePair X) (ZMod p)).2.choose (d : ℤ) ((d+1 : ℕ) : ℤ)
        (by simp) (back (projection sing (absPair (conePair X).sub)) (ZMod p) d
          (hPull g (ZMod p) d x)) =
      hPull (Ordinary.collapseMap (.id X)) (ZMod p) (d+1) y := by
  obtain ⟨u,q,k,hu,hq,_,_,eq⟩ := hs
  have eu : u = Cofiber.boundary (.id X) := by
    apply BasedMap.ext
    intro a
    exact Cofiber.coneInd (.id X) (P := fun w => u w = Cofiber.boundary (.id X) w)
      (fun b => hu.1 b) (fun t b => hu.2 t b) a
  subst u
  have eq' : q = Ordinary.coneProjection (.id X) := (cancel_epi (coneSeq (.id X)).g).mp
    (hq.trans (Ordinary.coneProjection_eq (.id X)).symm)
  subst q
  let l := (Ordinary.pairs (conePair X) (ZMod p)).2.choose
  let ψ := (contra (ZMod p)).mapShortComplex.map (ShortComplex.opMap φ)
  have hn := HomologySequence.δ_naturality ψ
    (shortExact_of_degreewise_shortExact _ k) (shortExact_of_degreewise_shortExact _ l)
    (d : ℤ) ((d+1 : ℕ) : ℤ) (by simp)
  change connecting k _ _ _ ≫ back φ.τ₃ (ZMod p) _ =
    back φ.τ₁ (ZMod p) _ ≫ connecting l _ _ _ at hn
  rw [ha,back_comp] at hn
  refine (congrArg (fun t => t x) hn.symm).trans ?_
  change back φ.τ₃ (ZMod p) (d+1 : ℕ) (connecting k _ _ _ x) = _
  rw [eq]
  change (back (Ordinary.coneProjection (.id X)) (ZMod p) (d+1 : ℕ) ≫
    back φ.τ₃ (ZMod p) (d+1 : ℕ)) y = _
  rw [← back_comp,hb]
  rfl

lemma pull_pair_comp {U V W : Pair.{0}} (a : U ⟶ V) (b : V ⟶ W)
    (z : Coh p W d) :
    hPull (a ≫ b) (ZMod p) d z = hPull a (ZMod p) d (hPull b (ZMod p) d z) := by
  change back ((relativeFunctor sing).map (a ≫ b)) (ZMod p) d z = _
  rw [CategoryTheory.Functor.map_comp,back_comp]
  rfl

lemma realizes_susp {ι : Family.{0}} (hr : Represents ι)
    (hs : Nonempty (Spaces.basedCells (suspension X)))
    (y : H (suspension X) (ZMod p) (n+1)) :
    ∃ f : BasedMap (suspension X) (K (ZMod p) (n+1)),
      pullH f (ZMod p) (n+1) (ι (ZMod p) (n+1)) = y := by
  obtain ⟨e,he,_⟩ := hr (ZMod p) (n+1) _ hs
  obtain ⟨a,rfl⟩ := e.surjective y
  obtain ⟨f,rfl⟩ := Quotient.mk_surjective a
  exact ⟨f,(he f).symm⟩

def transport {U : Pair.{0}} {a b : ℕ} (p : ℕ) (h : a = b) :
    Coh p U a ≃+ Coh p U b where
  toFun := regrade h
  invFun := regrade h.symm
  left_inv := by subst b; intro; rfl
  right_inv := by subst b; intro; rfl
  map_add' := by subst b; intros; rfl

abbrev suspK (p n : ℕ) := suspension (K (ZMod p) n)

def restriction {a b : ℕ} (e : a = b) (f : BasedMap (suspK p n) (K (ZMod p) (n+1))) :
    Group p (n+1) a →+ H (suspK p n) (ZMod p) b :=
  (transport p e).toAddMonoidHom.comp (pullH f (ZMod p) a).toAddMonoidHom

lemma restrict_inj {a b : ℕ} (e : a = b) (f : BasedMap (suspK p n) (K (ZMod p) (n+1)))
    (hf : Function.Injective (pullH f (ZMod p) a)) :
    Function.Injective (restriction e f) :=
  (transport (U := pt (suspK p n)) p e).injective.comp hf

lemma restrict_eq {a : ℕ} (e : a = d+1) (hx : Nonempty (Spaces.basedCells (K (ZMod p) n)))
    (g : absPair (conePair (K (ZMod p) n)).sub ⟶ space p n)
    (f : BasedMap (suspK p n) (K (ZMod p) (n+1))) (r : ℤ)
    {x : Group p n d} {y : Group p (n+1) a} {z : H (suspK p n) (ZMod p) (d+1)}
    (hz : Boundary (conePair (K (ZMod p) n)) (hPull g (ZMod p) d x)
      (hPull (Ordinary.collapseMap (.id _)) (ZMod p) (d+1) z))
    (h : Trans g (Ordinary.collapseMap (.id _) ≫ pointed f) r x y) :
    z = r • restriction e f y := by
  subst a
  obtain ⟨_,h⟩ := h
  apply collapse_inj hx p (d+1)
  rw [map_zsmul]
  change _ = r • hPull _ _ _ (pullH f (ZMod p) _ y)
  have he := (OddPower.boundary_iff.mp hz).symm.trans (OddPower.boundary_iff.mp h)
  rw [pull_pair_comp] at he
  exact he

end Cone
section Comparison
open JointGeometry.Spectra.Specs SmashSpec
set_option backward.defeqAttrib.useBackward true
variable {ι : Family.{0}}

/-- Choose a representing map of the suspended fundamental class. The
given Family need not be normalized or itself satisfy SuspensionLaw. -/
theorem representing_restriction (hp : p ≠ 2) (hr : Represents ι) (hP : Laws P)
    (hB : IsBeta B) (n : ℕ) :
    ∃ f : BasedMap (suspK p n) (K (ZMod p) (n+1)),
      ∀ (j : ℕ) (E : Group p n (n+j) ≃+ H (suspK p n) (ZMod p) (n+j+1)),
      (∀ x, Suspended x (E x)) →
      ∀ w : StableWord p j,
        E (stableValue (powers P B n hp) (ι (ZMod p) n) w) =
          (-1 : ℤ)^j • restriction (show n+1+j = n+j+1 by omega) f
            (stableValue (powers P B (n+1) hp) (ι (ZMod p) (n+1)) w) := by
  have hx := EMLetters.cells (ZMod p) n
  obtain ⟨g,φ,ha,hb⟩ := cone_maps _ hx
  obtain ⟨e,he⟩ := EMNormalization.susp_exists hx (ZMod p) n
  obtain ⟨f,hf⟩ := realizes_susp hr (Counit.suspCells hx) (e (ι (ZMod p) n))
  let q := Ordinary.collapseMap (.id (K (ZMod p) n))
  have fund : Boundary _ (hPull g (ZMod p) n (ι (ZMod p) n))
      (hPull (q ≫ pointed f) (ZMod p) (n+1) (ι (ZMod p) (n+1))) := by
    rw [pull_pair_comp]
    change Boundary _ _ (hPull q (ZMod p) (n+1) (pullH f (ZMod p) _ _))
    rw [hf]
    exact OddPower.boundary_iff.mpr (cone_delta φ ha hb (he _))
  refine ⟨f,?_⟩
  intro j E hE w
  apply restrict_eq _ hx g f
  · exact OddPower.boundary_iff.mpr (cone_delta φ ha hb (hE _))
  · have h := word_boundary hp hP hB ι g (q ≫ pointed f) fund w.val
    rw [sign_weight hp,w.property.2] at h
    exact Trans.cast (congrArg (n + ·) w.property.2) (congrArg (n+1 + ·) w.property.2) h

end Comparison

section Graded
abbrev Gr (p n : ℕ) := Σ i : ℕ, Group p n i
def pack {i : ℕ} (x : Group p n i) : Gr p n := ⟨i,x⟩
def mulGr (c : Cups p (space p n)) (x y : Gr p n) : Gr p n :=
  pack (c _ _ x.2 y.2)

lemma pack_cast {i j : ℕ} (h : i=j) (x : Group p n i) :
    pack (regrade h x) = pack x := by subst j; rfl

lemma assoc_aux {i j l : ℕ} {c : Cups p (space p n)} (hc : IsCup c)
    (a : (RC (space p n) (ZMod p)).cycles (i : ℤ))
    (b : (RC (space p n) (ZMod p)).cycles (j : ℤ))
    (e : i+j=l)
    (z : (RC (space p n) (ZMod p)).cycles (l : ℤ))
    (h : rVal _ _ l z = cup (LinearMap.mul ℤ (ZMod p)) e (rVal _ _ i a) (rVal _ _ j b)) :
    pack (c i j (rClass _ _ i a) (rClass _ _ j b)) = pack (p := p) (n := n) (rClass _ _ l z) := by
  subst l
  obtain ⟨w,hw,ew⟩ := hc i j a b
  rw [← ew,OddEvaluation.val_inj (hw.trans h.symm)]

lemma mulGr_assoc {c : Cups p (space p n)} (hc : IsCup c) (x y z : Gr p n) :
    mulGr c (mulGr c x y) z = mulGr c x (mulGr c y z) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨k,z⟩ := z
  obtain ⟨a,rfl⟩ := RelativeLaws.reps _ _ i x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps _ _ j y
  obtain ⟨d,rfl⟩ := RelativeLaws.reps _ _ k z
  obtain ⟨u,hu,eu⟩ := hc i j a b
  obtain ⟨v,hv,ev⟩ := hc j k b d
  obtain ⟨w,hw,ew⟩ := hc i (j+k) a v
  simp only [mulGr,pack]
  rw [← eu,← ev,← ew]
  apply assoc_aux hc u d (Nat.add_assoc i j k) w
  rw [hw,hv,hu]
  let m := LinearMap.mul ℤ (ZMod p)
  exact (OrdinaryProducts.cupAssoc _ _ _ _ _ _ _ m m m m (fun a b c => mul_assoc a b c)
    i j k _ _ _).symm

variable {c : Cups p (space p n)} {A : Action p n} {x : Group p n n}

def block (c : Cups p (space p n)) (A : Action p n) (x : Group p n n)
    (w : Word) (r : ℕ) : Gr p n :=
  pack (UniversalHomologySpec.product c A x (List.replicate r w))

lemma block_one (w : Word) : block c A x w 1 = pack (act A x w) := by
  unfold block
  rw [List.replicate_succ,List.replicate_zero,UniversalHomologySpec.product,pack_cast]

lemma block_succ (w : Word) {r : ℕ} (hr : 0 < r) :
    block c A x w (r+1) = mulGr c (pack (act A x w)) (block c A x w r) := by
  cases r with
  | zero => contradiction
  | succ r => rfl

lemma block_add (hc : IsCup c) (w : Word) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    mulGr c (block c A x w r) (block c A x w s) = block c A x w (r+s) := by
  induction r,hr using Nat.le_induction with
  | base => rw [block_one,Nat.one_add,block_succ w hs]
  | succ r hr ih =>
    rw [block_succ w hr,mulGr_assoc hc,ih,Nat.succ_add,block_succ w (by omega : 0 < r+s)]

lemma block_power (hc : IsCup c) {w : Word} {r : ℕ} (hr : 0 < r)
    {i : ℕ} (y : Group p n i) (h : pack y = block c A x w r) (k : ℕ) :
    pack (iterateCup c y k) = block c A x w ((k+1)*r) := by
  induction k with
  | zero => rw [iterateCup,pack_cast,zero_add,one_mul,h]
  | succ k ih =>
    rw [iterateCup,pack_cast]
    change mulGr c (pack (iterateCup c y k)) (pack y) = _
    rw [ih,h,block_add hc w (by positivity) hr,Nat.succ_mul (k+1)]

end Graded

section Primary
variable {j : ℕ}

/-- The primary transgressions in weight j. Height zero is allowed for
every generator. Positive heights are allowed only for even generators. -/
abbrev Primary (p n j : ℕ) := {z : Gen p n × ℕ //
  (z.2 = 0 ∨ Even (degree p n z.1.val)) ∧ p^z.2 * degree p n z.1.val = n+j}

def onFiber (hp : 2 < p) (u : Primary p n j) : Monomial p n (n+j) :=
  ⟨List.replicate (p^u.val.2) u.val.1.val, by
      intro he
      have h := congrArg List.length he
      rw [List.length_replicate,List.length_nil] at h
      exact (pow_ne_zero _ (by omega : p ≠ 0)) h,
    by
      intro w hw
      rw [(List.mem_replicate.mp hw).2]
      exact u.val.1.property,
    by
      apply List.pairwise_replicate.mpr
      rcases u.property.1 with h|h
      · exact Or.inl (by rw [h,pow_zero])
      · exact Or.inr (Or.inr ⟨rfl,Or.inr h⟩),
    by
      rw [total,List.map_replicate,List.sum_replicate,smul_eq_mul]
      exact u.property.2⟩

lemma onFiber_injective (hp : 2 < p) : Function.Injective (onFiber (n := n) (j := j) hp) := by
  intro u v h
  have e : List.replicate (p^u.val.2) u.val.1.val =
      List.replicate (p^v.val.2) v.val.1.val := congrArg Subtype.val h
  have l := congrArg List.length e
  simp only [List.length_replicate] at l
  have hw : u.val.1.val ∈ List.replicate (p^v.val.2) v.val.1.val :=
    e ▸ List.mem_replicate.mpr ⟨pow_ne_zero _ (by omega : p ≠ 0),rfl⟩
  exact Subtype.ext (Prod.ext (Subtype.ext (List.mem_replicate.mp hw).2)
    ((pow_right_strictMono₀ (by omega : 1 < p)).injective l))

lemma primary_info (hp : 2 < p) (hn : 0 < n) (u : Primary p n j) :
    let t := tower p n u.val.1.val u.val.2
    admissible p t ∧ strict p (n+1) t ∧ weight p t = j := by
  obtain ⟨⟨w,k⟩,h,hd⟩ := u
  change p^k * degree p n w.val = n+j at hd
  change k = 0 ∨ Even (degree p n w.val) at h
  rcases h with rfl|he
  · rw [pow_zero,one_mul,degree] at hd
    exact ⟨w.property.1,strict_next _ w.property.2,Nat.add_left_cancel hd⟩
  · obtain ⟨a,s,_,e⟩ := tower_info hp hn ⟨w,he⟩ k
    exact ⟨a,s,Nat.add_left_cancel (e.trans hd)⟩

def onBase (hp : 2 < p) (hn : 0 < n) (u : Primary p n j) : StableWord p j :=
  ⟨tower p n u.val.1.val u.val.2,(primary_info hp hn u).1,(primary_info hp hn u).2.2⟩

/-- Below the first secondary degree all strict words occur on the
primary list. The weight of a word is its degree minus n+1. -/
theorem primary_cover (hp : 2 < p) (hn : 0 < n) (w : StableWord p j)
    (hs : strict p (n+1) w.val) (hd : n+1+j < p*n+2) :
    ∃ u : Primary p n j, onBase hp hn u = w := by
  have h := below_secondary hp hn ⟨w.val,w.property.1,hs⟩
    (by change degree p (n+1) w.val < _; rw [degree,w.property.2]; exact hd)
  change strict p n w.val ∨ ∃ v : EvenGen p n, ∃ k, w.val = tower p n v.val.val (k+1) at h
  rcases h with old|⟨v,k,hv⟩
  · have e : p^0 * degree p n w.val = n+j := by rw [pow_zero,one_mul,degree,w.property.2]
    exact ⟨⟨(⟨w.val,w.property.1,old⟩,0),Or.inl rfl,e⟩,Subtype.ext rfl⟩
  · have e : p^(k+1) * degree p n v.val.val = n+j := by
      rw [← (tower_info hp hn v (k+1)).2.2.2,← hv,degree,w.property.2]
    exact ⟨⟨(v.val,k+1),Or.inr v.property,e⟩,Subtype.ext hv.symm⟩

lemma pack_tower (hp : 2 < p) (hn : 0 < n) {c : Cups p (space p n)}
    (hc : IsCup c) (hP : Laws P) (B : Beta.{0} p)
    (x : Group p n n) (w : EvenGen p n) (k : ℕ) :
    let A := powers P B n (by omega)
    pack (act A x (tower p n w.val.val k)) = block c A x w.val.val (p^k) := by
  intro A
  induction k with
  | zero => rw [pow_zero,block_one]; rfl
  | succ k ih =>
    unfold A
    rw [tower_eval hp hn (top_law hP hc),pack_cast,
      block_power hc (pow_pos (by omega : 0 < p) k) _ ih,
      Nat.sub_add_cancel (by omega : 1 ≤ p),pow_succ']

lemma primary_eval (hp : 2 < p) (hn : 0 < n) {c : Cups p (space p n)}
    (hc : IsCup c) (hP : Laws P) (B : Beta.{0} p)
    (x : Group p n n) (u : Primary p n j) :
    let A := powers P B n (by omega)
    stableValue A x (onBase hp hn u) = monomialValue c A x (onFiber hp u) := by
  intro A
  suffices he : pack (stableValue A x (onBase hp hn u)) =
      pack (monomialValue c A x (onFiber hp u)) from eq_of_heq (Sigma.mk.inj he).2
  unfold stableValue monomialValue
  rw [pack_cast,pack_cast]
  change pack (act A x (tower p n u.val.1.val u.val.2)) =
    block c A x u.val.1.val (p^u.val.2)
  rcases u.property.1 with h|h
  · rw [h,pow_zero,block_one]; rfl
  · exact pack_tower hp hn hc hP B x ⟨u.val.1,h⟩ u.val.2

/-- Independence of all primary transgressions in every degree. -/
theorem primary_independent (hp : 2 < p) (hn : 0 < n) {ι : Family.{0}} (hr : Represents ι)
    (hP : Laws P) (hB : IsBeta B)
    (hu : Free (powers P B n (by omega)) (ι (ZMod p) n)) (j : ℕ) :
    let t := stableValue (d := j) (powers P B (n+1) (by omega)) (ι (ZMod p) (n+1))
    Function.Injective (fun a : Primary p n j →₀ ZMod p =>
      a.sum fun i r => r.val • t (onBase hp hn i)) := by
  intro t
  obtain ⟨c,hc,Hc⟩ := hu
  let v := monomialValue (d := n+j) c (powers P B n (by omega)) (ι (ZMod p) n)
  let s : Primary p n j ↪ Monomial p n (n+j) := ⟨onFiber hp,onFiber_injective hp⟩
  obtain ⟨f,hf⟩ := representing_restriction (by omega : p ≠ 2) hr hP hB n
  obtain ⟨e,he⟩ := EMNormalization.susp_exists (EMLetters.cells (ZMod p) n) (ZMod p) (n+j)
  let D := (-1 : ℤ)^j • restriction (show n+1+j = n+j+1 by omega) f
  intro a b hab
  apply Finsupp.embDomain_injective s
  apply (Hc (n+j)).2.1
  apply e.injective
  have aux (r : Primary p n j →₀ ZMod p) :
      e ((r.embDomain s).sum fun i z => z.val • v i) =
        D (r.sum fun i z => z.val • t (onBase hp hn i)) := by
    have hv (i : Primary p n j) : e (v (s i)) = D (t (onBase hp hn i)) := by
      unfold v
      rw [show s i = onFiber hp i from rfl,← primary_eval hp hn hc hP]
      exact hf j e he _
    rw [Finsupp.sum_embDomain]
    simp only [Finsupp.sum,map_sum,map_nsmul,hv]
  exact (aux a).trans ((congrArg D hab).trans (aux b).symm)

end Primary
end IndexGeometry.TOP05.UniversalOddIndependence

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddIndependence
open CategoryTheory HomologicalComplex UniversalHomologySpec OddPowerSpec ProductSpec
open P202Specs.RelativeSingularChains (Pair)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
variable {p m n k : ℕ} {X : Pair.{0}} {P : Powers.{0} p} {B : Beta.{0} p}

private lemma cup_coeff {A D E F G H : Type}
    [CommRing A] [CommRing D] [CommRing E] [CommRing F] [CommRing G] [CommRing H]
    (f : A →ₗ[ℤ] D) (g : E →ₗ[ℤ] F) (h : G →ₗ[ℤ] H)
    (u : A →ₗ[ℤ] E →ₗ[ℤ] G) (v : D →ₗ[ℤ] F →ₗ[ℤ] H)
    (e : ∀ a b, h (u a b) = v (f a) (g b))
    {Y : TopCat.{0}} (a : Co Y m A) (b : Co Y n E) (r : m+n=k) :
    h.comp (cup u r a b) = cup v r (f.comp a) (g.comp b) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (P202Specs.SingularChains.Chains ℤ Y k)).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, RelativeLaws.cup_single, e]

private lemma raw_relative {A : Type} [AddCommGroup A] (a : Co X.space n A)
    (h : pull X.inclusion a = 0) :
    ∃ l : (RC X A).X (n : ℤ), relVal X A n l = a := by
  obtain ⟨hs,hx⟩ := RelativeLaws.coordinates X n
  have hk : (relCoord X n).ker ≤ a.ker := by
    intro x he
    obtain ⟨y,rfl⟩ := (hx x).mp he
    exact DFunLike.congr_fun h y
  exact ⟨(relCoord X n).liftOfSurjective hs ⟨a,hk⟩,
    LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hs hk⟩

private lemma cup_cycle_cast {c : Cups p X} (hc : IsCup c) (r : m+n=k)
    (a : (RC X (ZMod p)).cycles (m : ℤ)) (b : (RC X (ZMod p)).cycles (n : ℤ)) :
    ∃ z : (RC X (ZMod p)).cycles (k : ℤ),
      rVal X _ k z = cup (LinearMap.mul ℤ (ZMod p)) r (rVal X _ m a) (rVal X _ n b) ∧
      rClass X _ k z = regrade r (c m n (rClass X _ m a) (rClass X _ n b)) := by
  subst k
  exact hc m n a b

private lemma sequence_mul [NeZero p]
    (s : BocksteinSpec.Sequence (ZMod p) (ZMod (p^2)) (ZMod p))
    (hi : ∀ a : ℕ, s.inc a = ↑(p*a)) (hq : ∀ a : ℕ, s.proj a = ↑a) :
    (∀ a b, s.proj (a*b) = s.proj a * s.proj b) ∧
    (∀ a b, s.inc (a * s.proj b) = s.inc a * b) ∧
    (∀ a b, s.inc (s.proj a * b) = a * s.inc b) := by
  have h (a : ZMod p) (b : ZMod (p^2)) : s.inc (a * s.proj b) = s.inc a * b := by
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b,hq,← Nat.cast_mul,hi,hi,
      ← Nat.mul_assoc,Nat.cast_mul (p * _)]
  refine ⟨?_,h,fun a b => by rw [mul_comm,h,mul_comm]⟩
  intro a b
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b,← Nat.cast_mul,hq,hq,hq,Nat.cast_mul]

private lemma beta_lift
    {s : BocksteinSpec.Sequence (ZMod p) (ZMod (p^2)) (ZMod p)}
    (hf : BocksteinSpec.Formula s (Chains.integralChains X) n ((n+1 : ℕ) : ℤ) (B X n))
    (a : (RC X (ZMod p)).cycles (n : ℤ)) :
    ∃ (L : Co X.space n (ZMod (p^2))) (z : (RC X (ZMod p)).cycles ((n+1 : ℕ) : ℤ)),
      pull X.inclusion L = 0 ∧ s.proj.comp L = rVal X _ n a ∧
      s.inc.comp (rVal X _ (n+1) z) = ProductSpec.d L ∧
      B X n (rClass X _ n a) = rClass X _ (n+1) z := by
  obtain ⟨l,hl⟩ := (hf a).1
  obtain ⟨b,⟨hb,eb⟩,_⟩ := (hf a).2 l hl
  exact ⟨relVal X _ n l,b,OrdinaryProducts.rel_restrict X (n := n) l,
    congrArg (fun f => LinearMap.comp f (relCoord X n)) hl,
    (congrArg (fun f => LinearMap.comp f (relCoord X (n+1))) hb).trans
      (OrdinaryProducts.rel_d X (A := ZMod (p^2)) (n := n) l),eb⟩

private lemma beta_compute
    {s : BocksteinSpec.Sequence (ZMod p) (ZMod (p^2)) (ZMod p)}
    (hf : BocksteinSpec.Formula s (Chains.integralChains X) n ((n+1 : ℕ) : ℤ) (B X n))
    (a : (RC X (ZMod p)).cycles (n : ℤ))
    (b : (RC X (ZMod p)).cycles ((n+1 : ℕ) : ℤ)) (L : Co X.space n (ZMod (p^2)))
    (hr : pull X.inclusion L = 0) (hl : s.proj.comp L = rVal X _ n a)
    (hd : s.inc.comp (rVal X _ (n+1) b) = ProductSpec.d L) :
    B X n (rClass X _ n a) = rClass X _ (n+1) b := by
  obtain ⟨l,rfl⟩ := raw_relative L hr
  apply Bockstein.computes hf a b l
  · apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (RelativeLaws.coordinates X n).1 x
    exact DFunLike.congr_fun hl y
  · rw [← OrdinaryProducts.rel_d] at hd
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (RelativeLaws.coordinates X (n+1)).1 x
    exact DFunLike.congr_fun hd y

/-- The signed product rule for any operation satisfying the specified
connecting formula, on the original relative singular groups. -/
theorem beta_cup [NeZero p] (hB : IsBeta B) {c : Cups p X} (hc : IsCup c)
    (x : Coh p X m) (y : Coh p X n) :
    B X (m+n) (c m n x y) =
      regrade (by omega) (c (m+1) n (B X m x) y) +
        (-1 : ℤ)^m • regrade (by omega) (c m (n+1) x (B X n y)) := by
  obtain ⟨s,hi,hq,hf⟩ := hB
  obtain ⟨h₀,h₁,h₂⟩ := sequence_mul s hi hq
  obtain ⟨a,rfl⟩ := RelativeLaws.reps X (ZMod p) m x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps X (ZMod p) n y
  obtain ⟨L,u,hl,pl,dl,eu⟩ := beta_lift (B := B) (hf X m) a
  obtain ⟨M,v,hm,pm,dm,ev⟩ := beta_lift (B := B) (hf X n) b
  obtain ⟨z,hz,ez⟩ := hc m n a b
  obtain ⟨w,hw,ew⟩ := cup_cycle_cast hc (show m+1+n=m+n+1 by omega) u b
  obtain ⟨t,ht,et⟩ := cup_cycle_cast hc (show m+(n+1)=m+n+1 by omega) a v
  rw [← ez,eu,ev,← ew,← et,← map_zsmul,← map_add]
  apply beta_compute (B := B) (hf X (m+n)) z _ (cup (LinearMap.mul ℤ (ZMod (p^2))) rfl L M)
  · rw [RelativeLaws.cup_pull,hl,hm]
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (P202Specs.SingularChains.Chains ℤ X.sub (m+n))).ext
    intro σ
    simp [RelativeLaws.cup_single]
  · rw [cup_coeff s.proj s.proj s.proj _ (LinearMap.mul ℤ (ZMod p)) h₀,pl,pm,hz]
  · rw [map_add,map_zsmul,hw,ht,LinearMap.comp_add,LinearMap.comp_smul,
      OrdinaryProducts.cupLeibniz,← dl,← dm,← pm,← pl]
    congr 1
    · apply (Finsupp.basisSingleOne : Module.Basis _ ℤ
        (P202Specs.SingularChains.Chains ℤ X.space (m+n+1))).ext
      intro σ
      simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply,
        RelativeLaws.cup_single]
      exact h₁ _ _
    · congr 1
      apply (Finsupp.basisSingleOne : Module.Basis _ ℤ
        (P202Specs.SingularChains.Chains ℤ X.space (m+n+1))).ext
      intro σ
      simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply,
        RelativeLaws.cup_single]
      exact h₂ _ _

section Integral
open BocksteinSpec
private abbrev redInt (p : ℕ) := (Int.castRingHom (ZMod p)).toAddMonoidHom.toIntLinearMap

private def intSeq (p : ℕ) [NeZero p] : Sequence ℤ ℤ (ZMod p) where
  inc := LinearMap.mul ℤ ℤ p
  proj := redInt p
  inj := fun _ _ h => mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast NeZero.ne p) h
  surj := ZMod.intCast_surjective
  exactness := by
    ext a
    change (∃ z : ℤ, (p : ℤ)*z=a) ↔ (a : ZMod p) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun z => eq_comm

private lemma integral_coeff [NeZero p]
    (s : Sequence (ZMod p) (ZMod (p^2)) (ZMod p))
    (hi : ∀ a : ℕ, s.inc a = ↑(p*a)) (hq : ∀ a : ℕ, s.proj a = ↑a) :
    s.inc.comp (redInt p) = (redInt (p^2)).comp (intSeq p).inc ∧
    s.proj.comp (redInt (p^2)) = (intSeq p).proj := by
  constructor
  · apply LinearMap.ext
    intro a
    rw [show a = a • (1 : ℤ) by simp,map_zsmul,map_zsmul]
    congr 1
    simpa [intSeq,redInt] using hi 1
  · apply LinearMap.ext
    intro a
    rw [show a = a • (1 : ℤ) by simp,map_zsmul,map_zsmul]
    congr 1
    simpa [intSeq,redInt] using hq 1

private lemma beta_square_chain [NeZero p]
    {K : OrdinarySpec.Ch.{0}} [∀ n, CategoryTheory.Projective (K.X n)] {i j k : ℤ}
    {s : Sequence (ZMod p) (ZMod (p^2)) (ZMod p)}
    (hi : ∀ a : ℕ, s.inc a = ↑(p*a)) (hq : ∀ a : ℕ, s.proj a = ↑a)
    {δ : Op K (ZMod p) (ZMod p) i j} {ε : Op K (ZMod p) (ZMod p) j k}
    (hd : Formula s K i j δ) (he : Formula s K j k ε) (x : H K (ZMod p) i) :
    ε (δ x) = 0 := by
  obtain ⟨ei,eq⟩ := integral_coeff s hi hq
  obtain ⟨a,rfl⟩ := Bockstein.reps K (ZMod p) i x
  obtain ⟨l,hl⟩ := Module.projective_lifting_property (intSeq p).proj (valZ K _ i a) (intSeq p).surj
  obtain ⟨u,hu⟩ := Bockstein.preimage (intSeq p) (j := j) a l hl
  obtain ⟨b,hb⟩ := Bockstein.makeZ (K := K) (j := j) ((redInt p).comp (valZ K _ j u))
    (by rw [LinearMap.comp_assoc,Bockstein.closed,LinearMap.comp_zero])
  have h₁ := Bockstein.computes hd a b ((redInt (p^2)).comp l)
    (by rw [← LinearMap.comp_assoc,eq,hl])
    (by rw [hb,← LinearMap.comp_assoc,ei,LinearMap.comp_assoc,hu,LinearMap.comp_assoc])
  rw [h₁,Bockstein.computes he b 0 ((redInt (p^2)).comp (valZ K _ j u))
    (by rw [← LinearMap.comp_assoc,eq,hb]; rfl) (by
      rw [LinearMap.comp_assoc,Bockstein.closed,LinearMap.comp_zero]
      unfold valZ
      rw [map_zero,LinearMap.comp_zero]),map_zero]

theorem beta_square [NeZero p] (hB : IsBeta B) (x : Coh p X n) :
    B X (n+1) (B X n x) = 0 := by
  obtain ⟨s,hi,hq,hf⟩ := hB
  let (j : ℤ) := P202.RelativeCupProduct.ordinary_relative_projective ℤ X j
  exact beta_square_chain hi hq (hf X n) (hf X (n+1)) x
end Integral

section Detection
variable {c : Cups p X} {v : Coh p X 1}

private lemma right_cast {l j : ℕ} (h : n=k) (e : m+n=l) (g : l=j) (f : m+k=j)
    (c : Cups p X) (x : Coh p X m) (y : Coh p X n) :
    regrade g (regrade e (c m n x y)) = regrade f (c m k x (regrade h y)) := by
  subst k l j
  rfl

private lemma rg_zero (e : m=n) : regrade e (0 : Coh p X m) = 0 := by subst n; rfl

lemma power_right (hP : Laws P) (hc : IsCup c) (i : ℕ)
    (x : Coh p X m) (y : Coh p X n) (hy : ∀ b : ℕ, 0 < b → P X b n y = 0)
    (e : deg p i (m+n) = k) :
    regrade e (P X i (m+n) (c m n x y)) =
      regrade (by unfold deg at *; omega) (c _ n (P X i m x) y) := by
  obtain ⟨c',hc',-,cart⟩ := hP.2.2.2.2.2.1 X
  have hh := OddPower.cup_unique hc' hc
  subst c'
  rw [cart,Finset.sum_eq_single_of_mem (i,0)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero i))]
  · rw [dite_eq_left (show (i,0).1+(i,0).2=i from rfl),
      right_cast (show deg p 0 n=n by simp [deg]) _ _ (show deg p i m+n=k by
        unfold deg at e ⊢; omega) c,hP.2.1]
  · rintro ⟨a,b⟩ hab hne
    have h : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hb : 0 < b := by
      by_contra he
      exact hne (Prod.ext (show a=i by omega) (show b=0 by omega))
    dsimp only
    rw [dite_eq_left h,hy b hb,map_zero,rg_zero]

/-- Two coefficients in the product test using a class in degree one.
The second coefficient is unrestricted until an operation hits the top. -/
def Mixed (c : Cups p X) (B : Beta p) (v : Coh p X 1)
    (x : Coh p X m) (y : Coh p X n) : Prop :=
  ∃ (k : ℕ) (e : m=k+1) (f : n=k+2) (z : Coh p X k),
    regrade f y = c _ 1 (regrade e x) v + c k 2 z (B X 1 v)

lemma Mixed.cast {x : Coh p X m} {y : Coh p X n} (h : Mixed c B v x y)
    {l : ℕ} (a : m=k) (b : n=l) : Mixed c B v (regrade a x) (regrade b y) := by
  subst k l
  exact h

lemma Mixed.beta [NeZero p] (hB : IsBeta B) (hc : IsCup c) (hv : B X 2 (B X 1 v) = 0)
    {x : Coh p X m} {y : Coh p X n} (h : Mixed c B v x y) :
    Mixed c B v (B X m x) (B X n y) := by
  obtain ⟨j,rfl,rfl,z,hz⟩ := h
  change y = c (j+1) 1 x v + c j 2 z (B X 1 v) at hz
  refine ⟨j+1,rfl,rfl,(-1 : ℤ)^(j+1) • x + B X j z,?_⟩
  erw [hz,map_add,beta_cup hB hc x v,beta_cup hB hc z _,hv,map_zero,rg_zero]
  have h0 : (-1 : ℤ)^j • (0 : Coh p X (j+3)) = 0 :=
    (map_zsmul (0 : ℤ →ₗ[ℤ] Coh p X (j+3)) ((-1 : ℤ)^j) 0).symm
  erw [h0,add_zero]
  simp only [regrade,map_add,LinearMap.add_apply,add_assoc]
  rw [map_zsmul]
  rfl

private lemma rg_add (e : m=n) (a b : Coh p X m) :
    regrade e (a+b) = regrade e a + regrade e b := by subst n; rfl

private lemma left_cast (e : m=k) (c : Cups p X) (x : Coh p X m) (y : Coh p X n) :
    regrade (congrArg (· + n) e) (c m n x y) = c k n (regrade e x) y := by subst k; rfl

lemma Mixed.power (hP : Laws P) (hc : IsCup c)
    (hv : ∀ b : ℕ, 0 < b → P X b 2 (B X 1 v) = 0)
    (i : ℕ) {x : Coh p X m} {y : Coh p X n} (h : Mixed c B v x y) :
    Mixed c B v (P X i m x) (P X i n y) := by
  obtain ⟨j,rfl,rfl,z,hz⟩ := h
  change y = c (j+1) 1 x v + c j 2 z (B X 1 v) at hz
  have ev (b : ℕ) (hb : 0 < b) : P X b 1 v = 0 := by rw [hP.2.2.1 X b 1 (by omega)]; rfl
  have e : deg p i (j+1) = deg p i j+1 := by unfold deg; omega
  refine ⟨deg p i j,e,by unfold deg; omega,P X i j z,?_⟩
  rw [hz,map_add,rg_add,power_right hP hc i x v ev,power_right hP hc i z _ hv,
    left_cast e]
  rfl

/-- At the fiber top index the unknown second coefficient disappears by
instability. This step does not require any bound on earlier letters. -/
lemma Mixed.top (hP : Laws P) (hc : IsCup c)
    (hv : ∀ b : ℕ, 0 < b → P X b 2 (B X 1 v) = 0)
    {i : ℕ} (hi : m=2*i) {x : Coh p X m} {y : Coh p X n} (h : Mixed c B v x y)
    (e : deg p i n = deg p i m + 1) :
    regrade e (P X i n y) = c _ 1 (P X i m x) v := by
  obtain ⟨j,rfl,rfl,z,hz⟩ := h
  change y = c (j+1) 1 x v + c j 2 z (B X 1 v) at hz
  have ev (b : ℕ) (hb : 0 < b) : P X b 1 v = 0 := by rw [hP.2.2.1 X b 1 (by omega)]; rfl
  rw [hz,map_add,rg_add,power_right hP hc i x v ev,power_right hP hc i z _ hv,
    hP.2.2.1 X i j (by omega),LinearMap.zero_apply,map_zero,LinearMap.zero_apply,rg_zero,add_zero]
  rfl

/-- Right-to-left word evaluation on the cohomology of any test pair. -/
def testAct (P : Powers p) (B : Beta p) (hp : p ≠ 2) (x : Coh p X m) :
    (w : Word) → Coh p X (degree p m w)
  | [] => x
  | i::w => if hi : i = 0 then
      regrade (by simp only [degree,weight,shift,ite_eq_right hp,hi,ite_true]; omega)
        (B X _ (testAct P B hp x w))
    else regrade (by simp only [deg,degree,weight,shift,ite_eq_right hp,ite_eq_right hi]; omega)
        (P X i _ (testAct P B hp x w))

lemma mixed_word [NeZero p] (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B) (hc : IsCup c)
    (hv : ∀ b : ℕ, 0 < b → P X b 2 (B X 1 v) = 0)
    (x : Coh p X (m+1)) (w : Word) :
    Mixed c B v (testAct P B hp x w) (testAct P B hp (c _ 1 x v) w) := by
  induction w with
  | nil =>
    refine ⟨m,rfl,rfl,0,?_⟩
    rw [map_zero,LinearMap.zero_apply,add_zero]
    rfl
  | cons i w ih =>
    by_cases hi : i = 0
    · simp only [testAct,dite_eq_left hi]
      exact (ih.beta hB hc (beta_square hB v)).cast _ _
    · simp only [testAct,dite_eq_right hi]
      exact (ih.power hP hc hv i).cast _ _

/-- If the index is the top on the left factor, the leading Bockstein
produces the required second coefficient. The first coefficient can be
discarded by any detector vanishing on products with v. -/
theorem Mixed.secondary [NeZero p] (hP : Laws P) (hB : IsBeta B) (hc : IsCup c)
    (hv : ∀ b : ℕ, 0 < b → P X b 2 (B X 1 v) = 0)
    {i : ℕ} (hi : m=2*i) {x : Coh p X m} {y : Coh p X n} (h : Mixed c B v x y)
    (e : deg p i n = deg p i m + 1) :
    B X _ (regrade e (P X i n y)) =
      c _ 1 (B X _ (P X i m x)) v + c _ 2 (P X i m x) (B X 1 v) := by
  have he : Even (deg p i m) := by
    refine ⟨i + i*(p-1),?_⟩
    unfold deg
    rw [hi]
    ring
  rw [h.top hP hc hv hi e,beta_cup hB hc,he.neg_one_pow]
  exact congrArg (_ + ·) (one_smul ℤ (c _ 2 (P X i m x) (B X 1 v)))

lemma testAct_pull (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B)
    (f : X ⟶ space p n) (x : Group p n n) (w : Word) :
    testAct P B hp (hPull f (ZMod p) n x) w =
      hPull f (ZMod p) _ (act (powers P B n hp) x w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases hi : i = 0
    · subst i
      rw [testAct,dite_eq_left rfl,ih,(betaBoundary_of_formula hB).1,eval_zero,
        OddPower.pull_grade]
    · rw [testAct,dite_eq_right hi,ih,hP.1,eval_pos hp x w hi,OddPower.pull_grade]

theorem mixed_restriction [NeZero p] (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B)
    (hc : IsCup c)
    (hv : ∀ b : ℕ, 0 < b → P X b 2 (B X 1 v) = 0)
    (f : X ⟶ space p (m+1)) (g : X ⟶ space p (m+2))
    (x : Group p (m+1) (m+1)) (y : Group p (m+2) (m+2))
    (hg : hPull g (ZMod p) _ y = c _ 1 (hPull f (ZMod p) _ x) v) (w : Word) :
    Mixed c B v (hPull f (ZMod p) _ (act (powers P B _ hp) x w))
      (hPull g (ZMod p) _ (act (powers P B _ hp) y w)) := by
  rw [← testAct_pull hp hP hB,← testAct_pull hp hP hB,hg]
  exact mixed_word hp hP hB hc hv _ w


private lemma rg_twice (a : m=n) (b : n=k) (x : Coh p X m) :
    regrade b (regrade a x) = regrade (a.trans b) x := by subst k n; rfl

private lemma rg_beta (B : Beta p) (a : m=n) (x : Coh p X m) :
    B X n (regrade a x) = regrade (congrArg (· + 1) a) (B X m x) := by subst n; rfl

/-- A single top step on the fiber computes both universal restrictions
in the product test. The second identity handles the secondary generator.
The common degree k can be specified independently of the word. -/
theorem top_restrictions [NeZero p] (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B)
    (hc : IsCup c) (hv : ∀ b : ℕ, 0 < b → P X b 2 (B X 1 v) = 0)
    (hn : 0 < n) (f : X ⟶ space p n) (g : X ⟶ space p (n+1))
    (x : Group p n n) (y : Group p (n+1) (n+1))
    (hg : hPull g (ZMod p) _ y = c _ 1 (hPull f (ZMod p) _ x) v)
    (w : Word) (i : ℕ) (hi : i ≠ 0) (ht : degree p n w = 2*i)
    (e : degree p n (i::w) = k) :
    let z := regrade e (hPull f (ZMod p) _ (act (powers P B n hp) x (i::w)))
    regrade (show degree p (n+1) (i::w) = k+1 by unfold degree at *; omega)
      (hPull g (ZMod p) _ (act (powers P B _ hp) y (i::w))) = c _ 1 z v ∧
    regrade (show degree p (n+1) (0::i::w) = k+2 by
      simp only [degree,weight,shift,ite_eq_right hp,ite_true] at e ⊢
      omega)
      (hPull g (ZMod p) _ (act (powers P B _ hp) y (0::i::w))) =
        c _ 1 (B X k z) v + c _ 2 z (B X 1 v) := by
  obtain _|m := n
  · omega
  have h := mixed_restriction hp hP hB hc hv f g x y hg w
  have r : deg p i (degree p (m+2) w) = deg p i (degree p (m+1) w) + 1 := by
    unfold deg degree
    omega
  have a : deg p i (degree p (m+1) w) = k := by
    simp only [degree,weight,shift,ite_eq_right hp,ite_eq_right hi] at e
    unfold deg degree
    omega
  dsimp only
  rw [eval_zero,eval_pos hp x w hi,eval_pos hp y w hi]
  simp only [OddPower.pull_grade,← hP.1,← (betaBoundary_of_formula hB).1,
    rg_beta,rg_twice]
  generalize hx : P X i _ (hPull f (ZMod p) _ (act (powers P B _ hp) x w)) = u
  have h₁ := h.top hP hc hv ht r
  have h₂ := h.secondary hP hB hc hv ht r
  rw [rg_beta] at h₂
  rw [hx] at h₁ h₂
  subst a
  exact ⟨h₁,h₂⟩

end Detection
end IndexGeometry.TOP05.UniversalOddIndependence

namespace IndexGeometry.TOP05.UniversalOddIndependence
open UniversalHomologySpec
variable {p n d : ℕ}

/-- Coefficient of w^k ⊗ b in the multiplicative coproduct with primitive letters.
Each right choice passes the k outstanding left factors. -/
def splitCoeff (p n : ℕ) (w : Word) : List Word → ℕ → List Word → ZMod p
  | [], k, b => if k = 0 ∧ b = [] then 1 else 0
  | u :: l, k, b =>
    (if u = w ∧ 0 < k then splitCoeff p n w l (k-1) b else 0) +
    (if b = u :: b.tail then (-1)^(degree p n u * (k * degree p n w)) *
       splitCoeff p n w l k b.tail else 0)

lemma split_perm {w : Word} {l b : List Word} {k : ℕ}
    (h : splitCoeff p n w l k b ≠ 0) :
    l.Perm (List.replicate k w ++ b) := by
  induction l generalizing k b with
  | nil =>
    rw [splitCoeff] at h
    split at h
    · next e => simp [e.1,e.2]
    · contradiction
  | cons u l ih =>
    rw [splitCoeff] at h
    by_cases e : u = w ∧ 0 < k ∧ splitCoeff p n w l (k-1) b ≠ 0
    · obtain ⟨rfl,hk,he⟩ := e
      cases k with
      | zero => omega
      | succ k => simpa [List.replicate_succ] using (ih he).cons u
    · have z : (if u = w ∧ 0 < k then splitCoeff p n w l (k-1) b else 0) = 0 := by
        split
        · next a => exact not_ne_iff.mp fun r => e ⟨a.1,a.2,r⟩
        · rfl
      rw [z,zero_add] at h
      split at h
      · next hb =>
          have he := ih (right_ne_zero_of_mul h)
          exact ((he.cons u).trans List.perm_middle.symm).trans
            (List.Perm.of_eq (congrArg (List.replicate k w ++ ·) hb.symm))
      · contradiction

lemma split_zero (p n : ℕ) (w : Word) (l : List Word) :
    splitCoeff p n w l 0 l = 1 := by
  induction l <;> simp_all [splitCoeff]

lemma split_first (p n : ℕ) (w : Word) (k : ℕ) (b : List Word)
    (hb : b ≠ w :: b.tail) :
    splitCoeff p n w (List.replicate k w ++ b) k b = 1 := by
  induction k with
  | zero => simpa using split_zero p n w b
  | succ k ih => simp [List.replicate_succ,splitCoeff,hb,ih]

lemma split_repeat (p n : ℕ) (w : Word) (hw : Even (degree p n w)) (k j : ℕ) :
    splitCoeff p n w (List.replicate (k+j) w) k (List.replicate j w) =
      ((k+j).choose k : ZMod p) := by
  induction k generalizing j with
  | zero => simp [split_zero]
  | succ k ih =>
    induction j with
    | zero => simpa using split_first p n w (k+1) [] (by simp)
    | succ j hj =>
      have s : (-1 : ZMod p) ^ (degree p n w * ((k+1)*degree p n w)) = 1 :=
        (hw.mul_right _).neg_one_pow
      rw [Nat.add_succ,List.replicate_succ,List.replicate_succ,splitCoeff]
      simp only [List.tail_cons, true_and, Nat.succ_pos, ite_true, Nat.add_sub_cancel,s,one_mul]
      rw [hj,show k+1+j = k+(j+1) by omega, ← List.replicate_succ, ih,Nat.choose_succ_succ,Nat.cast_add]

def IsBlock (p : ℕ) (l : List Word) : Prop :=
  ∃ (w : Word) (k : ℕ), l = List.replicate (p^k) w

lemma firstRun (w : Word) (l : List Word) :
    ∃ (k : ℕ) (b : List Word), w :: l = List.replicate (k+1) w ++ b ∧ b ≠ w :: b.tail := by
  induction l with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons u l ih =>
    by_cases h : u = w
    · subst u
      obtain ⟨k,b,e,hb⟩ := ih
      exact ⟨k+1,b,by rw [List.replicate_succ,List.cons_append,e],hb⟩
    · exact ⟨0,u::l,rfl,by simp [h]⟩

theorem nonblock_split [Fact p.Prime] (hp : p ≠ 2) (i : Monomial p n d)
    (hi : ¬ IsBlock p i.val) :
    ∃ (w : Word) (k : ℕ) (b : List Word), 0 < k ∧ b ≠ [] ∧
      i.val = List.replicate k w ++ b ∧ splitCoeff p n w i.val k b ≠ 0 := by
  obtain ⟨l,hl,_,ho,_⟩ := i
  change ¬ IsBlock p l at hi
  change ∃ w k b, 0 < k ∧ b ≠ [] ∧ l = List.replicate k w ++ b ∧
    splitCoeff p n w l k b ≠ 0
  obtain _|⟨w,l⟩ := l
  · contradiction
  obtain ⟨r,b,e,hb⟩ := firstRun w l
  rw [e] at hi ho ⊢
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  by_cases h : b = []
  · subst b
    rw [List.append_nil] at hi ho ⊢
    have he : Even (degree p n w) := by
      rcases List.pairwise_replicate.mp ho with hr|hr
      · exact (hi ⟨w,0,by rw [pow_zero,show r+1=1 by omega]⟩).elim
      exact ((hr.resolve_left (lt_irrefl w)).2.resolve_left hp)
    have hex : ∃ k ∈ Finset.Icc 1 r, ¬ (r+1).choose k ≡ 0 [MOD p] := by
      by_contra! hall
      have eq := Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
        (p := p) (Nat.succ_pos r) (by simpa using hall)
      exact hi ⟨w,_,congrArg (List.replicate · w) eq⟩
    obtain ⟨k,hk,hc⟩ := hex
    obtain ⟨hk,hr⟩ := Finset.mem_Icc.mp hk
    have e' : k + (r+1-k) = r+1 := by omega
    refine ⟨w,k,List.replicate (r+1-k) w,hk,?_,?_,?_⟩
    · intro heq
      have := congrArg List.length heq
      simp only [List.length_replicate,List.length_nil] at this
      omega
    · rw [← List.replicate_add,e']
    · have h' := split_repeat p n w he k (r+1-k)
      rw [e'] at h'
      rw [h',Ne,ZMod.natCast_eq_zero_iff,← Nat.modEq_zero_iff_dvd]
      exact hc
  · exact ⟨w,r+1,b,Nat.succ_pos _,h,rfl,by rw [split_first p n w _ _ hb]; exact one_ne_zero⟩

lemma split_unique (i j : Monomial p n d) (w : Word) (k : ℕ) (b : List Word)
    (e : i.val = List.replicate k w ++ b) (h : splitCoeff p n w j.val k b ≠ 0) : j = i := by
  have perm := split_perm h
  rw [← e] at perm
  apply Subtype.ext
  apply perm.eq_of_pairwise _ j.property.2.2.1 i.property.2.2.1
  intro a b _ _ hab hba
  rcases hab with lt|eq
  · exact (hba.resolve_left (not_lt_of_ge lt.le)).1.symm
  · exact eq.1

variable {G : Type} [AddCommGroup G]

lemma coeff_sub [NeZero p] (x : G) (hx : p • x = 0) (a b : ZMod p) :
    (a-b).val • x = a.val • x - b.val • x := by
  apply eq_sub_iff_add_eq.mpr
  rw [← add_smul]
  have h := congrArg (fun t : ZMod p => t.val) (sub_add_cancel a b)
  simp only [ZMod.val_add] at h
  have e := congrArg (fun r : ℕ => r • x) (Nat.mod_add_div ((a-b).val+b.val) p)
  simp only [add_smul,mul_smul] at e
  rw [h,smul_comm p,hx,smul_zero,add_zero] at e
  rw [add_smul]
  exact e.symm

/-- It suffices to detect the blocks jointly and realize the proper
two-factor coefficients by additive maps on cohomology. -/
theorem independent_of_splits [Fact p.Prime] (hp : p ≠ 2) (v : Monomial p n d → G)
    (ht : ∀ i, p • v i = 0)
    (hs : ∀ (w : Word) (k : ℕ) (b : List Word), 0 < k → b ≠ [] →
      ∃ f : G →+ ZMod p, ∀ j, f (v j) = splitCoeff p n w j.val k b)
    (hb : Function.Injective
      (fun a : {i : Monomial p n d // IsBlock p i.val} →₀ ZMod p =>
        a.sum fun i r => r.val • v i.val)) :
    Function.Injective (fun a : Monomial p n d →₀ ZMod p =>
      a.sum fun i r => r.val • v i) := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  intro a b h
  let t := a - b
  have z : (t.sum fun i r => r.val • v i) = 0 := by
    unfold t
    rw [Finsupp.sum_sub_index (fun i => coeff_sub (v i) (ht i))]
    exact sub_eq_zero.mpr h
  have supp (i : Monomial p n d) (hi : i ∈ t.support) : IsBlock p i.val := by
    by_contra hne
    obtain ⟨w,k,l,hk,hl,e,hn⟩ := nonblock_split hp i hne
    obtain ⟨f,hf⟩ := hs w k l hk hl
    have hz := congrArg f z
    rw [map_zero] at hz
    simp only [Finsupp.sum,map_sum,map_nsmul,hf,nsmul_eq_mul,ZMod.natCast_zmod_val] at hz
    rw [Finset.sum_eq_single_of_mem i hi] at hz
    · exact (mul_ne_zero (Finsupp.mem_support_iff.mp hi) hn) hz
    · intro j _ hji
      rw [not_ne_iff.mp (fun r => hji (split_unique i j w k l e r)),mul_zero]
  have ht' : t.subtypeDomain (fun i => IsBlock p i.val) = 0 := by
    apply hb
    change (_ : G) = Finsupp.sum (0 : {i : Monomial p n d // IsBlock p i.val} →₀ ZMod p) _
    rw [Finsupp.sum_zero_index]
    exact (Finsupp.sum_subtypeDomain_index (h := fun i (r : ZMod p) => r.val • v i) supp).trans z
  apply sub_eq_zero.mp
  ext i
  change t i = 0
  by_contra hne
  exact hne (Finsupp.ext_iff.mp ht' ⟨i,supp i (Finsupp.mem_support_iff.mpr hne)⟩)

end IndexGeometry.TOP05.UniversalOddIndependence

namespace IndexGeometry.TOP05.UniversalOddIndependence
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n j : ℕ} {ι : Family.{0}} {P : Powers.{0} p} {B : Beta.{0} p}

theorem singles_independent (hp : 2 < p) (hn : 0 < n) (hr : Represents ι)
    (hP : Laws P) (hB : IsBeta B)
    (hu : Free (powers P B n (by omega)) (ι (ZMod p) n))
    (hd : n+1+j < p*n+2) (c : Cups p (space p (n+1)))
    {I : Type} (s : I ↪ Monomial p (n+1) (n+1+j))
    (hs : ∀ i, ∃ w, (s i).val = [w]) :
    let v := monomialValue c (powers P B (n+1) (by omega)) (ι (ZMod p) (n+1)) (d := n+1+j)
    Function.Injective (fun a : I →₀ ZMod p => a.sum fun i r => r.val • v (s i)) := by
  intro v
  have liftWord (i : I) : ∃ u : Primary p n j, (s i).val = [(onBase hp hn u).val] := by
    obtain ⟨w,hw⟩ := hs i
    have e := (s i).property.2.2.2
    rw [hw] at e
    have a := (s i).property.2.1 w (by simp [hw])
    have ew : weight p w = j := by simpa [total,degree] using e
    obtain ⟨u,eu⟩ := primary_cover hp hn ⟨w,a.1,ew⟩ a.2 hd
    exact ⟨u,by rw [eu]; exact hw⟩
  choose f hf using liftWord
  let g : I ↪ Primary p n j := ⟨f, fun a b h => s.injective
    (Subtype.ext (by rw [hf a,hf b,h]))⟩
  let t := stableValue (d := j) (powers P B (n+1) (by omega)) (ι (ZMod p) (n+1))
  have hv (i : I) : v (s i) = t (onBase hp hn (g i)) := by
    have aux (m : Monomial p (n+1) (n+1+j)) (w : StableWord p j) (e : m.val = [w.val]) :
        v m = t w := by
      obtain ⟨l,hl⟩ := m
      change l = [w.val] at e
      subst l
      unfold v t monomialValue stableValue
      simp only [UniversalHomologySpec.product,grade_comp]
    exact aux _ _ (hf i)
  intro a b hab
  apply Finsupp.embDomain_injective g
  apply primary_independent hp hn hr hP hB hu j
  simp only [Finsupp.sum_embDomain]
  simp only [hv] at hab
  exact hab

lemma shift_gt (hp : 2 < p) (i : ℕ) : 2*i < shift p i := by
  rw [shift,ite_eq_right (by omega : p ≠ 2)]
  split
  · omega
  · have := Nat.mul_le_mul_left (2*i) (show 2 ≤ p-1 by omega)
    omega

lemma zero_weight (hp : 2 < p) {w : Word} (h : weight p w = 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons i w => rw [weight] at h; have := shift_gt hp i; omega

/-- At the first degree beyond the counit range an odd fundamental class
excludes the only possible length-two monomial. -/
theorem first_even_step (hp : 2 < p) (hn : 0 < n) (he : Even n) (hr : Represents ι)
    (hP : Laws P) (hB : IsBeta B)
    (hu : Free (powers P B n (by omega)) (ι (ZMod p) n))
    (c : Cups p (space p (n+1))) :
    let v := monomialValue c (powers P B (n+1) (by omega)) (ι (ZMod p) (n+1))
      (d := n+1+(n+1))
    Function.Injective (fun a : Monomial p (n+1) (n+1+(n+1)) →₀ ZMod p =>
      a.sum fun i r => r.val • v i) := by
  have hd : n+1+(n+1) < p*n+2 := by
    have := Nat.mul_le_mul_right n (show 3 ≤ p by omega)
    omega
  refine singles_independent hp hn hr hP hB hu hd c (Function.Embedding.refl _) ?_
  rintro ⟨l,hl,_,ho,hd'⟩
  change ∃ w, l = [w]
  match l with
  | [] => contradiction
  | [w] => exact ⟨w,rfl⟩
  | u::v::l =>
    simp only [total,List.map_cons,List.sum_cons,degree] at hd'
    have hu' := zero_weight hp (w := u) (by omega)
    have hv' := zero_weight hp (w := v) (by omega)
    subst u v
    have hh := (List.pairwise_cons.mp ho).1 [] (by simp)
    have h : Even (n+1) := by
      simpa [ordered,degree,weight,show p ≠ 2 by omega] using hh
    obtain ⟨a,ha⟩ := he
    obtain ⟨b,hb⟩ := h
    omega

lemma block_covered (hp : 2 < p) (i : Monomial p n (n+j)) (hi : IsBlock p i.val) :
    ∃ u : Primary p n j, onFiber hp u = i := by
  obtain ⟨w,k,e⟩ := hi
  have hw := i.property.2.1 w (by
    rw [e]
    exact List.mem_replicate.mpr ⟨pow_ne_zero _ (by omega : p ≠ 0),rfl⟩)
  have ho := i.property.2.2.1
  have hd := i.property.2.2.2
  rw [e] at ho
  rw [e,total,List.map_replicate,List.sum_replicate,smul_eq_mul] at hd
  have h : k = 0 ∨ Even (degree p n w) := by
    rcases List.pairwise_replicate.mp ho with h|h
    · left
      by_contra hk
      have : p^0 < p^k := pow_right_strictMono₀ (by omega : 1 < p) (show 0 < k by omega)
      rw [pow_zero] at this
      omega
    · exact Or.inr ((h.resolve_left (lt_irrefl w)).2.resolve_left (by omega))
  exact ⟨⟨(⟨w,hw⟩,k),h,hd⟩,Subtype.ext e.symm⟩

lemma coeff_torsion {d : ℕ} (x : Group p n d) : p • x = 0 := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps _ _ d x
  rw [← map_nsmul]
  have e : p • a = 0 := by
    apply OddEvaluation.val_inj
    rw [map_nsmul,map_zero]
    ext t
    simp [nsmul_eq_mul]
  rw [e,map_zero]

/-- Repetitions by prime powers can be tested jointly by single operations
at the same level, allowing equality in the instability bound. -/
theorem reduction (hp : 2 < p) [Fact p.Prime] (hn : 0 < n)
    (hP : Laws P) (B : Beta.{0} p) {c : Cups p (space p n)} (hc : IsCup c)
    (x : Group p n n) :
    let A := powers P B n (by omega)
    let v := monomialValue (d := n+j) c A x
    (∀ (w : Word) (k : ℕ) (b : List Word), 0 < k → b ≠ [] →
      ∃ f : Group p n (n+j) →+ ZMod p,
        ∀ i : Monomial p n (n+j), f (v i) = splitCoeff p n w i.val k b) →
    Function.Injective (fun a : Primary p n j →₀ ZMod p =>
      a.sum fun i r => r.val • stableValue A x (onBase hp hn i)) →
    Function.Injective (fun a : Monomial p n (n+j) →₀ ZMod p =>
      a.sum fun i r => r.val • v i) := by
  intro A v hs ht
  apply independent_of_splits (by omega : p ≠ 2) v (fun _ => coeff_torsion _) hs
  let I := {i : Monomial p n (n+j) // IsBlock p i.val}
  choose f hf using (fun i : I => block_covered hp i.val i.property)
  let g : I ↪ Primary p n j := ⟨f,fun a b e => Subtype.ext (by rw [← hf a,← hf b,e])⟩
  have hv (i : I) : stableValue A x (onBase hp hn (g i)) = v i.val := by
    exact (primary_eval hp hn hc hP B x (g i)).trans (congrArg v (hf i))
  intro a b e
  apply Finsupp.embDomain_injective g
  apply ht
  simp only [Finsupp.sum_embDomain]
  simp only [hv]
  exact e

/-- Total exponent of degree-two polynomial factors in a minimal test.
A leading Bockstein consumes one new degree-one factor. -/
def load (p : ℕ) : Word → ℕ
  | [] => 0
  | i :: w => if i = 0 then load p w + 1 else p*i

/-- Input degree of the minimal test. Before applying P^i, introduce
enough new polynomial factors to make the power a top power. -/
def cost (p : ℕ) : Word → ℕ
  | [] => 0
  | i :: w => if i = 0 then cost p w + 1 else cost p w + 2*(i-load p w)

lemma load_le {i : ℕ} {w : Word} (hi : i ≠ 0) (ha : admissible p (i::w)) :
    load p w ≤ i := by
  rw [admissible,ite_eq_right hi] at ha
  cases w with
  | nil => simp [load]
  | cons j t =>
    by_cases hj : j = 0
    · subst j
      rw [follows,ite_eq_left rfl] at ha
      rw [load,ite_eq_left rfl]
      cases t with
      | nil => simpa [load] using ha.1
      | cons k u =>
        have hk := ha.2
        rw [admissible,ite_eq_left rfl,List.headD_cons] at hk
        rw [load,ite_eq_right hk.1.2]
        exact ha.1
    · rw [load,ite_eq_right hj]
      rw [follows,ite_eq_right hj] at ha
      exact ha.1

lemma cost_weight (hp : 2 < p) {w : Word} (ha : admissible p w) :
    cost p w + weight p w = 2 * load p w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    specialize ih ha.2
    rw [cost,weight,shift,ite_eq_right (by omega : p ≠ 2),load]
    by_cases hi : i = 0
    · simp only [hi,ite_true]
      omega
    · simp only [ite_eq_right hi]
      have := load_le hi ha
      have h : 2*i*(p-1) + 2*i = 2*(p*i) := by
        rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ p),
          Nat.mul_assoc,Nat.mul_comm i]
      omega

lemma cost_strict (hp : 2 < p) (hn : 0 < n) {w : Word}
    (ha : admissible p w) (hs : strict p n w) : cost p w ≤ n := by
  have aux (i : ℕ) (t : Word) (hi : i ≠ 0) (a : admissible p (i::t))
      (s : strict p n (i::t)) : cost p (i::t) < n := by
    have h := cost_weight hp a.2
    have := load_le hi a
    rw [strict,ite_eq_right (by omega : p ≠ 2)] at s
    rw [cost,ite_eq_right hi]
    omega
  cases w with
  | nil => simp [cost]
  | cons i t =>
    by_cases hi : i = 0
    · subst i
      rw [cost,ite_eq_left rfl]
      cases t with
      | nil => exact hn
      | cons j u =>
        rw [admissible,ite_eq_left rfl,List.headD_cons] at ha
        exact aux _ _ ha.1.2 ha.2 hs.2
    · exact (aux _ _ hi ha hs).le

lemma cost_tower (hp : 2 < p) (hn : 0 < n) (w : EvenGen p n) (k : ℕ) :
    cost p (tower p n w.val.val (k+1)) = n := by
  have h := tower_info hp hn w k
  let t := tower p n w.val.val k
  let i := degree p n t / 2
  have he : 2*i = degree p n t := Nat.two_mul_div_two_of_even h.2.2.1
  have hi : i ≠ 0 := by unfold degree at he; omega
  have ha : admissible p (i :: t) := (tower_info hp hn w (k+1)).1
  have h₁ := load_le hi ha
  have h₂ := cost_weight hp ha.2
  change cost p (i::t) = _
  rw [cost,ite_eq_right hi]
  unfold degree at he
  omega

lemma cost_primary (hp : 2 < p) (hn : 0 < n) (u : Primary p n j) :
    cost p (onBase hp hn u).val ≤ n := by
  obtain ⟨⟨w,k⟩,h,_⟩ := u
  change cost p (tower p n w.val k) ≤ n
  change k = 0 ∨ Even (degree p n w.val) at h
  cases k with
  | zero => exact cost_strict hp hn w.property.1 w.property.2
  | succ k => exact (cost_tower hp hn ⟨w,h.resolve_left (Nat.succ_ne_zero _)⟩ k).le

lemma onBase_injective (hp : 2 < p) (hn : 0 < n) :
    Function.Injective (onBase (j := j) hp hn) := by
  rintro ⟨⟨v,a⟩,ha,_⟩ ⟨⟨w,b⟩,hb,_⟩ e
  have h : tower p n v.val a = tower p n w.val b := congrArg Subtype.val e
  change a = 0 ∨ Even (degree p n v.val) at ha
  change b = 0 ∨ Even (degree p n w.val) at hb
  apply Subtype.ext
  cases a <;> cases b
  · exact Prod.ext (Subtype.ext h) rfl
  · exact (tower_not_strict hp hn ⟨w,hb.resolve_left (Nat.succ_ne_zero _)⟩ _
      (by rw [← h]; exact v.property.2)).elim
  · exact (tower_not_strict hp hn ⟨v,ha.resolve_left (Nat.succ_ne_zero _)⟩ _
      (by rw [h]; exact w.property.2)).elim
  · have hu := tower_unique hp hn (v := ⟨v,ha.resolve_left (Nat.succ_ne_zero _)⟩)
      (w := ⟨w,hb.resolve_left (Nat.succ_ne_zero _)⟩) h
    exact Prod.ext (congrArg Subtype.val hu.1) hu.2

/-- Lexicographic comparison for the tests. Bocksteins precede all
positive powers in descending order. -/
def key (w : Word) : List (WithTop ℕ) :=
  w.map fun (i : ℕ) => if i = 0 then ⊤ else (i : WithTop ℕ)

lemma key_injective : Function.Injective key := by
  unfold key
  apply List.map_injective_iff.mpr
  intro i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi,hj]

theorem triangular [Fact p.Prime] {I G : Type} [AddCommGroup G] (v : I → G)
    (ht : ∀ i, p • v i = 0) (w : I → Word) (hw : Function.Injective w)
    (tests : ∀ i, ∃ f : G →+ ZMod p, f (v i) ≠ 0 ∧
      ∀ j, key (w i) < key (w j) → f (v j) = 0) :
    Function.Injective (fun a : I →₀ ZMod p => a.sum fun i r => r.val • v i) := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  intro a b h
  let t := a - b
  have z : (t.sum fun i r => r.val • v i) = 0 := by
    unfold t
    rw [Finsupp.sum_sub_index (fun i => coeff_sub (v i) (ht i))]
    exact sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  change t = 0
  by_contra ht'
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image t.support (key ∘ w)
    (Finsupp.support_nonempty_iff.mpr ht')
  obtain ⟨f,hf,hg⟩ := tests i
  have hz := congrArg f z
  rw [map_zero] at hz
  simp only [Finsupp.sum,map_sum,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val] at hz
  rw [Finset.sum_eq_single_of_mem i hi] at hz
  · exact (mul_ne_zero (Finsupp.mem_support_iff.mp hi) hf) hz
  · intro j hj hji
    have e := lt_of_le_of_ne (hmin j hj) (fun e => hji (hw (key_injective e.symm)))
    rw [hg j e,mul_zero]

/-- Reduction with explicit degree bounds for triangular word tests.
This also covers the case where the leading power is a top power. -/
theorem reduction_tests (hp : 2 < p) [Fact p.Prime] (hn : 0 < n)
    (hP : Laws P) (B : Beta.{0} p) {c : Cups p (space p n)} (hc : IsCup c)
    (x : Group p n n) :
    let A := powers P B n (by omega)
    let v := monomialValue (d := n+j) c A x
    let t := stableValue (d := j) A x
    (∀ (w : Word) (k : ℕ) (b : List Word), 0 < k → b ≠ [] →
      ∃ f : Group p n (n+j) →+ ZMod p,
        ∀ i : Monomial p n (n+j), f (v i) = splitCoeff p n w i.val k b) →
    (∀ w : StableWord p j, cost p w.val ≤ n →
      ∃ f : Group p n (n+j) →+ ZMod p, f (t w) ≠ 0 ∧
        ∀ z : StableWord p j, cost p z.val ≤ n → key w.val < key z.val → f (t z) = 0) →
    Function.Injective (fun a : Monomial p n (n+j) →₀ ZMod p =>
      a.sum fun i r => r.val • v i) := by
  intro A v t hs ht
  apply reduction hp hn hP B hc x hs
  let g := onBase (j := j) hp hn
  refine triangular (fun i => t (g i)) (fun _ => coeff_torsion _)
    (fun i => (g i).val) (fun _ _ e => onBase_injective hp hn (Subtype.ext e)) ?_
  intro i
  obtain ⟨f,hf,hv⟩ := ht (g i) (cost_primary hp hn i)
  exact ⟨f,hf,fun u => hv (g u) (cost_primary hp hn u)⟩
end IndexGeometry.TOP05.UniversalOddIndependence

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddIndependence
open CategoryTheory P202Specs.CupProduct P202Specs.AlexanderWhitney
open scoped TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {p n d : ℕ}
open OddProductTests
attribute [local instance] cupGrading cupAlgebra
variable {X Y : TopCat.{0}} {a b r s : ℕ}

lemma inc_sigma {C : ℕ → Type} [∀ i, AddCommGroup (C i)] (x : C a) (y : C b)
    (h : GradedMonoid.mk a x = GradedMonoid.mk b y) : DirectSum.of C a x = DirectSum.of C b y := by
  exact congrArg (fun t : GradedMonoid C => DirectSum.of C t.1 t.2) h

lemma inc_comm (u : H (ZMod p) X a) (v : H (ZMod p) X b) :
    inc p X a u * inc p X b v = (-1 : ℤ)^(a*b) • (inc p X b v * inc p X a u) := by
  rw [inc_mul,inc_mul,← map_zsmul]
  exact inc_sigma _ _
    (((coRing p).ring X).graded_commutative a b u v)

open UniversalHomologySpec

section Splitting
variable {R : Type} [Ring R] {p n : ℕ}

def wordProd (L : Word → R) (l : List Word) := (l.map L).prod

lemma wordProd_cons (L : Word → R) (u : Word) (l : List Word) :
    wordProd L (u::l) = L u * wordProd L l := by simp [wordProd]

lemma split_eval (L T : Word → R)
    (comm : ∀ u a, T u * wordProd L a =
      (-1 : ℤ)^(degree p n u * total p n a) • (wordProd L a * T u))
    (w : Word) (l : List Word) (k : ℕ) (b : List Word)
    (f : R →+ ZMod p) (c : ZMod p)
    (hf : ∀ a t : List Word, a.Sublist l → t.Sublist l →
      f (wordProd L a * wordProd T t) =
        if a = List.replicate k w ∧ t = b then c else 0) :
    f (wordProd (fun u => L u + T u) l) = c * splitCoeff p n w l k b := by
  induction l generalizing k b f c with
  | nil =>
    have h := hf [] [] (.refl _) (.refl _)
    cases k <;> cases b <;> simpa [wordProd,splitCoeff,List.replicate_succ] using h
  | cons u l ih =>
    let pre (x : R) : R →+ ZMod p := f.comp (AddMonoidHom.mulLeft x)
    have hL : pre (L u) (wordProd (fun v => L v + T v) l) =
        (if u = w ∧ 0 < k then c else 0) * splitCoeff p n w l (k-1) b := by
      apply ih
      intro a t ha ht
      change f (L u * (wordProd L a * wordProd T t)) = _
      rw [← mul_assoc,← wordProd_cons,hf _ _ (ha.cons_cons _) (ht.cons _)]
      cases k <;> simp [List.replicate_succ]
      split_ifs <;> grind
    let sign := (-1 : ZMod p)^(degree p n u * (k * degree p n w))
    have hT : pre (T u) (wordProd (fun v => L v + T v) l) =
        (if b = u :: b.tail then sign * c else 0) * splitCoeff p n w l k b.tail := by
      apply ih
      intro a t ha ht
      change f (T u * (wordProd L a * wordProd T t)) = _
      rw [← mul_assoc,comm,smul_mul_assoc,mul_assoc,← wordProd_cons,map_zsmul,
        hf _ _ (ha.cons _) (ht.cons_cons _),zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
      by_cases h : a = List.replicate k w
      · subst a
        cases b <;> simp [total,List.map_replicate,List.sum_replicate,smul_eq_mul,sign]
        split_ifs <;> grind
      · simp [h]
    rw [wordProd_cons,add_mul,map_add,splitCoeff,mul_add]
    change pre (L u) _ + pre (T u) _ = _
    rw [hL,hT]
    unfold sign
    split_ifs <;> simp [mul_assoc,mul_comm]

end Splitting

lemma wordProd_map (E : Word → Star p X) (f : Y ⟶ X) (l : List Word) :
    wordProd (fun u => (coRing p).pullback f (E u)) l =
      (coRing p).pullback f (wordProd E l) := by
  induction l with
  | nil => simp [wordProd]
  | cons u l ih => rw [wordProd_cons,wordProd_cons,ih,map_mul]

def InGrade (a : ℕ) (v : Star p X) : Prop :=
  ∃ u : H (ZMod p) X a, v = inc p X a u

lemma wordProd_grade {E : Word → Star p X} (hE : ∀ u, InGrade (degree p n u) (E u))
    (l : List Word) : InGrade (total p n l) (wordProd E l) := by
  induction l with
  | nil => exact ⟨GradedMonoid.GOne.one,rfl⟩
  | cons u l ih =>
    obtain ⟨x,hx⟩ := hE u
    obtain ⟨y,hy⟩ := ih
    rw [wordProd_cons,hx,hy,inc_mul]
    exact ⟨_,rfl⟩

def primSum (E : Word → Star p X) (u : Word) : Star p (productSpace X X) :=
  (coRing p).pullback (firstProjection X X) (E u) +
    (coRing p).pullback (secondProjection X X) (E u)

/-- Evaluation of the actual external homology class on a product of
primitive sums. Only the two sublist coordinates need to be specified. -/
lemma probe_split {E : Word → Star p X} (hE : ∀ u, InGrade (degree p n u) (E u))
    (x : Hm p X r) (y : Hm p X s) (w : Word) (l : List Word) (k : ℕ) (t : List Word)
    (hx : ∀ a : List Word, a.Sublist l →
      probe x (wordProd E a) = if a = List.replicate k w then 1 else 0)
    (hy : ∀ b : List Word, b.Sublist l →
      probe y (wordProd E b) = if b = t then 1 else 0) :
    probe (crossCycle x y) (wordProd (primSum E) l) = splitCoeff p n w l k t := by
  let L := fun u => (coRing p).pullback (firstProjection X X) (E u)
  let T := fun u => (coRing p).pullback (secondProjection X X) (E u)
  have h (u : Word) (a : List Word) : T u * wordProd L a =
      (-1 : ℤ)^(degree p n u * total p n a) • (wordProd L a * T u) := by
    unfold T L
    rw [wordProd_map]
    obtain ⟨v,ev⟩ := hE u
    obtain ⟨z,ez⟩ := wordProd_grade hE a
    rw [ev,ez,(coRing p).pullback_homogeneous,(coRing p).pullback_homogeneous]
    exact inc_comm _ _
  refine (split_eval L T h w l k t (probe (crossCycle x y)) 1 ?_).trans (one_mul _)
  intro a b ha hb
  unfold L T
  rw [wordProd_map,wordProd_map]
  have eq : probe (crossCycle x y)
      ((coRing p).pullback (firstProjection X X) (wordProd E a) *
       (coRing p).pullback (secondProjection X X) (wordProd E b)) =
      probe x (wordProd E a) * probe y (wordProd E b) := by
    obtain ⟨u,hu⟩ := wordProd_grade hE a
    obtain ⟨v,hv⟩ := wordProd_grade hE b
    rw [hu,hv,probe_cross]
  rw [eq,hx a ha,hy b hb]
  split_ifs <;> simp only [one_mul,zero_mul,mul_zero] <;> tauto

lemma finite_monomials (hp : 2 < p) (hn : 0 < n) (d : ℕ) :
    Finite (Monomial p n d) := by
  have words : ∀ k : ℕ, {w : Word | weight p w < k}.Finite := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine (((Set.finite_Iic k).image2 List.cons ih).insert []).subset ?_
      rintro (_|⟨i,w⟩) hw
      · exact Or.inl rfl
      change weight p (i::w) < k+1 at hw
      rw [weight] at hw
      have := shift_gt hp i
      exact Or.inr ⟨i,show i ≤ k by omega,w,show weight p w < k by omega,rfl⟩
  have lists : ∀ k : ℕ, {l : List Word | total p n l < k}.Finite := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine (((words (k+1)).image2 List.cons ih).insert []).subset ?_
      rintro (_|⟨w,l⟩) hl
      · exact Or.inl rfl
      change n + weight p w + total p n l < k+1 at hl
      exact Or.inr ⟨w,show weight p w < k+1 by omega,l,show total p n l < k by omega,rfl⟩
  exact (lists (d+1)).subset (by intro l hl; exact Nat.lt_succ_of_le hl.2.2.2.le)

lemma sublist_positive (p : ℕ) (hn : 0 < n) {l : List Word} (hl : l ≠ []) :
    0 < total p n l := by
  cases l with
  | nil => contradiction
  | cons w l => exact Nat.add_pos_left (Nat.add_pos_left hn _) _

variable {G : ℕ → Type} [∀ i, AddCommGroup (G i)]

/-- Realize a coordinate in positive degree by evaluation on a homology
class. The ambient homology can be infinite dimensional. -/
lemma lower_probe [Fact p.Prime] (hp : 2 < p) (hn : 0 < n)
    {E : Word → Star p X} (hE : ∀ u, InGrade (degree p n u) (E u))
    (v : Monomial p n r → G r)
    (e : G r →+ H (ZMod p) X r) (he : Function.Injective e)
    (hev : ∀ i, inc p X r (e (v i)) = wordProd E i.val)
    (hv : Function.Injective (fun a : Monomial p n r →₀ ZMod p =>
      a.sum fun i z => z.val • v i))
    (t : List Word) (hr : total p n t = r) (hr0 : 0 < r) :
    ∃ x : Hm p X r, ∀ l : List Word,
      (∀ w ∈ l, admissible p w ∧ strict p n w) → l.Pairwise (ordered p n) →
      probe x (wordProd E l) = if l = t then 1 else 0 := by
  have : Finite (Monomial p n r) := finite_monomials hp hn r
  let φ := (evalAt p X r).toAddMonoidHom.comp e
  have hφ : Function.Injective φ :=
    (P202.UniversalCoefficients.evaluation_bijective (ZMod p)
      (P202Specs.SingularChains.ordinaryComplex (ZMod p) (ZMod p) X) (r : ℤ)).1.comp he
  obtain ⟨x,hx⟩ := dual_cycle φ hφ v hv (fun i => if i.val = t then 1 else 0)
  refine ⟨x,?_⟩
  intro l hl ho
  by_cases h : total p n l = r
  · have hne : l ≠ [] := by
      rintro rfl
      exact hr0.ne h
    let i : Monomial p n r := ⟨l,hne,hl,ho,h⟩
    rw [show wordProd E l = _ from (hev i).symm,probe_same]
    exact hx i
  · obtain ⟨a,ha⟩ := wordProd_grade hE l
    rw [ha,probe_other _ _ (Ne.symm h),ite_eq_right (by rintro rfl; contradiction)]

/-- Injectivity in the smaller degrees gives all proper coproduct
coordinates, provided the map D pulls letters back to primitive sums. -/
theorem proper_coordinates [Fact p.Prime] (hp : 2 < p) (hn : 0 < n)
    {E : Word → Star p X} (hE : ∀ u, InGrade (degree p n u) (E u))
    (v : ∀ i, Monomial p n i → G i)
    (e : ∀ i, G i →+ H (ZMod p) X i) (he : ∀ i, Function.Injective (e i))
    (hev : ∀ i j, inc p X i (e i (v i j)) = wordProd E j.val)
    (hv : ∀ i, i < d → Function.Injective (fun a : Monomial p n i →₀ ZMod p =>
      a.sum fun j z => z.val • v i j))
    (D : G d →+ Star p (productSpace X X))
    (hD : ∀ i, D (v d i) = wordProd (primSum E) i.val)
    (w : Word) (k : ℕ) (b : List Word) (hk : 0 < k) (hb : b ≠ []) :
    ∃ f : G d →+ ZMod p, ∀ i : Monomial p n d, f (v d i) = splitCoeff p n w i.val k b := by
  let l := List.replicate k w
  by_cases hd : total p n l + total p n b = d
  · have hl0 : 0 < total p n l := sublist_positive p hn (by
      intro h
      have := congrArg List.length h
      simp [l] at this
      omega)
    have hb0 := sublist_positive p hn hb
    obtain ⟨x,hx⟩ := lower_probe (G := G) hp hn hE (v (total p n l)) (e _) (he _)
      (hev _) (hv _ (by omega)) l rfl hl0
    obtain ⟨y,hy⟩ := lower_probe (G := G) hp hn hE (v (total p n b)) (e _) (he _)
      (hev _) (hv _ (by omega)) b rfl hb0
    refine ⟨(probe (crossCycle x y)).comp D,fun i => ?_⟩
    rw [AddMonoidHom.comp_apply,hD]
    apply probe_split hE
    · exact fun a ha => hx a (fun u hu => i.property.2.1 u (ha.subset hu))
        (i.property.2.2.1.sublist ha)
    · exact fun a ha => hy a (fun u hu => i.property.2.1 u (ha.subset hu))
        (i.property.2.2.1.sublist ha)
  · refine ⟨0,fun i => Eq.symm (not_ne_iff.mp fun h => hd ?_)⟩
    have hs := ((split_perm h).map (degree p n)).sum_eq
    rw [List.map_append,List.sum_append] at hs
    exact hs.symm.trans i.property.2.2.2
end IndexGeometry.TOP05.UniversalOddIndependence
namespace IndexGeometry.TOP05.UniversalOddIndependence
open OddProductTests
attribute [local instance] cupGrading cupAlgebra

section ComparisonStar
open OddPowerSpec ProductSpec UniversalHomologySpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {p : ℕ} (e : ScalarSpec.Comparison.{0,0} (ZMod p))
variable {n : ℕ} {A : Action p n} {x : Group p n n}
def letterStar (e : ScalarSpec.Comparison.{0,0} (ZMod p)) (A : Action p n)
    (x : Group p n n) (w : Word) : Star p (space p n).space :=
  toStar e _ _ (act A x w)

lemma letter_grade (w : Word) : InGrade (degree p n w) (letterStar e A x w) :=
  ⟨forgetClass e _ _ (act A x w),rfl⟩

lemma product_star {c : Cups p (space p n)} (hc : IsCup c) (l : List Word) (hl : l ≠ []) :
    toStar e _ _ (UniversalHomologySpec.product c A x l) = wordProd (letterStar e A x) l := by
  induction l with
  | nil => contradiction
  | cons w l ih =>
    rw [wordProd_cons]
    cases l with
    | nil =>
      rw [UniversalHomologySpec.product,toStar_cast]
      simp [wordProd,letterStar]
    | cons u l =>
      rw [UniversalHomologySpec.product]
      erw [toStar_cup e hc (act A x w) (UniversalHomologySpec.product c A x (u::l)),ih (by simp)]
      rfl

lemma monomial_star {c : Cups p (space p n)} (hc : IsCup c) {d : ℕ}
    (i : Monomial p n d) :
    inc p _ d (forgetClass e _ d (monomialValue c A x i)) =
      wordProd (letterStar e A x) i.val := by
  change toStar e _ _ (monomialValue c A x i) = _
  rw [monomialValue,toStar_cast,product_star e hc _ i.property.1]
end ComparisonStar

section Primitive
open JointGeometry.Spectra.Specs CategoryTheory
open P202Specs.AlexanderWhitney
open P202Specs.RelativeSingularChains (Pair)
open ProductSpec OddPowerSpec UniversalHomologySpec EMRepresentSpec SmashSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
variable {p n m : ℕ} {X : Pair.{0}} {ι : Family.{0}}
  {P : Powers.{0} p} {B : Beta.{0} p}

lemma testAct_add (hp : p ≠ 2) (a b : Coh p X m) (w : Word) :
    testAct P B hp (a+b) w = testAct P B hp a w + testAct P B hp b w := by
  have add {i j : ℕ} (h : i=j) (x y : Coh p X i) :
      regrade h (x+y) = regrade h x + regrade h y := by subst j; rfl
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases hi : i = 0
    · simp only [testAct,dite_eq_left hi,ih,map_add,add]
    · simp only [testAct,dite_eq_right hi,ih,map_add,add]

lemma realize_sum (hr : Represents ι) (p n : ℕ) :
    let Z := (K (ZMod p) n).space
    let T := productSpace Z Z
    ∃ (t : resolve T) (g : (⟨resolve T,{t}⟩ : Pair) ⟶ space p n)
        (f₁ f₂ : (⟨resolve T,{t}⟩ : Pair) ⟶ space p n),
      f₁.map = sSetTopAdj.counit.app T ≫ firstProjection Z Z ∧
      f₂.map = sSetTopAdj.counit.app T ≫ secondProjection Z Z ∧
      hPull g (ZMod p) n (ι (ZMod p) n) =
        hPull f₁ (ZMod p) n (ι (ZMod p) n) + hPull f₂ (ZMod p) n (ι (ZMod p) n) := by
  intro Z T
  let z := (K (ZMod p) n).point
  obtain ⟨⟨U,t⟩,hw,h,ht⟩ := cw_resolve T (z,z)
  change U = resolve T at h
  subst U
  change sSetTopAdj.counit.app T t = (z,z) at ht
  let W : BasedSpace := ⟨resolve T,t⟩
  let f₁ : BasedMap W (K (ZMod p) n) :=
    ⟨(sSetTopAdj.counit.app T ≫ firstProjection Z Z).hom,congrArg Prod.fst ht⟩
  let f₂ : BasedMap W (K (ZMod p) n) :=
    ⟨(sSetTopAdj.counit.app T ≫ secondProjection Z Z).hom,congrArg Prod.snd ht⟩
  obtain ⟨e,he,_⟩ := hr (ZMod p) n W hw
  obtain ⟨a,ha⟩ := e.surjective (ev ι f₁ + ev ι f₂)
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective a
  exact ⟨t,pointed g,pointed f₁,pointed f₂,rfl,rfl,(he g).symm.trans ha⟩

lemma toStar_map_product (e : ScalarSpec.Comparison.{0,0} (ZMod p))
    {c : Cups p (space p n)} (hc : IsCup c) (A : Action p n)
    (x : Group p n n) (f : X ⟶ space p n) (d : ℕ) (i : Monomial p n d) :
    toStar e _ d (hPull f (ZMod p) d (monomialValue c A x i)) =
    wordProd (fun u => toStar e _ _ (hPull f (ZMod p) _ (act A x u))) i.val := by
  rw [toStar_pull]
  change (coRing p).pullback f.map (inc p _ d (forgetClass e _ d _)) = _
  rw [monomial_star e hc,← wordProd_map]
  exact congrArg (fun L => wordProd L i.val) (funext fun u => (toStar_pull e f (act A x u)).symm)

lemma pull_factors (e : ScalarSpec.Comparison.{0,0} (ZMod p))
    {T : TopCat.{0}} (f : X ⟶ space p n) (q : X.space ⟶ T) (g : T ⟶ (space p n).space)
    (eq : f.map = q ≫ g) (x : Group p n m) :
    toStar e X m (hPull f (ZMod p) m x) =
      (coRing p).pullback q ((coRing p).pullback g (toStar e _ m x)) := by
  rw [toStar_pull,eq]
  change (coRing p).pullback (q ≫ g) (inc p _ m (forgetClass e _ m x)) =
    (coRing p).pullback q ((coRing p).pullback g (inc p _ m (forgetClass e _ m x)))
  rw [(coRing p).pullback_homogeneous,(coRing p).pullback_homogeneous,
    (coRing p).pullback_homogeneous]
  apply congrArg (inc p X.space m)
  unfold P202Specs.CupProduct.hPullback
  rw [op_comp,Functor.map_comp]
  rfl

/-- Pullback of the universal class along the sum test. The simplicial
unit splits the counit after passage to singular cochains. -/
theorem primitive_map (e : ScalarSpec.Comparison.{0,0} (ZMod p))
    (hr : Represents ι) (hp : p ≠ 2) (n d : ℕ)
    {c : Cups p (space p n)} (hc : IsCup c)
    (hAct : ∀ {U : Pair.{0}} (f : U ⟶ space p n) (x : Group p n n) (w : Word),
      testAct P B hp (hPull f (ZMod p) n x) w =
        hPull f (ZMod p) _ (act (powers P B n hp) x w)) :
    let Z := (space p n).space
    let x := ι (ZMod p) n
    let A := powers P B n hp
    ∃ D : Group p n d →+ Star p (productSpace Z Z),
      ∀ i : Monomial p n d, D (monomialValue c A x i) =
        wordProd (primSum (letterStar e A x)) i.val := by
  intro Z x A
  let T := productSpace Z Z
  obtain ⟨t,g,f₁,f₂,h₁,h₂,hg⟩ := realize_sum hr p n
  let W : Pair := ⟨resolve T,{t}⟩
  let q := sSetTopAdj.counit.app T
  let D := (retractReal p T).comp ((toStar e W d).comp (hPull g (ZMod p) d).toAddMonoidHom)
  refine ⟨D,fun i => ?_⟩
  have h (u : Word) : toStar e W _ (hPull g (ZMod p) _ (act A x u)) =
      (coRing p).pullback q (primSum (letterStar e A x) u) := by
    change hPull g (ZMod p) n x = hPull f₁ (ZMod p) n x + hPull f₂ (ZMod p) n x at hg
    unfold A
    rw [← hAct,hg,testAct_add,hAct,hAct,map_add]
    rw [pull_factors e f₁ q (firstProjection Z Z) h₁,
      pull_factors e f₂ q (secondProjection Z Z) h₂]
    exact (map_add ((coRing p).pullback q) _ _).symm
  change retractReal p T (toStar e W d (hPull g (ZMod p) d (monomialValue c A x i))) = _
  rw [toStar_map_product e hc A x g d i]
  refine (congrArg (fun L => retractReal p T (wordProd L i.val)) (funext h)).trans ?_
  exact (congrArg (retractReal p T) (wordProd_map (primSum (letterStar e A x)) q i.val)).trans (retractReal_pull T _)

end Primitive

section Application
open CategoryTheory UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
open P202Specs.RelativeSingularChains (Pair)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
variable {p n d : ℕ} {ι : Family.{0}} {P : Powers.{0} p} {B : Beta.{0} p}

theorem split_step [Fact p.Prime] (hp : 2 < p) (hn : 0 < n) (hr : Represents ι)
    {c : Cups p (space p n)} (hc : IsCup c)
    (hAct : ∀ {U : Pair.{0}} (f : U ⟶ space p n) (x : Group p n n) (w : Word),
      testAct P B (by omega) (hPull f (ZMod p) n x) w =
        hPull f (ZMod p) _ (act (powers P B n (by omega)) x w)) :
    let v := fun i => monomialValue (d := i) c (powers P B n (by omega)) (ι (ZMod p) n)
    (∀ i, i < d → Function.Injective (fun a : Monomial p n i →₀ ZMod p =>
      a.sum fun j z => z.val • v i j)) →
    ∀ w k b, 0 < k → b ≠ [] →
      ∃ f : Group p n d →+ ZMod p, ∀ i, f (v d i) = splitCoeff p n w i.val k b := by
  intro v hv
  obtain ⟨e,_⟩ := ProductsCoefficients.scalarComparison.{0,0}
    OrdinaryProducts.comparison (ZMod p)
  obtain ⟨D,hD⟩ := primitive_map e hr (by omega : p ≠ 2) n d hc hAct
  refine proper_coordinates (G := fun i => ↥(UniversalHomologySpec.Group p n i)) hp hn
    (letter_grade e (A := powers P B n (by omega)) (x := ι (ZMod p) n)) v
    (forgetClass e (space p n)) ?_ (fun i j => monomial_star e hc j) hv D hD
  intro i
  exact ((e.abs (space p n).space).coh i).injective.comp
    (EMLetters.inject_pr (K (ZMod p) n) i (ZMod p))

end Application

section Consequences
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n d : ℕ} {ι : Family.{0}} {P : Powers.{0} p} {B : Beta.{0} p}

lemma min_degree (i : Monomial p n d) : n ≤ d := by
  obtain ⟨l,h,_,_,e⟩ := i
  cases l with
  | nil => contradiction
  | cons w l =>
    change n + weight p w + total p n l = d at e
    omega

lemma short_block (hp : 2 < p) (hd : d < p*n+2)
    (i : Monomial p (n+1) d) (h : IsBlock p i.val) : ∃ w, i.val = [w] := by
  obtain ⟨w,k,e⟩ := h
  cases k with
  | zero => exact ⟨w,by simpa using e⟩
  | succ k =>
    have he := i.property.2.2.2
    rw [e,total,List.map_replicate,List.sum_replicate,smul_eq_mul,degree] at he
    have h₁ : p ≤ p^(k+1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ k+1)
    have h₂ := Nat.mul_le_mul h₁ (Nat.le_add_right (n+1) (weight p w))
    rw [Nat.mul_succ] at h₂
    omega

/-- The induction hypothesis on the degree suffices for all products
except the p-power blocks, even if some lower cohomology is not spanned. -/
theorem reduce_to_blocks [Fact p.Prime] (hp : 2 < p) (hn : 0 < n) (hr : Represents ι)
    (hP : Laws P) (hB : IsBeta B) {c : Cups p (space p n)} (hc : IsCup c)
    (D : ℕ) :
    let v := fun i => monomialValue (d := i) c (powers P B n (by omega)) (ι (ZMod p) n)
    (∀ d, d ≤ D → Function.Injective
      (fun a : {i : Monomial p n d // IsBlock p i.val} →₀ ZMod p =>
        a.sum fun i r => r.val • v d i.val)) →
    Function.Injective (fun a : Monomial p n D →₀ ZMod p => a.sum fun i r => r.val • v D i) := by
  intro v h
  induction D using Nat.strong_induction_on with
  | h d ih =>
    apply independent_of_splits (by omega : p ≠ 2) (v d) (fun i => coeff_torsion _)
    · apply split_step (P := P) (B := B) hp hn hr hc
        (fun f x w => testAct_pull (by omega) hP hB f x w)
      exact fun i hi => ih i hi (fun j hj => h j (hj.trans hi.le))
    · exact h d le_rfl

/-- The complete lower bound strictly below the first possible secondary
degree, now including arbitrary products. -/
theorem below_secondary_independent [Fact p.Prime] (hp : 2 < p) (hn : 0 < n)
    (hr : Represents ι) (hP : Laws P) (hB : IsBeta B)
    (hu : Free (powers P B n (by omega)) (ι (ZMod p) n))
    {c : Cups p (space p (n+1))} (hc : IsCup c) (hd : d < p*n+2) :
    let v := monomialValue (d := d) c (powers P B (n+1) (by omega)) (ι (ZMod p) (n+1))
    Function.Injective (fun a : Monomial p (n+1) d →₀ ZMod p =>
      a.sum fun i r => r.val • v i) := by
  apply reduce_to_blocks hp (Nat.succ_pos n) hr hP hB hc d
  intro i hi
  by_cases h : n+1 ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    exact singles_independent hp hn hr hP hB hu (hi.trans_lt hd) c
      (Function.Embedding.subtype (fun l : Monomial p (n+1) (n+1+j) => IsBlock p l.val))
      (fun l => short_block hp (hi.trans_lt hd) l.val l.property)
  · intro a b _
    ext l
    exact (h (min_degree l.val)).elim

/-- The remaining word tests suffice in all degrees. No prior dimension
estimate or spanning statement is used in this reduction. -/
theorem independent_of_tests [Fact p.Prime] (hp : 2 < p) (hn : 0 < n)
    (hr : Represents ι) (hP : Laws P) (hB : IsBeta B)
    {c : Cups p (space p n)} (hc : IsCup c) :
    let A := powers P B n (by omega)
    let x := ι (ZMod p) n
    (∀ j : ℕ, ∀ w : StableWord p j, cost p w.val ≤ n →
      ∃ f : Group p n (n+j) →+ ZMod p, f (stableValue A x w) ≠ 0 ∧
        ∀ z : StableWord p j, cost p z.val ≤ n → key w.val < key z.val →
          f (stableValue A x z) = 0) →
    ∀ d : ℕ, Function.Injective (fun a : Monomial p n d →₀ ZMod p =>
      a.sum fun i r => r.val • monomialValue c A x i) := by
  intro A x ht d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : n ≤ d
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      exact reduction_tests (j := j) hp hn hP B hc x
        (split_step (P := P) (B := B) hp hn hr hc
          (fun f a w => testAct_pull (by omega) hP hB f a w) ih) (ht j)
    · intro a b _
      ext i
      exact (h (min_degree i)).elim

end Consequences
end IndexGeometry.TOP05.UniversalOddIndependence

namespace IndexGeometry.TOP05.UniversalOddIndependence
open UniversalHomologySpec
variable {n : ℕ}

open OddProductTestsSpec

section CartanTests
variable {p : ℕ}
abbrev Tuple := List ℕ

/-- Coordinates encode x by zero and y^r by the positive exponent r.
The power transition is intended on tuples where every positive entry
is a power of p. The second summand raises one such entry to its pth power. -/
def powerTest {G : Type} [AddCommGroup G] (p : ℕ) :
    ℕ → (Tuple → G) → Tuple → G
  | i, f, [] => if i = 0 then f [] else 0
  | i, f, u :: l => powerTest p i (fun a => f (u::a)) l +
      if 0 < u ∧ u ≤ i then powerTest p (i-u) (fun a => f ((p*u)::a)) l else 0

def betaTest {G : Type} [AddCommGroup G] : (Tuple → G) → Tuple → G
  | _, [] => 0
  | f, u::l => if u = 0 then f (1::l) - betaTest (fun a => f (0::a)) l
      else betaTest (fun a => f (u::a)) l

def runTest {G : Type} [AddCommGroup G] (p : ℕ) : Word → (Tuple → G) → Tuple → G
  | [], f => f
  | i :: w, f => runTest p w (if i = 0 then betaTest f else powerTest p i f)

def hit (p : ℕ) (t a : Tuple) : ZMod p := if a = t then 1 else 0

lemma hit_cons (p u v : ℕ) (t : Tuple) :
    (fun a => hit p (v::t) (u::a)) = if u = v then hit p t else 0 := by
  funext a
  by_cases h : u=v <;> simp [hit,h]

lemma powerTest_zero (p i : ℕ) : powerTest p i (0 : Tuple → ZMod p) = 0 := by
  funext l
  induction l generalizing i with
  | nil => simp [powerTest]
  | cons u l ih =>
    rw [powerTest]
    change powerTest p i (0 : Tuple → ZMod p) l + (if 0 < u ∧ u ≤ i then powerTest p (i-u) 0 l else 0) = _
    simp [ih]

lemma betaTest_zero (p : ℕ) : betaTest (0 : Tuple → ZMod p) = 0 := by
  funext l
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [betaTest]
    change (if u=0 then 0 - betaTest (0 : Tuple → ZMod p) l else betaTest 0 l) = _
    simp [ih]

lemma runTest_zero (p : ℕ) (w : Word) : runTest p w (0 : Tuple → ZMod p) = 0 := by
  induction w <;> simp_all [runTest,powerTest_zero,betaTest_zero]

lemma powerTest_target (hp : 2 < p) (t : Tuple) (i : ℕ) (hi : t.sum ≤ i) :
    powerTest p i (hit p (t.map (p * ·))) = if i = t.sum then hit p t else 0 := by
  funext a
  induction t generalizing a i with
  | nil =>
    cases a with
    | nil => by_cases h : i = 0 <;> simp [powerTest,hit,h]
    | cons u a =>
      have h (r : ℕ) : (fun z => hit p [] (r::z)) = 0 := by funext z; simp [hit]
      rw [List.map_nil,powerTest,h,h,powerTest_zero,powerTest_zero]
      by_cases e : i=0 <;> simp [e,hit]
  | cons v t ih =>
    rw [List.sum_cons] at hi ⊢
    cases a with
    | nil => simp [powerTest,hit,ite_apply]
    | cons u a =>
      rw [List.map_cons,powerTest,hit_cons,hit_cons]
      have h := ih i (by omega) a
      by_cases hu : u = v
      · subst u
        by_cases hv : v = 0
        · subst v
          simp [h,ite_apply,hit]
        have he : v ≠ p*v := by have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) (by omega : 0 < v); omega
        rw [ite_eq_right he,powerTest_zero,ite_eq_left rfl,ite_eq_left (by omega : 0 < v ∧ v ≤ i),
          ih (i-v) (by omega) a]
        simp [ite_apply,hit,show i-v = t.sum ↔ i = v+t.sum by omega]
      · have hm : p*u ≠ p*v := fun e => hu (Nat.eq_of_mul_eq_mul_left (by omega) e)
        rw [ite_eq_right hm,powerTest_zero]
        by_cases hu' : u = p*v
        · have hv : v ≠ 0 := by rintro rfl; simp_all
          rw [ite_eq_left hu',h,ite_eq_right (by omega : i ≠ t.sum)]
          simp [hu,hit,ite_apply]
        · simp [hu',hu,powerTest_zero,hit,ite_apply]

lemma beta_miss (p : ℕ) (t : Tuple) (h : 1 ∉ t) : betaTest (hit p t) = 0 := by
  funext a
  induction a generalizing t with
  | nil => rfl
  | cons u a ih =>
    rw [betaTest]
    cases t with
    | nil =>
      have he (v : ℕ) : (fun l => hit p [] (v::l)) = 0 := by funext l; simp [hit]
      rw [he,he,betaTest_zero]
      simp [hit]
    | cons v t =>
      simp only [List.mem_cons,not_or] at h
      rw [hit_cons,hit_cons,show hit p (v::t) (1::a) = 0 by simp [hit,h.1]]
      split_ifs <;> simp [betaTest_zero,ih t h.2]

lemma beta_hit (p : ℕ) (t : Tuple) (h : 1 ∉ t) :
    betaTest (hit p (1::t)) = hit p (0::t) := by
  funext a
  cases a with
  | nil => simp [betaTest,hit]
  | cons u a =>
    rw [betaTest,hit_cons,hit_cons]
    split_ifs <;> simp_all [hit,betaTest_zero,beta_miss p t h]

lemma power_neg (p i : ℕ) (f : Tuple → ZMod p) :
    powerTest p i (-f) = -powerTest p i f := by
  funext a
  induction a generalizing f i with
  | nil => by_cases h : i=0 <;> simp [powerTest,h]
  | cons u a ih =>
    rw [Pi.neg_apply,powerTest,powerTest]
    have he (v : ℕ) : (fun z => (-f) (v::z)) = -(fun z => f (v::z)) := rfl
    rw [he,he,ih,ih]
    split <;> simp [add_comm]

lemma beta_neg (f : Tuple → ZMod p) : betaTest (-f) = -betaTest f := by
  funext a
  induction a generalizing f with
  | nil => simp [betaTest]
  | cons u a ih =>
    rw [Pi.neg_apply,betaTest,betaTest]
    have he (v : ℕ) : (fun z => (-f) (v::z)) = -(fun z => f (v::z)) := rfl
    rw [he,he,ih,ih]
    split <;> simp [sub_eq_add_neg,add_comm]

lemma run_neg (w : Word) (f : Tuple → ZMod p) : runTest p w (-f) = -runTest p w f := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [runTest,runTest,beta_neg,power_neg]
    split <;> exact ih _

lemma run_prefix (hp : 2 < p) (w : Word) (f : Tuple → ZMod p) (u : ℕ)
    (hf : ∀ r > u, (fun l => f (r::l)) = 0) (a : Tuple) :
    runTest p w f (u::a) = 0 ↔ runTest p w (fun l => f (u::l)) a = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [runTest,runTest]
    by_cases hi : i = 0
    · rw [ite_eq_left hi,ite_eq_left hi,ih (betaTest f) (by
        intro r hr
        funext l
        rw [betaTest,ite_eq_right (by omega : r ≠ 0),hf r hr,betaTest_zero]
        )]
      by_cases hu : u = 0
      · subst u
        have h : (fun l => betaTest f (0::l)) = -betaTest (fun l => f (0::l)) := by
          funext l
          have hh : f (1::l) = 0 := congrFun (hf 1 (by omega)) l
          simp [betaTest,hh]
        rw [h,run_neg,Pi.neg_apply,neg_eq_zero]
      · simp only [betaTest,ite_eq_right hu]
    · have push (v : ℕ) (hv : u ≤ v) : (fun l => powerTest p i f (v::l)) =
          powerTest p i (fun l => f (v::l)) := by
        funext l
        rw [powerTest]
        split
        · next h =>
          have e : v < p*v := by
            have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) h.1
            omega
          rw [hf _ (hv.trans_lt e),powerTest_zero,Pi.zero_apply,add_zero]
        · rw [add_zero]
      rw [ite_eq_right hi,ite_eq_right hi,ih _ (by
        intro r hr
        rw [push r hr.le,hf _ hr,powerTest_zero]),push u le_rfl]

lemma run_pad (hp : 2 < p) (w : Word) (a t pad : Tuple) :
    runTest p w (hit p (pad ++ t)) (pad ++ a) = 0 ↔ runTest p w (hit p t) a = 0 := by
  induction pad with
  | nil => rfl
  | cons u pad ih =>
    rw [List.cons_append,List.cons_append,run_prefix hp w _ u (by
      intro r hr
      rw [hit_cons,ite_eq_right hr.ne']),hit_cons,ite_eq_left rfl,ih]

def seed (p : ℕ) : Word → Tuple
  | [] => []
  | i::w => if i = 0 then 0 :: seed p w
      else List.replicate (i-load p w) 1 ++ seed p w

def goalTuple (p : ℕ) : Word → Tuple
  | [] => []
  | i::w => if i = 0 then 1 :: goalTuple p w
      else (List.replicate (i-load p w) 1 ++ goalTuple p w).map (p * ·)

lemma seed_degree (p : ℕ) (w : Word) : tupleDegree (seed p w) = cost p w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    unfold tupleDegree coordDeg at ih ⊢
    rw [seed,cost]
    split <;> simp [List.map_replicate,List.sum_replicate,ih,smul_eq_mul] <;> omega

lemma goal_sum {w : Word} (ha : admissible p w) : (goalTuple p w).sum = load p w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [goalTuple,load]
    split
    · simp [ih ha.2,add_comm]
    · next hi =>
      have := load_le hi ha
      rw [List.sum_map_mul_left]
      simp only [show (fun x : ℕ => x) = id from rfl,List.map_id]
      rw [List.sum_append,List.sum_replicate,smul_eq_mul,mul_one,
        ih ha.2,Nat.sub_add_cancel this]

lemma no_one_map (hp : 2 < p) (t : Tuple) : 1 ∉ t.map (p * ·) := by
  intro h
  obtain ⟨u,_,hu⟩ := List.mem_map.mp h
  by_cases e : u=0
  · simp [e] at hu
  have := Nat.le_mul_of_pos_right p (by omega : 0 < u)
  omega

lemma beta_tail (hp : 2 < p) {w : Word} (ha : admissible p (0::w)) :
    1 ∉ goalTuple p w := by
  cases w with
  | nil => simp [goalTuple]
  | cons j t =>
    rw [admissible,ite_eq_left rfl,List.headD_cons] at ha
    rw [goalTuple,ite_eq_right ha.1.2]
    exact no_one_map hp _

lemma run_empty (p : ℕ) (w : Word) (f : Tuple → ZMod p) (h : f [] = 0) :
    runTest p w f [] = 0 := by
  induction w generalizing f with
  | nil => exact h
  | cons i w ih =>
    rw [runTest]
    apply ih
    split <;> simp [betaTest,powerTest,h]

lemma diagonal_test [Fact p.Prime] (hp : 2 < p) {w : Word} (ha : admissible p w) :
    runTest p w (hit p (goalTuple p w)) (seed p w) ≠ 0 := by
  induction w with
  | nil => simp [runTest,seed,goalTuple,hit]
  | cons i w ih =>
    rw [runTest,seed,goalTuple]
    by_cases hi : i=0
    · subst i
      simp only [ite_true,beta_hit p _ (beta_tail hp ha)]
      exact mt (run_pad hp w _ _ [0]).mp (ih ha.2)
    · let t := List.replicate (i-load p w) 1 ++ goalTuple p w
      have he : t.sum = i := by
        unfold t
        rw [List.sum_append,List.sum_replicate,smul_eq_mul,mul_one,
          goal_sum ha.2,Nat.sub_add_cancel (load_le hi ha)]
      simp only [ite_eq_right hi]
      rw [powerTest_target hp t i he.le,ite_eq_left he.symm]
      exact mt (run_pad hp w _ _ _).mp (ih ha.2)

lemma above_test (hp : 2 < p) {w : Word} (ha : admissible p w) (z : Word)
    (hz : key w < key z) :
    runTest p z (hit p (goalTuple p w)) (seed p w) = 0 := by
  induction w generalizing z with
  | nil =>
    cases z with
    | nil => exact (lt_irrefl _ hz).elim
    | cons j z =>
      rw [seed,runTest]
      apply run_empty
      split
      · rfl
      · next hj => simp [powerTest,hj]
  | cons i w ih =>
    cases z with
    | nil => exact (List.not_lt_nil _ hz).elim
    | cons j z =>
      rw [runTest,goalTuple,seed]
      have hz' : List.Lex (· < ·)
          ((if i=0 then ⊤ else (i : WithTop ℕ)) :: key w)
          ((if j=0 then ⊤ else (j : WithTop ℕ)) :: key z) := hz
      by_cases hi : i=0
      · subst i
        have hj : j = 0 := by
          by_contra hj
          simp only [ite_true,ite_eq_right hj] at hz'
          have he := List.head_le_of_lt hz'
          simp at he
        subst j
        simp only [ite_true,beta_hit p _ (beta_tail hp ha)]
        apply (run_pad hp z _ _ [0]).mpr
        apply ih ha.2
        simp only [ite_true] at hz'
        cases hz' with
        | rel h => exact (lt_irrefl _ h).elim
        | cons h => exact h
      · simp only [ite_eq_right hi]
        by_cases hj : j = 0
        · rw [ite_eq_left hj,beta_miss p _ (no_one_map hp _),runTest_zero,Pi.zero_apply]
        rw [ite_eq_right hj]
        simp only [ite_eq_right hi,ite_eq_right hj] at hz'
        let t := List.replicate (i-load p w) 1 ++ goalTuple p w
        have he : t.sum = i := by
          unfold t
          rw [List.sum_append,List.sum_replicate,smul_eq_mul,mul_one,
            goal_sum ha.2,Nat.sub_add_cancel (load_le hi ha)]
        have le : i ≤ j := WithTop.coe_le_coe.mp (List.head_le_of_lt hz')
        rw [powerTest_target hp t j (he.le.trans le)]
        by_cases h : j=i
        · subst j
          rw [ite_eq_left he.symm]
          apply (run_pad hp z _ _ _).mpr
          apply ih ha.2
          cases hz' with
          | rel h => exact (lt_irrefl _ h).elim
          | cons h => exact h
        · rw [ite_eq_right (by omega : j ≠ t.sum),runTest_zero,Pi.zero_apply]

def ValidTuple (p : ℕ) (l : Tuple) : Prop := ∀ u ∈ l, u = 0 ∨ ∃ k : ℕ, u = p^k

lemma valid_cons {l : Tuple} {u : ℕ} :
    ValidTuple p (u::l) ↔ (u=0 ∨ ∃ k : ℕ, u=p^k) ∧ ValidTuple p l := by
  simp [ValidTuple]

lemma valid_test (p : ℕ) (w : Word) :
    ValidTuple p (seed p w) ∧ ValidTuple p (goalTuple p w) ∧
      (seed p w).length = (goalTuple p w).length := by
  have one : (1:ℕ) = 0 ∨ ∃ k : ℕ, 1=p^k := Or.inr ⟨0,(pow_zero p).symm⟩
  induction w with
  | nil => simp [ValidTuple,seed,goalTuple]
  | cons i w ih =>
    rw [seed,goalTuple]
    split
    · exact ⟨valid_cons.mpr ⟨Or.inl rfl,ih.1⟩,valid_cons.mpr ⟨one,ih.2.1⟩,
        by simp [ih.2.2]⟩
    · refine ⟨?_,?_,by simp [ih.2.2]⟩
      · intro u hu
        rcases List.mem_append.mp hu with h|h
        · rw [(List.mem_replicate.mp h).2]; exact one
        · exact ih.1 _ h
      · intro u hu
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
        rcases List.mem_append.mp hv with h|h
        · exact Or.inr ⟨1,by simp [(List.mem_replicate.mp h).2]⟩
        rcases ih.2.1 v h with rfl|⟨k,rfl⟩
        · simp
        · exact Or.inr ⟨k+1,(pow_succ' p k).symm⟩

variable {G M : Type} [AddCommGroup G] [AddCommGroup M]

lemma power_natural (i : ℕ) (f : Tuple → G) (g : Tuple → M) (φ : G →+ M)
    {l : Tuple} (hl : ValidTuple p l)
    (h : ∀ a : Tuple, ValidTuple p a → a.length = l.length → φ (f a) = g a) :
    φ (powerTest p i f l) = powerTest p i g l := by
  induction l generalizing i f g with
  | nil =>
    rw [powerTest,powerTest]
    split
    · exact h [] hl rfl
    · exact map_zero _
  | cons u l ih =>
    obtain ⟨hu,hl⟩ := valid_cons.mp hl
    rw [powerTest,powerTest,map_add]
    congr 1
    · exact ih i _ _ hl fun a ha he => h (u::a) (valid_cons.mpr ⟨hu,ha⟩) (by simp [he])
    · split
      · have he : p*u = 0 ∨ ∃ k : ℕ, p*u=p^k := by
          rcases hu with rfl|⟨k,rfl⟩
          · simp
          · exact Or.inr ⟨k+1,(pow_succ' p k).symm⟩
        exact ih _ _ _ hl fun a ha e => h (p*u::a) (valid_cons.mpr ⟨he,ha⟩) (by simp [e])
      · exact map_zero _

lemma beta_natural (f : Tuple → G) (g : Tuple → M) (φ : G →+ M)
    {l : Tuple} (hl : ValidTuple p l)
    (h : ∀ a : Tuple, ValidTuple p a → a.length = l.length → φ (f a) = g a) :
    φ (betaTest f l) = betaTest g l := by
  induction l generalizing f g with
  | nil => exact map_zero _
  | cons u l ih =>
    obtain ⟨hu,hl⟩ := valid_cons.mp hl
    rw [betaTest,betaTest]
    split
    · rw [map_sub,h (1::l) (valid_cons.mpr ⟨Or.inr ⟨0,(pow_zero p).symm⟩,hl⟩) rfl]
      exact congrArg (_ - ·) (ih (fun a => f (0::a)) (fun a => g (0::a)) hl
        fun a ha he => h (0::a) (valid_cons.mpr ⟨Or.inl rfl,ha⟩) (by simp [he]))
    · exact ih _ _ hl fun a ha he => h (u::a) (valid_cons.mpr ⟨hu,ha⟩) (by simp [he])

def iterOp (A : ℕ → G →+ G) : Word → G → G
  | [], x => x
  | i::w, x => A i (iterOp A w x)

lemma run_realized (A : ℕ → G →+ G) (v : Tuple → G) {l : Tuple} (hl : ValidTuple p l)
    (step : ∀ i a, ValidTuple p a → a.length = l.length →
      A i (v a) = if i = 0 then betaTest v a else powerTest p i v a)
    (φ : G →+ M) (f : Tuple → M)
    (h : ∀ a : Tuple, ValidTuple p a → a.length = l.length → φ (v a) = f a)
    (w : Word) : φ (iterOp A w (v l)) = runTest p w f l := by
  induction w generalizing φ f with
  | nil => exact h l hl rfl
  | cons i w ih =>
    rw [iterOp,runTest]
    apply ih (φ.comp (A i))
    intro a ha he
    rw [AddMonoidHom.comp_apply,step i a ha he]
    split
    · exact beta_natural v f φ ha fun t ht et => h t ht (et.trans he)
    · exact power_natural i v f φ ha fun t ht et => h t ht (et.trans he)

def padded (m : ℕ) (t : Tuple) := List.replicate m 0 ++ t

lemma padded_valid {a : Tuple} (ha : ValidTuple p a) (m : ℕ) : ValidTuple p (padded m a) := by
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact Or.inl (List.mem_replicate.mp h).2
  · exact ha i h

lemma padded_degree {w : Word} (hw : cost p w ≤ n) :
    tupleDegree (padded (n-cost p w) (seed p w)) = n := by
  have h := seed_degree p w
  unfold tupleDegree coordDeg at *
  simp [padded,List.map_replicate,List.sum_replicate,smul_eq_mul,h, Nat.sub_add_cancel hw]

end CartanTests

section TupleRealization
open JointGeometry.Spectra.Specs CategoryTheory
open P202Specs.RelativeSingularChains (Pair)
open ProductSpec OddPowerSpec UniversalHomologySpec EMRepresentSpec SmashSpec
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
variable {p n m : ℕ} {X : Pair.{0}} {ι : Family.{0}}
  {P : Powers.{0} p} {B : Beta.{0} p}

abbrev TotalCoh (p : ℕ) (X : Pair.{0}) := ⨁ i : ℕ, Coh p X i
abbrev enter (p : ℕ) (X : Pair.{0}) := DirectSum.of (fun i : ℕ => ↥(Coh p X i))

def coordOp (P : Powers p) (B : Beta p) (X : Pair.{0}) (i : ℕ) :
    TotalCoh p X →+ TotalCoh p X :=
  DirectSum.toAddMonoid fun j =>
    if i = 0 then (enter p X _).comp (B X j).toAddMonoidHom
    else (enter p X _).comp (P X i j).toAddMonoidHom

lemma enter_cast (h : m=n) (x : Coh p X m) :
    enter p X n (regrade h x) = enter p X m x := by subst n; rfl

lemma coordOp_act (hp : p ≠ 2) (x : Coh p X m) (w : Word) :
    enter p X _ (testAct P B hp x w) = iterOp (coordOp P B X) w (enter p X m x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [iterOp,← ih,testAct,coordOp,DirectSum.toAddMonoid_of]
    split
    · rename_i h
      rw [enter_cast]; rfl
    · rename_i h
      rw [enter_cast]; rfl

def TupleRealization (P : Powers p) (B : Beta p) (n : ℕ) : Prop :=
  ∀ a t : Tuple, ValidTuple p a → ValidTuple p t → a.length = t.length → tupleDegree a = n →
  ∃ W : BasedSpace.{0}, Nonempty (Spaces.basedCells W) ∧
  ∃ (x : Coh p (pt W) n) (v : Tuple → TotalCoh p (pt W)) (φ : TotalCoh p (pt W) →+ ZMod p),
    v a = enter p _ n x ∧
    (∀ i b, ValidTuple p b → b.length = a.length →
      coordOp P B (pt W) i (v b) = if i = 0 then betaTest v b else powerTest p i v b) ∧
    (∀ b, ValidTuple p b → b.length = a.length → φ (v b) = hit p t b)

lemma tuple_tests [Fact p.Prime] (hp : 2 < p) (hr : Represents ι)
    (hAct : ∀ {U : Pair.{0}} (f : U ⟶ space p n) (x : Group p n n) (w : Word),
      testAct P B (by omega) (hPull f (ZMod p) n x) w =
        hPull f (ZMod p) _ (act (powers P B n (by omega)) x w))
    (hgeom : TupleRealization P B n) :
    let A := powers P B n (by omega)
    let x := ι (ZMod p) n
    ∀ j : ℕ, ∀ w : StableWord p j, cost p w.val ≤ n →
      ∃ f : Group p n (n+j) →+ ZMod p, f (stableValue A x w) ≠ 0 ∧
        ∀ z : StableWord p j, cost p z.val ≤ n → key w.val < key z.val →
          f (stableValue A x z) = 0 := by
  intro A x j w hw
  let k := n-cost p w.val
  let a := padded k (seed p w.val)
  let t := padded k (goalTuple p w.val)
  obtain ⟨ha,ht,he⟩ := valid_test p w.val
  have hva : ValidTuple p a := padded_valid ha k
  obtain ⟨W,hW,y,v,φ,hy,hs,hφ⟩ := hgeom a t hva (padded_valid ht k)
    (by simp [a,t,padded,he]) (padded_degree hw)
  obtain ⟨e,hf,_⟩ := hr (ZMod p) n W hW
  obtain ⟨u,hu⟩ := e.surjective y
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective u
  have hg : hPull (pointed g) (ZMod p) n x = y := (hf g).symm.trans hu
  let f := φ.comp ((enter p (pt W) (n+j)).comp
    (hPull (pointed g) (ZMod p) (n+j)).toAddMonoidHom)
  have eq (z : StableWord p j) :
      f (stableValue A x z) = runTest p z.val (hit p t) a := by
    have cast {i l : ℕ} (h : i=l) (b : Group p n i) :
        enter p _ l (hPull (pointed g) (ZMod p) l (regrade h b)) =
        enter p _ i (hPull (pointed g) (ZMod p) i b) := by subst l; rfl
    change φ (enter p _ _ (hPull (pointed g) (ZMod p) _ (stableValue (powers P B n _) x z))) = _
    erw [stableValue,cast,← hAct (pointed g) x z.val,hg,coordOp_act,← hy]
    exact run_realized _ v hva hs φ _ hφ z.val
  refine ⟨f,?_,?_⟩
  · erw [eq w]
    exact fun h => diagonal_test hp w.property.1 ((run_pad hp _ _ _ (List.replicate k 0)).mp h)
  · intro z _ hz
    erw [eq z]
    exact (run_pad hp _ _ _ (List.replicate k 0)).mpr (above_test hp w.property.1 z.val hz)

end TupleRealization

open OddPowerSpec EMRepresentSpec

theorem independent_of_realization
    (geom : ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
      ∀ m : ℕ, 0 < m → TupleRealization P B m) :
    UniversalOddIndependenceSpec.independent := by
  intro ι hr p hp ho P B hP hB n hn A hu d hd c hc
  have : Fact p.Prime := ⟨hp⟩
  have h : 2 < p := by
    obtain ⟨k,hk⟩ := ho
    have := hp.two_le
    omega
  exact independent_of_tests h (Nat.succ_pos n) hr hP hB hc
    (tuple_tests h hr (fun f x w => testAct_pull (by omega) hP hB f x w)
      (geom p h P B hP hB _ (Nat.succ_pos n))) d

end IndexGeometry.TOP05.UniversalOddIndependence

namespace IndexGeometry.TOP05.UniversalOddIndependence

open OddProductTests OddProductTestsSpec

section PolynomialPowers
attribute [local instance] cupGrading cupAlgebra
open P202Specs.RelativeSingularChains (Pair)
open ProductSpec OddPowerSpec UniversalHomologySpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
variable {p n m : ℕ} {X : Pair.{0}}
  {P : Powers.{0} p} {B : Beta.{0} p} {c : Cups p X}
  (e : ScalarSpec.Comparison.{0,0} (ZMod p))

lemma star_iterate (hc : IsCup c) (x : Coh p X m) (k : ℕ) :
    toStar e X _ (iterateCup c x k) = (toStar e X m x)^(k+1) := by
  induction k with
  | zero => rw [iterateCup,toStar_cast,pow_one]
  | succ k ih => rw [iterateCup,toStar_cast,toStar_cup e hc,ih,pow_succ _ (k+1)]

def powerStar (P : Powers p) (i : ℕ) (x : Coh p X m) :=
  toStar e X _ (P X i m x)

lemma powerStar_cast (i : ℕ) (h : m=n) (x : Coh p X m) :
    powerStar e P i (regrade h x) = powerStar e P i x := by subst n; rfl

lemma powerStar_zero (hP : Laws P) (x : Coh p X m) :
    powerStar e P 0 x = toStar e X m x := by
  unfold powerStar
  exact (toStar_cast e (show deg p 0 m = m by simp [deg]) _).symm.trans
    (congrArg (toStar e X m) (hP.2.1 X m x))

lemma powerStar_cup (hc : IsCup c)
    (cart : ∀ i m n x y, P X i (m+n) (c m n x y) =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i, (if h : j.1+j.2=i then
        regrade (by unfold deg; rw [← h]; ring) (c _ _ (P X j.1 m x) (P X j.2 n y)) else 0))
    (i : ℕ) (x : Coh p X m) (y : Coh p X n) :
    powerStar e P i (c m n x y) =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i, powerStar e P j.1 x * powerStar e P j.2 y := by
  unfold powerStar
  rw [cart,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [dite_eq_left (Finset.HasAntidiagonal.mem_antidiagonal.mp hj),toStar_cast,toStar_cup e hc]

lemma polynomial_power [Fact p.Prime] (hP : Laws P) (y : Coh p X 2) :
    ∃ c : Cups p X, IsCup c ∧ ∀ k i : ℕ,
      powerStar e P i (iterateCup c y k) =
        (k+1).choose i • (toStar e X 2 y)^(k+1+i*(p-1)) := by
  obtain ⟨c,hc,top,cart⟩ := hP.2.2.2.2.2.1 X
  have hp := (Fact.out : p.Prime).two_le
  have h1 : powerStar e P 1 y = (toStar e X 2 y)^p := by
    unfold powerStar
    rw [top 1 y,toStar_cast,star_iterate e hc,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have higher (i : ℕ) (hi : 1 < i) : powerStar e P i y = 0 := by
    rw [powerStar,hP.2.2.1 X i 2 (by omega),LinearMap.zero_apply,map_zero]
  refine ⟨c,hc,?_⟩
  intro k i
  induction k generalizing i with
  | zero =>
    rw [iterateCup,powerStar_cast]
    match i with
    | 0 => simp [powerStar_zero e hP]
    | 1 => rw [h1,Nat.choose_self,one_smul,one_mul,show 0+1+(p-1)=p by omega]
    | i+2 => rw [higher _ (by omega),Nat.choose_eq_zero_of_lt (by omega),zero_smul]
  | succ k ih =>
    cases i with
    | zero => simp [powerStar_zero e hP,star_iterate e hc]
    | succ i =>
      rw [iterateCup,powerStar_cast,powerStar_cup e hc cart,
        Finset.Nat.sum_antidiagonal_succ']
      have sum : (∑ j ∈ Finset.HasAntidiagonal.antidiagonal i,
          powerStar e P j.1 (iterateCup c y k) * powerStar e P (j.2+1) y) =
          powerStar e P i (iterateCup c y k) * powerStar e P 1 y := by
        rw [Finset.sum_eq_single_of_mem (i,0)
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero i))]
        · rintro ⟨a,b⟩ hab hne
          have h : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          have hb : 0 < b := by
            by_contra hh
            exact hne (Prod.ext (show a=i by omega) (show b=0 by omega))
          dsimp only
          rw [higher _ (by omega),mul_zero]
      dsimp only
      rw [sum,ih,ih,powerStar_zero e hP,h1,smul_mul_assoc,smul_mul_assoc,
        ← pow_succ,← pow_add,Nat.choose_succ_succ (k+1) i,add_smul,add_comm]
      have e₁ : k+1+i*(p-1)+p = k+1+1+(i+1)*(p-1) := by rw [Nat.succ_mul]; omega
      rw [e₁,show k+1+(i+1)*(p-1)+1 = k+1+1+(i+1)*(p-1) by omega]


lemma sparse_power [Fact p.Prime] (hP : Laws P) (y : Coh p X 2) :
    ∃ c : Cups p X, IsCup c ∧ ∀ k r : ℕ, k+1 = p^r →
      ∀ i : ℕ, powerStar e P i (iterateCup c y k) =
        if i = 0 then (toStar e X 2 y)^(k+1)
        else if i = k+1 then (toStar e X 2 y)^(p*(k+1)) else 0 := by
  obtain ⟨c,hc,h⟩ := polynomial_power e hP y
  refine ⟨c,hc,fun k r hr i => ?_⟩
  rw [h]
  split
  · rename_i hi
    simp [hi]
  · rename_i hi
    split
    · rename_i he
      rw [he,Nat.choose_self,one_smul,show k+1+(k+1)*(p-1)=p*(k+1) by
        rw [mul_comm p, Nat.mul_sub_left_distrib,mul_one]; have := Nat.mul_le_mul_left (k+1) (Fact.out : p.Prime).one_le; omega]
    · rename_i he
      have hd : p ∣ (k+1).choose i := by
        rw [hr] at he ⊢
        exact (Fact.out : p.Prime).dvd_choose_pow hi he
      obtain ⟨b,hb⟩ := hd
      rw [hb,← Nat.cast_smul_eq_nsmul (ZMod p),Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_smul]

end PolynomialPowers

section Coordinates
attribute [local instance] cupGrading cupAlgebra
open P202Specs.RelativeSingularChains (Pair)
open ProductSpec OddPowerSpec UniversalHomologySpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {p n m : ℕ} {X : Pair.{0}}
  {P : Powers.{0} p} {B : Beta.{0} p} {c : Cups p X}
  (e : ScalarSpec.Comparison.{0,0} (ZMod p))

def coordImage (B : Beta p) (x : Coh p X 1) (u : ℕ) : Star p X.space :=
  if u = 0 then toStar e X 1 x else (toStar e X 2 (B X 1 x))^u

lemma coord_image (hc : IsCup c) (x : Coh p X 1) (u : ℕ) :
    toStar e X _ (coordClass c B x u) = coordImage e B x u := by
  cases u with
  | zero => rfl
  | succ k => rw [coordClass,toStar_cast,star_iterate e hc,coordImage,ite_eq_right (Nat.succ_ne_zero k)]

lemma coord_power [Fact p.Prime] (hP : Laws P)
    (unique : ∀ d : Cups p X, IsCup d → d = c)
    (x : Coh p X 1) (u : ℕ) (hu : u = 0 ∨ ∃ k : ℕ, u=p^k) (i : ℕ) :
    powerStar e P i (coordClass c B x u) =
      if i = 0 then coordImage e B x u
      else if i = u then coordImage e B x (p*u) else 0 := by
  cases u with
  | zero =>
    by_cases h : i = 0
    · subst i
      rw [powerStar_zero e hP]; rfl
    · erw [ite_eq_right h,ite_eq_right h,coordClass,powerStar,
        hP.2.2.1 X i 1 (by omega),LinearMap.zero_apply,map_zero]
  | succ k =>
    obtain ⟨d,hd,h⟩ := sparse_power e hP (B X 1 x)
    have eq := unique d hd
    subst d
    obtain ⟨r,hr⟩ := hu.resolve_left (Nat.succ_ne_zero k)
    rw [coordClass,powerStar_cast,h k r hr i,coordImage,coordImage,
      ite_eq_right (Nat.succ_ne_zero k),ite_eq_right (Nat.mul_ne_zero
        (Fact.out : p.Prime).ne_zero (Nat.succ_ne_zero k))]

def betaStar (B : Beta p) (x : Coh p X m) := toStar e X _ (B X m x)

lemma betaStar_cast (h : m=n) (x : Coh p X m) :
    betaStar e B (regrade h x) = betaStar e B x := by subst n; rfl

lemma coord_beta
    (sq : ∀ x : Coh p X 1, B X 2 (B X 1 x) = 0)
    (rule : ∀ m n x y, betaStar e B (c m n x y) =
      betaStar e B x * toStar e X n y + (-1 : ℤ)^m • (toStar e X m x * betaStar e B y))
    (x : Coh p X 1) (u : ℕ) :
    betaStar e B (coordClass c B x u) = if u = 0 then coordImage e B x 1 else 0 := by
  cases u with
  | zero => simp [coordClass,betaStar,coordImage,coordDeg]
  | succ k =>
    rw [coordClass,betaStar_cast,ite_eq_right (Nat.succ_ne_zero k)]
    have h : betaStar e B (B X 1 x) = 0 := by rw [betaStar,sq,map_zero]
    induction k with
    | zero => rw [iterateCup,betaStar_cast,h]
    | succ k ih => rw [iterateCup,betaStar_cast,rule,h,ih,zero_mul,mul_zero,smul_zero,add_zero]

lemma sparse_cartan {R : Type} [Ring R] (i u : ℕ) (x y : R) (f : ℕ → R) :
    (∑ j ∈ Finset.HasAntidiagonal.antidiagonal i,
      (if j.1 = 0 then x else if j.1 = u then y else 0) * f j.2) =
    x * f i + if 0 < u ∧ u ≤ i then y * f (i-u) else 0 := by
  cases i with
  | zero => simp; omega
  | succ i =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [ite_true,Nat.succ_ne_zero,ite_false]
    congr 1
    split
    · rename_i h
      rw [Finset.sum_eq_single_of_mem (u-1,i+1-u)
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr
          (show u-1+(i+1-u)=i by omega))]
      · simp [Nat.sub_add_cancel h.1]
      · rintro ⟨a,b⟩ hab hne
        have he : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have hn : a+1 ≠ u := fun hh =>
          hne (Prod.ext (show a=u-1 by omega) (show b=i+1-u by omega))
        simp [hn]
    · rename_i h
      apply Finset.sum_eq_zero
      rintro ⟨a,b⟩ hab
      have he : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      simp [show a+1 ≠ u by omega]

end Coordinates

section TupleClasses
attribute [local instance] cupGrading cupAlgebra
open P202Specs.RelativeSingularChains (Pair)
open ProductSpec OddPowerSpec UniversalHomologySpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
variable {p n m : ℕ} {X : Pair.{0}}
  {P : Powers.{0} p} {B : Beta.{0} p} {c : Cups p X}
  (e : ScalarSpec.Comparison.{0,0} (ZMod p))

def tupleImage (B : Beta p) : (ℕ → Coh p X 1) → Tuple → Star p X.space
  | _, [] => 1
  | xs, u::l => coordImage e B (xs 0) u * tupleImage B (fun i => xs (i+1)) l

lemma tuple_class [Fact p.Prime] (hP : Laws P) (hc : IsCup c)
    (unique : ∀ d : Cups p X, IsCup d → d = c)
    (cart : ∀ i m n x y, powerStar e P i (c m n x y) =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i, powerStar e P j.1 x * powerStar e P j.2 y)
    (sq : ∀ x : Coh p X 1, B X 2 (B X 1 x) = 0)
    (rule : ∀ m n x y, betaStar e B (c m n x y) =
      betaStar e B x * toStar e X n y + (-1 : ℤ)^m • (toStar e X m x * betaStar e B y))
    (xs : ℕ → Coh p X 1) {a : Tuple} (ha : ValidTuple p a) (hne : a ≠ []) :
    let x := tupleClass c B xs a
    toStar e X _ x = tupleImage e B xs a ∧
      (∀ i, powerStar e P i x = powerTest p i (tupleImage e B xs) a) ∧
      betaStar e B x = betaTest (tupleImage e B xs) a := by
  induction a generalizing xs with
  | nil => contradiction
  | cons u l ih =>
    obtain ⟨hu,hl⟩ := valid_cons.mp ha
    have cp := coord_power e (B := B) hP unique (xs 0) u hu
    have cb := coord_beta e sq rule (xs 0) u
    have ci := coord_image e (B := B) hc (xs 0) u
    by_cases h : l = []
    · subst l
      dsimp only [tupleClass]
      refine ⟨?_,?_,?_⟩
      · rw [toStar_cast,ci,tupleImage,tupleImage,mul_one]
      · intro i
        rw [powerStar_cast,cp,powerTest,powerTest,powerTest]
        simp only [tupleImage,mul_one]
        split_ifs <;> first | omega | simp_all only [add_zero,zero_add] | contradiction
      · rw [betaStar_cast,cb,betaTest]
        simp [betaTest,tupleImage]
    let ys := fun i => xs (i+1)
    let z := tupleClass c B ys l
    obtain ⟨hz,hp,hb⟩ := ih ys hl h
    have power (i r : ℕ) :
        powerTest p i (fun t => tupleImage e B xs (r::t)) l =
        coordImage e B (xs 0) r * powerStar e P i z := by
      rw [hp]
      exact (power_natural i (tupleImage e B ys) _
        (AddMonoidHom.mulLeft (coordImage e B (xs 0) r)) hl (fun t _ _ => by
          rw [tupleImage]; rfl)).symm
    have beta (r : ℕ) :
        betaTest (fun t => tupleImage e B xs (r::t)) l =
        coordImage e B (xs 0) r * betaStar e B z := by
      rw [hb]
      exact (beta_natural (tupleImage e B ys) _
        (AddMonoidHom.mulLeft (coordImage e B (xs 0) r)) hl (fun t _ _ => by
          rw [tupleImage]; rfl)).symm
    have eq : tupleClass c B xs (u::l) = c _ _ (coordClass c B (xs 0) u) z := by
      cases l with
      | nil => contradiction
      | cons v l => rw [tupleClass]; rfl
    dsimp only
    rw [eq]
    refine ⟨?_,?_,?_⟩
    · erw [toStar_cup e hc (coordClass c B (xs 0) u) z,ci,hz,tupleImage]
    · intro i
      rw [cart,powerTest,power,power]
      simp only [cp]
      exact sparse_cartan i u _ _ (fun j => powerStar e P j z)
    · rw [rule,cb,hz,ci,betaTest,beta,beta,tupleImage]
      by_cases hu0 : u = 0
      · subst u
        simp [coordDeg,ys,sub_eq_add_neg]
      · simp [coordDeg,hu0,pow_mul]

end TupleClasses

section RealizeTests
open JointGeometry.Spectra.Specs ProductSpec OddPowerSpec UniversalHomologySpec SmashSpec
attribute [local instance] cupGrading cupAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

variable {p n : ℕ} {P : Powers.{0} p} {B : Beta.{0} p}
  {W : BasedSpace.{0}}

/-- On the pair with the basepoint the absolute comparison is injective
in every degree. Thus the Cartan calculations in the absolute ring also
determine the action on the direct sum of the relative groups. -/
lemma tuple_transition (e : ScalarSpec.Comparison.{0,0} (ZMod p))
    [Fact p.Prime] (hP : Laws P) (hB : IsBeta B)
    {c : Cups p (pt W)} (hc : IsCup c) (xs : ℕ → Coh p (pt W) 1)
    (i : ℕ) (b : Tuple) (hb : ValidTuple p b) (hne : b ≠ []) :
    let v := fun a => enter p (pt W) _ (tupleClass c B xs a)
    coordOp P B (pt W) i (v b) = if i = 0 then betaTest v b else powerTest p i v b := by
  intro v
  obtain ⟨d,hd,_,cart⟩ := hP.2.2.2.2.2.1 (pt W)
  have eq := OddPower.cup_unique hd hc
  subst d
  have rule (m n : ℕ) (x : Coh p (pt W) m) (y : Coh p (pt W) n) :
      betaStar e B (c m n x y) =
        betaStar e B x * toStar e (pt W) n y +
        (-1 : ℤ)^m • (toStar e (pt W) m x * betaStar e B y) := by
    unfold betaStar
    rw [beta_cup hB hc,map_add,map_zsmul,toStar_cast,toStar_cast,
      toStar_cup e hc,toStar_cup e hc]
  have action := fun (a : Tuple) (ha : ValidTuple p a) (h : a ≠ []) =>
    tuple_class e hP hc (fun _ hd => OddPower.cup_unique hd hc)
      (fun i _ _ x y => powerStar_cup e hc cart i x y)
      (fun x => beta_square hB x) rule xs ha h
  let f : TotalCoh p (pt W) →+ Star p W.space := DirectSum.map (forgetClass e (pt W))
  have hf : Function.Injective f := by
    apply (DirectSum.map_injective _).mpr
    intro m
    exact ((e.abs W.space).coh m).injective.comp (EMLetters.inject_pr W m (ZMod p))
  have onClass (m : ℕ) (x : Coh p (pt W) m) :
      f (enter p (pt W) m x) = toStar e (pt W) m x :=
    DirectSum.map_of (forgetClass e (pt W)) m x
  have onTuple (a : Tuple) (ha : ValidTuple p a) (h : a.length = b.length) :
      f (v a) = tupleImage e B xs a := by
    have hne' : a ≠ [] := by
      intro h'
      exact hne (List.length_eq_zero_iff.mp (h.symm.trans (by rw [h']; rfl)))
    exact (onClass _ _).trans (action a ha hne').1
  apply hf
  change f (coordOp P B (pt W) i (enter p (pt W) _ (tupleClass c B xs b))) = _
  rw [coordOp,DirectSum.toAddMonoid_of]
  by_cases hi : i = 0
  · rw [if_pos hi,if_pos hi,AddMonoidHom.comp_apply,onClass]
    exact (action b hb hne).2.2.trans (beta_natural v _ f hb onTuple).symm
  · rw [if_neg hi,if_neg hi,AddMonoidHom.comp_apply,onClass]
    exact ((action b hb hne).2.1 i).trans (power_natural i v _ f hb onTuple).symm

/-- The target tuple specifies the product cycle to evaluate on. A positive
input degree ensures that the product has at least one factor. -/
theorem realize_tuples [Fact p.Prime] (hp : 2 < p) (hP : Laws P) (hB : IsBeta B)
    (hn : 0 < n) : TupleRealization P B n := by
  intro a t _ _ he hdeg
  have nonempty (b : Tuple) (h : b.length = a.length) : b ≠ [] := by
    rintro rfl
    have ha : a = [] := List.length_eq_zero_iff.mp h.symm
    rw [ha] at hdeg
    exact hn.ne hdeg
  obtain ⟨W,hW,xs,φ,hφ⟩ :=
    OddProductTests.productTests p Fact.out hp P B hP hB t (nonempty t he.symm)
  obtain ⟨e,_⟩ := ProductsCoefficients.scalarComparison.{0,0}
    OrdinaryProducts.comparison (ZMod p)
  obtain ⟨c,hc,_,_⟩ := hP.2.2.2.2.2.1 (pt W)
  let v := fun b => enter p (pt W) _ (tupleClass c B xs b)
  refine ⟨W,hW,regrade hdeg (tupleClass c B xs a),v,φ,?_,?_,?_⟩
  · exact (enter_cast hdeg _).symm
  · intro i b hb h
    exact tuple_transition e hP hB hc xs i b hb (nonempty b h)
  · intro b _ h
    exact hφ c hc b (h.trans he)

end RealizeTests

/-- Linear independence of the ordered odd-primary monomials. -/
theorem independent : UniversalOddIndependenceSpec.independent := by
  apply independent_of_realization
  intro p _ hp P B hP hB m hm
  exact realize_tuples hp hP hB hm

end IndexGeometry.TOP05.UniversalOddIndependence
