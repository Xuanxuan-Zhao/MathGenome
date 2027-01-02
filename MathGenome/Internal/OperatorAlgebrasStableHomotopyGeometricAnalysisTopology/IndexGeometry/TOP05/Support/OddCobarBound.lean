import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddCobarBound
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Lucas

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n d : ℕ}
section DividedPowers
variable [Fact p.Prime]

/-- The coefficient for adding a divided power of index p^k, before
renormalizing by digit factorials. -/
lemma choose_digit (m k : ℕ) :
    (↑(m.choose (p^k)) : ZMod p) = ↑(m / p^k) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [ZMod.natCast_eq_natCast_iff]
    apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
    rw [pow_succ, Nat.mul_mod_left,Nat.mul_div_cancel _ hp,Nat.choose_zero_right,one_mul,
      Nat.mul_comm (p^k) p,← Nat.div_div_eq_div_mul]
    exact (ZMod.natCast_eq_natCast_iff ..).mp (ih _)

lemma digit_increment (m k : ℕ) :
    (↑((m+p^k).choose (p^k)) : ZMod p) = ↑(m / p^k % p) + 1 := by
  rw [choose_digit,Nat.add_div_right _ (pow_pos (Fact.out : p.Prime).pos _), Nat.cast_add,
    Nat.cast_one,ZMod.natCast_mod]

lemma digit_truncation (m k : ℕ) :
    (↑((m+p^k).choose (p^k)) : ZMod p) = 0 ↔ m / p^k % p = p - 1 := by
  have hp := (Fact.out : p.Prime).pos
  have h := Nat.mod_lt (m / p^k) hp
  rw [digit_increment, ← Nat.cast_one (R := ZMod p), ← Nat.cast_add,ZMod.natCast_eq_zero_iff]
  constructor
  · intro hdiv
    have := Nat.le_of_dvd (by omega) hdiv
    omega
  · intro e
    rw [show m / p^k % p + 1 = p by omega]

lemma digit_power (k r : ℕ) :
    (∏ i ∈ Finset.range r, (↑((i*p^k+p^k).choose (p^k)) : ZMod p)) = ↑r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ,ih,digit_increment,
      Nat.mul_div_cancel _ (pow_pos (Fact.out : p.Prime).pos _),ZMod.natCast_mod,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm]


/-- Rescaling on a finite range of digits makes each increment have
coefficient one, except where the digit is already maximal. -/
def scale (p : ℕ) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | b+1, m => ↑(m%p).factorial * scale p b (m/p)

lemma scale_nonzero (b m : ℕ) : scale p b m ≠ 0 := by
  induction b generalizing m with
  | zero => simp [scale]
  | succ b ih =>
    rw [scale]
    apply mul_ne_zero _ (ih _)
    rw [Ne,ZMod.natCast_eq_zero_iff,(Fact.out : p.Prime).dvd_factorial]
    exact Nat.not_le_of_lt (Nat.mod_lt _ (Fact.out : p.Prime).pos)

lemma scale_shift (b k m : ℕ) (hk : k < b) :
    (↑((m+p^k).choose (p^k)) : ZMod p) * scale p b m =
      if m / p^k % p = p-1 then 0 else scale p b (m+p^k) := by
  rw [digit_increment]
  have hp := (Fact.out : p.Prime).pos
  induction b generalizing m k with
  | zero => omega
  | succ b ih =>
    cases k with
    | zero =>
      rw [pow_zero,Nat.div_one]
      split
      · rename_i e
        rw [← Nat.cast_one (R := ZMod p),← Nat.cast_add,show m%p+1 = p by omega,
          ZMod.natCast_self,zero_mul]
      · have h : m%p+1 < p := by have := Nat.mod_lt m hp; omega
        have h1 : (m+1)%p = m%p+1 := by
          rw [Nat.add_mod,Nat.mod_eq_of_lt (show 1 < p by omega),Nat.mod_eq_of_lt h]
        have h2 : (m+1)/p = m/p := by
          have e := Nat.mod_add_div m p
          rw [show m+1 = (m%p+1)+p*(m/p) by omega,Nat.add_mul_div_left _ _ hp,
            Nat.div_eq_of_lt h,zero_add]
        rw [scale,scale,h1,h2,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
    | succ k =>
      have e := ih k (m/p) (by omega)
      rw [scale,scale,pow_succ',Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,
        ← Nat.div_div_eq_div_mul,mul_left_comm, e]
      split <;> simp

end DividedPowers

/-! The one-factor free resolution. Coefficients of 1,x,...,x^(q-1)
are stored in a vector. Use q=2 for an exterior generator, and q=p for a
divided power digit. The index i counts the steps below the differential. -/
namespace Periodic
variable {q : ℕ}

def up (p q r : ℕ) : (Fin q → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p) where
  toFun f i := if h : r ≤ i.val then f ⟨i.val-r,by omega⟩ else 0
  map_add' := by intros; funext i; split <;> rename_i h <;> simp [h]
  map_smul' := by intros; funext i; split <;> rename_i h <;> simp [h]

def down (p q r : ℕ) : (Fin q → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p) where
  toFun f i := if h : i.val+r < q then f ⟨i.val+r,h⟩ else 0
  map_add' := by intros; funext i; split <;> rename_i h <;> simp [h]
  map_smul' := by intros; funext i; split <;> rename_i h <;> simp [h]

def step (q i : ℕ) := if i % 2 = 0 then 1 else q-1

lemma adjacent (hq : 2 ≤ q) (i : ℕ) : step q (i+1) + step q i = q := by
  unfold step
  split_ifs <;> omega

lemma compose {a b : ℕ} (hab : a+b = q) (v : Fin q → ZMod p) :
    up p q a (up p q b v) = 0 := by
  funext i
  simp only [up,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
  split
  · rw [dite_eq_right (by omega)]
  · rfl

lemma contract {a b : ℕ} (hab : a+b = q) (v : Fin q → ZMod p) :
    up p q a (down p q a v) + down p q b (up p q b v) = v := by
  funext i
  simp only [Pi.add_apply,up,down,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · rw [dite_eq_left (by omega),dite_eq_right (show ¬(i.val+b < q) by omega),add_zero]
    exact congrArg v (Fin.ext (by simp; omega))
  · rw [dite_eq_left (by omega),dite_eq_left (by omega),zero_add]
    exact congrArg v (Fin.ext (by simp))

theorem exact_step (hq : 2 ≤ q) (i : ℕ) :
    Function.Exact (up p q (step q (i+1))) (up p q (step q i)) := by
  intro v
  constructor
  · intro h
    refine ⟨down p q (step q (i+1)) v,?_⟩
    simpa only [h,map_zero,add_zero] using contract (adjacent hq i) v
  · rintro ⟨w,rfl⟩
    exact compose ((Nat.add_comm _ _).trans (adjacent hq i)) w

theorem augmentation (hq : 2 ≤ q) (v : Fin q → ZMod p) :
    v ⟨0,by omega⟩ = 0 ↔ v ∈ Set.range (up p q (step q 0)) := by
  change _ ↔ v ∈ Set.range (up p q 1)
  constructor
  · intro h
    refine ⟨down p q 1 v,?_⟩
    funext i
    simp only [up,down,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · rw [dite_eq_left (by omega)]
      exact congrArg v (Fin.ext (by simp; omega))
    · exact h.symm.trans (congrArg v (Fin.ext (by simp; omega)))
  · rintro ⟨w,rfl⟩
    simp [up]

def exponent (q i : ℕ) := i/2*q + i%2

lemma weight_step (hq : 2 ≤ q) (i : ℕ) :
    exponent q (i+1) = exponent q i + step q i := by
  unfold exponent step
  split
  · rw [show (i+1)/2 = i/2 by omega]; omega
  · rw [show (i+1)/2 = i/2+1 by omega, Nat.add_mul,one_mul]; omega


/-- A single step for the k-th digit. At height zero it is the
transgression of the original even generator. -/
def primary (w : EvenGen p n) : ℕ → Index p n
  | 0 => .old w.val
  | k+1 => .trans w k

lemma primary_info (w : EvenGen p n) (k : ℕ) :
    lengthDeg (primary w k) = 1 ∧
    internal (primary w k) = p^k * degree p n w.val.val ∧
    ¬ repeatable (primary w k) := by
  cases k with
  | zero => exact ⟨rfl,by simp [primary,internal],fun h => h w.property⟩
  | succ k => exact ⟨rfl,rfl,id⟩

def block (w : EvenGen p n) (k i : ℕ) : List (Index p n) :=
  List.replicate (i%2) (primary w k) ++ List.replicate (i/2) (.secondary w k)

lemma block_degrees (w : EvenGen p n) (k i : ℕ) :
    ((block w k i).map lengthDeg).sum = i ∧
    ((block w k i).map internal).sum = exponent p i * (p^k * degree p n w.val.val) := by
  obtain ⟨h1,h2,_⟩ := primary_info w k
  simp only [block,List.map_append,List.map_replicate,List.sum_append,
    List.sum_replicate,smul_eq_mul,h1,h2]
  constructor
  · change i%2 * 1 + i/2 * 2 = i
    omega
  · simp only [exponent,internal,pow_succ]
    ring

lemma block_pairwise (w : EvenGen p n) (k i : ℕ) :
    (block w k i).Pairwise (fun x y => x = y → repeatable x) := by
  have e : primary w k ≠ .secondary w k := by cases k <;> simp [primary]
  rw [block,List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h <;> simp [h]
  · apply List.pairwise_replicate.mpr
    exact Or.inr (fun _ => trivial)
  · intro x hx y hy
    rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
    exact fun h => (e h).elim

lemma exterior_degrees (w : Gen p n) (h : ¬Even (degree p n w.val)) (i : ℕ) :
    let l := List.replicate i (Index.old w)
    l.Pairwise (fun x y => x = y → repeatable x) ∧
    (l.map lengthDeg).sum = i ∧
    (l.map internal).sum = exponent 2 i * degree p n w.val := by
  refine ⟨List.pairwise_replicate.mpr (Or.inr (fun _ => h)),?_⟩
  simp [lengthDeg,internal,show exponent 2 i = i by unfold exponent; omega]

end Periodic

namespace Cobar
variable {i j : ℕ}

lemma slot_degree (x : Slot p n) : n ≤ x.1 := by
  obtain ⟨d,l,h,_,_,rfl⟩ := x
  cases l with
  | nil => contradiction
  | cons w l => simp only [total,List.map_cons,List.sum_cons,degree]; omega

lemma basis_degree (x : Basis p n i j) : i*n ≤ j := by
  obtain ⟨l,rfl,rfl⟩ := x
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    have := slot_degree x
    omega

abbrev Coordinates (p n i j : ℕ) := {u : BarTerm p n (i+j) // column u = i}

def Detected (p n i j : ℕ) : Prop :=
  ∃ f : Cycles p n i j → (Coordinates p n i j → ZMod p),
    ∀ x y, f x = f y → Boundary (x.val - y.val)

lemma detected_empty (h : IsEmpty (Basis p n i j)) : Detected p n i j := by
  refine ⟨fun _ => 0, fun x y _ => ?_⟩
  have e : x.val - y.val = 0 := by ext a; exact isEmptyElim a
  rw [e]
  cases i with
  | zero => exact rfl
  | succ i => exact Submodule.zero_mem _

lemma detected_zero (hj : 0 < j) : Detected p n 0 j := by
  apply detected_empty
  refine ⟨?_⟩
  rintro ⟨l,hl,rfl⟩
  rw [List.length_eq_zero_iff.mp hl] at hj
  simp at hj

lemma detected_below (h : j < i*n) : Detected p n i j :=
  detected_empty ⟨fun x => h.not_ge (basis_degree x)⟩

section Elimination
variable {A B C T : Type} [Fact p.Prime]
open Finsupp

/-- A matching near one column. Sources are paired with a row of the
outgoing matrix. Targets are paired with a column of the incoming matrix.
For each matrix, the paired submatrix must be triangular. -/
structure Matching (D : (A →₀ ZMod p) →ₗ[ZMod p] (B →₀ ZMod p))
    (E : (B →₀ ZMod p) →ₗ[ZMod p] (C →₀ ZMod p)) (T : Type) where
  target : B → Prop
  source : B → Prop
  incoming : B → B → Prop
  outgoing : B → B → Prop
  wfIn : WellFounded incoming
  wfOut : WellFounded outgoing
  left : ∀ b, target b → ∃ a, D (single a 1) b ≠ 0 ∧
    ∀ b', target b' → b' ≠ b → D (single a 1) b' ≠ 0 → incoming b' b
  right : ∀ b, source b → ∃ c, E (single b 1) c ≠ 0 ∧
    ∀ b', source b' → b' ≠ b → E (single b' 1) c ≠ 0 → outgoing b' b
  critical : {b // ¬ target b ∧ ¬ source b} ↪ T

variable {D : (A →₀ ZMod p) →ₗ[ZMod p] (B →₀ ZMod p)}
    {E : (B →₀ ZMod p) →ₗ[ZMod p] (C →₀ ZMod p)}

def away (p : ℕ) (s : B → Prop) : Submodule (ZMod p) (B →₀ ZMod p) where
  carrier := {v | ∀ b, s b → v b = 0}
  add_mem' := by
    intro x y hx hy b hb
    rw [Finsupp.add_apply,hx b hb,hy b hb,add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro r x hx b hb
    rw [Finsupp.smul_apply,hx b hb,smul_zero]

lemma single_decomposition (v : B →₀ ZMod p) :
    ∑ b ∈ v.support, v b • single b (1 : ZMod p) = v := by
  simp only [smul_single,smul_eq_mul,mul_one]
  exact sum_single v

lemma Matching.reduce (m : Matching D E T) (v : B →₀ ZMod p) :
    v ∈ LinearMap.range D ⊔ away p m.target := by
  classical
  let S := LinearMap.range D ⊔ away p m.target
  have decomp (z : B →₀ ZMod p) (h : ∀ b ∈ z.support, single b (1 : ZMod p) ∈ S) :
      z ∈ S := by
    rw [← single_decomposition z]
    exact S.sum_mem fun b hb => S.smul_mem _ (h b hb)
  apply decomp
  intro b hbv
  clear hbv
  induction b using m.wfIn.induction with
  | h b ih =>
    by_cases hb : m.target b
    · obtain ⟨a,ha,ht⟩ := m.left b hb
      let z := D (single a 1)
      let w := z - z b • single b (1 : ZMod p)
      have hw : w ∈ S := by
        apply decomp
        intro c hc
        by_cases h : m.target c
        · have hn := mem_support_iff.mp hc
          have hne : c ≠ b := by
            rintro rfl
            simp [w] at hn
          apply ih c; apply ht c h hne
          simpa [w,single_eq_of_ne hne,z] using hn
        · apply Submodule.mem_sup_right
          intro d hd
          exact single_eq_of_ne (show d ≠ c by rintro rfl; contradiction)
      have hz : z ∈ S := Submodule.mem_sup_left (LinearMap.mem_range_self D _)
      have e := S.smul_mem (z b)⁻¹ (S.sub_mem hz hw)
      change z b ≠ 0 at ha
      simpa only [w,sub_sub_cancel,inv_smul_smul₀ ha] using e
    · apply Submodule.mem_sup_right
      intro d hd
      exact single_eq_of_ne (show d ≠ b by rintro rfl; contradiction)

lemma Matching.unique (m : Matching D E T) (v : B →₀ ZMod p)
    (hv : E v = 0) (hs : ∀ b, ¬m.source b → v b = 0) : v = 0 := by
  classical
  ext b
  change v b = 0
  induction b using m.wfOut.induction with
  | h b ih =>
    by_cases hb : m.source b
    · obtain ⟨c,hc,ht⟩ := m.right b hb
      by_contra hne
      have e : E v c = 0 := by rw [hv]; rfl
      conv_lhs at e => arg 1; rw [← single_decomposition v]
      rw [map_sum,finsetSum_apply,Finset.sum_eq_single_of_mem b (mem_support_iff.mpr hne)] at e
      · rw [map_smul,Finsupp.smul_apply,smul_eq_mul] at e
        exact mul_ne_zero hne hc e
      · intro b' hb' hbb
        have hn := mem_support_iff.mp hb'
        have h' : m.source b' := by by_contra h; exact hn (hs b' h)
        have hz : E (single b' 1) c = 0 := by
          by_contra hn'
          exact hn (ih b' (ht b' h' hbb hn'))
        rw [map_smul,Finsupp.smul_apply,hz,smul_zero]
    · exact hs b hb

theorem Matching.detect (m : Matching D E T) (h : ∀ v, E (D v) = 0) :
    ∃ f : LinearMap.ker E → (T → ZMod p),
    ∀ x y, f x = f y → x.val - y.val ∈ LinearMap.range D := by
  classical
  have reduce' (x : LinearMap.ker E) :
      ∃ v : B →₀ ZMod p, v ∈ away p m.target ∧ E v = 0 ∧
        x.val - v ∈ LinearMap.range D := by
    obtain ⟨_,⟨a,rfl⟩,v,hv,he⟩ := Submodule.mem_sup.mp (m.reduce x.val)
    have hx := LinearMap.mem_ker.mp x.property
    rw [← he,map_add,h,zero_add] at hx
    exact ⟨v,hv,hx,a,by rw [← he,add_sub_cancel_right]⟩
  choose r hr he hd using reduce'
  refine ⟨fun x => Function.extend m.critical (fun b => r x b.val) 0, ?_⟩
  intro x y e
  have eq : r x = r y := by
    apply sub_eq_zero.mp
    apply m.unique
    · rw [map_sub,he,he,sub_zero]
    intro b hb
    rw [Finsupp.sub_apply,sub_eq_zero]
    by_cases ht : m.target b
    · exact (hr x b ht).trans (hr y b ht).symm
    have t := congrFun e (m.critical ⟨b,ht,hb⟩)
    dsimp only at t
    rwa [m.critical.injective.extend_apply,m.critical.injective.extend_apply] at t
  have t := (LinearMap.range D).sub_mem (hd x) (hd y)
  rwa [eq,sub_sub_sub_cancel_right] at t

end Elimination

theorem detected_succ [Fact p.Prime]
    (m : Matching (δ p n i j) (δ p n (i+1) j) (Coordinates p n (i+1) j))
    (h : ∀ v, δ p n (i+1) j (δ p n i j v) = 0) :
    Detected p n (i+1) j := m.detect h

namespace Positions

inductive Factor (p n : ℕ) where
  | exterior (w : Gen p n) (h : ¬Even (degree p n w.val))
  | digit (w : EvenGen p n) (k : ℕ)

def factor : Index p n → Factor p n
  | .old w => if h : Even (degree p n w.val) then .digit ⟨w,h⟩ 0 else .exterior w h
  | .trans w k => .digit w (k+1)
  | .secondary w k => .digit w k

def pieces : Factor p n → ℕ → List (Index p n)
  | .exterior w _, r => List.replicate r (.old w)
  | .digit w k, r => Periodic.block w k r

def cost : Factor p n → ℕ → ℕ
  | .exterior w _, r => Periodic.exponent 2 r * degree p n w.val
  | .digit w k, r => Periodic.exponent p r * (p^k * degree p n w.val.val)

lemma info (a : Factor p n) (r : ℕ) :
    (pieces a r).Pairwise (fun x y => x = y → repeatable x) ∧
    ((pieces a r).map lengthDeg).sum = r ∧
    ((pieces a r).map internal).sum = cost a r := by
  cases a with
  | exterior w h => exact Periodic.exterior_degrees w h r
  | digit w k => exact ⟨Periodic.block_pairwise w k r, Periodic.block_degrees w k r⟩

lemma factor_eq {a : Factor p n} {r : ℕ} {x : Index p n} (h : x ∈ pieces a r) :
    factor x = a := by
  cases a with
  | exterior w hw =>
    rw [(List.mem_replicate.mp h).2]
    simp [factor,hw]
  | digit w k =>
    simp only [pieces,Periodic.block,List.mem_append,List.mem_replicate] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · cases k with
      | zero => simp [Periodic.primary,factor,w.property]
      | succ k => rfl
    · rfl

abbrev Counts (p n : ℕ) := Factor p n →₀ ℕ

def gather (f : Counts p n) (s : Finset (Factor p n)) : Multiset (Index p n) :=
  ∑ a ∈ s, (pieces a (f a) : Multiset (Index p n))

lemma belongs {f : Counts p n} {s : Finset (Factor p n)} {x : Index p n}
    (h : x ∈ gather f s) : factor x ∈ s := by
  obtain ⟨a,ha,hx⟩ := Multiset.mem_sum.mp h
  rwa [factor_eq (Multiset.mem_coe.mp hx)]

lemma valid (f : Counts p n) (s : Finset (Factor p n)) :
    (gather f s).Pairwise (fun x y => x = y → repeatable x) ∧
    ((gather f s).map lengthDeg).sum = ∑ a ∈ s, f a ∧
    ((gather f s).map internal).sum = ∑ a ∈ s, cost a (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨[],by simp [gather],by simp⟩,by simp [gather]⟩
  | @insert a s ha ih =>
    obtain ⟨⟨l,hl,hpair⟩,hlen,hint⟩ := ih
    have e : gather f (insert a s) = (pieces a (f a) : Multiset _) + gather f s :=
      Finset.sum_insert ha
    rw [e]
    obtain ⟨hp,hd,hi⟩ := info a (f a)
    refine ⟨⟨pieces a (f a) ++ l, by rw [hl,Multiset.coe_add],?_⟩,?_⟩
    · rw [List.pairwise_append]
      refine ⟨hp,hpair,?_⟩
      rintro x hx y hy rfl
      have h : x ∈ gather f s := hl.symm ▸ Multiset.mem_coe.mpr hy
      exact (ha ((factor_eq hx) ▸ belongs h)).elim
    · simp [Multiset.map_add,hlen,hint,hd,hi,Finset.sum_insert ha]

open Classical in
lemma recover (f : Counts p n) (a : Factor p n) :
    (((gather f f.support).filter (fun x => factor x = a)).map lengthDeg).sum = f a := by
  by_cases h : a ∈ f.support
  · have e : gather f f.support = (pieces a (f a) : Multiset _) + gather f (f.support.erase a) :=
      (Finset.add_sum_erase _ _ h).symm
    rw [e,Multiset.filter_add,Multiset.filter_eq_self.mpr
      (fun _ hx => factor_eq (Multiset.mem_coe.mp hx)),Multiset.filter_eq_nil.mpr
        (fun x hx he => (Finset.mem_erase.mp (belongs hx)).1 he),add_zero]
    simpa using (info a (f a)).2.1
  · rw [(Multiset.filter_eq_nil (p := fun x : Index p n => factor x = a)).mpr (fun x hx he => h (he ▸ belongs hx)),
        Finsupp.notMem_support_iff.mp h]
    simp

abbrev At (p n i j : ℕ) := {f : Counts p n //
  (∑ a ∈ f.support, f a) = i ∧ (∑ a ∈ f.support, cost a (f a)) = j}

def encodeCounts : At p n i j ↪ Coordinates p n i j where
  toFun f := by
    obtain ⟨hp,hd,hi⟩ := valid f.val f.val.support
    exact ⟨⟨gather f.val f.val.support,hp,by
      unfold barDegree
      rw [Multiset.sum_map_add,hi,hd,f.property.1,f.property.2,add_comm]⟩,hd.trans f.property.1⟩
  inj' := by
    intro f g e
    have h : gather f.val f.val.support = gather g.val g.val.support :=
      congrArg (fun u : Coordinates p n i j => u.val.val) e
    apply Subtype.ext
    ext a
    rw [← recover f.val a,← recover g.val a,h]

end Positions

section Unshuffle
variable {G : Type} [AddCommGroup G]

abbrev Letters := List Word

def unshuffle (p n : ℕ) (l : Letters) (f : Letters → Letters → ℕ → G) : G :=
  ((splits p n l).map fun t => f t.1 t.2.1 t.2.2).sum

lemma split_info {a b l : Letters} {e : ℕ} (h : (a,b,e) ∈ splits p n l) :
    a.Sublist l ∧ b.Sublist l ∧ total p n l = total p n a + total p n b := by
  induction l generalizing a b e with
  | nil =>
    simp [splits] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [total]
  | cons w l ih =>
    obtain ⟨⟨u,v,k⟩,ht,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨ha,hb,hd⟩ := ih ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hx
    rcases hx with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · refine ⟨ha.cons_cons _,hb.cons _,?_⟩
      simp only [total,List.map_cons,List.sum_cons] at *
      omega
    · refine ⟨ha.cons _,hb.cons_cons _,?_⟩
      simp only [total,List.map_cons,List.sum_cons] at *
      omega

lemma unshuffle_congr {l : Letters} {f g : Letters → Letters → ℕ → G}
    (h : ∀ a b e, (a,b,e) ∈ splits p n l → f a b e = g a b e) :
    unshuffle p n l f = unshuffle p n l g := by
  unfold unshuffle
  exact congrArg List.sum (List.map_congr_left fun ⟨a,b,e⟩ => h a b e)

lemma unshuffle_cons (w : Word) (l : Letters) (f : Letters → Letters → ℕ → G) :
    unshuffle p n (w :: l) f =
    unshuffle p n l (fun a b e => f (w::a) b e) +
    unshuffle p n l (fun a b e => f a (w::b) (e + degree p n w * total p n a)) := by
  unfold unshuffle
  rw [splits]
  induction splits p n l with
  | nil => simp
  | cons t l ih =>
    rcases t with ⟨a,b,e⟩
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,ih]
    abel

lemma unshuffle_add (l : Letters) (f g : Letters → Letters → ℕ → G) :
    unshuffle p n l (fun a b e => f a b e + g a b e) =
      unshuffle p n l f + unshuffle p n l g := by
  unfold unshuffle
  induction splits p n l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    abel

/-- Splitting a factor into three slots has the same signed multiplicities
for either association. The test function can retain the entire exponent. -/
lemma coassoc (l : Letters) (f : Letters → Letters → Letters → ℕ → G) :
    unshuffle p n l (fun u c e =>
      unshuffle p n u (fun a b k => f a b c (e+k))) =
    unshuffle p n l (fun a v e =>
      unshuffle p n v (fun b c k => f a b c (e+k))) := by
  induction l generalizing f with
  | nil => simp [unshuffle,splits]
  | cons w l ih =>
    rw [unshuffle_cons,unshuffle_cons (f := fun a v e =>
      unshuffle p n v (fun b c k => f a b c (e+k)))]
    simp only [unshuffle_cons,unshuffle_add,← add_assoc]
    rw [ih (fun a b c k => f (w::a) b c k)]
    congr 1
    · have t := ih (fun a b c k => f a (w::b) c (k + degree p n w * total p n a))
      simp only [add_assoc] at t ⊢
      rw [t]
      apply congrArg (_ + ·)
      apply unshuffle_congr
      intro a v e _
      apply unshuffle_congr
      intro b c k _
      congr 1
      omega
    · refine Eq.trans ?_ ((ih (fun a b c k =>
        f a b (w::c) (k + degree p n w * (total p n a + total p n b)))).trans ?_)
      · apply unshuffle_congr
        intro u c e _
        apply unshuffle_congr
        intro a b k h
        rw [(split_info h).2.2]
        congr 1
        omega
      · apply unshuffle_congr
        intro a v e _
        apply unshuffle_congr
        intro b c k _
        congr 1
        ring

def liftPair (p n : ℕ) (f : Slot p n → Slot p n → ℕ → G)
    (a b : Letters) (e : ℕ) : G :=
  match pack p n a, pack p n b with
  | some u,some v => f u v e
  | _,_ => 0

def cut (x : Slot p n) (f : Slot p n → Slot p n → ℕ → G) :=
  unshuffle p n x.2.val (liftPair p n f)

lemma pack_valid {x : Slot p n} {a : Letters} (ha : a.Sublist x.2.val) (hne : a ≠ []) :
    ∃ u : Slot p n, pack p n a = some u ∧ u.2.val = a ∧ u.1 = total p n a := by
  have h := x.2.property
  have hv : a ≠ [] ∧ (∀ w ∈ a, admissible p w ∧ strict p n w) ∧ a.Pairwise (ordered p n) :=
    ⟨hne, fun w hw => h.2.1 w (ha.subset hw), h.2.2.1.sublist ha⟩
  unfold pack
  rw [dite_eq_left hv]
  exact ⟨_,rfl,rfl,rfl⟩

@[simp] lemma pack_nil : pack p n [] = none := by simp [pack]

lemma cut_congr {x : Slot p n} {f g : Slot p n → Slot p n → ℕ → G}
    (h : ∀ u v e, x.1 = u.1 + v.1 → f u v e = g u v e) : cut x f = cut x g := by
  apply unshuffle_congr
  intro a b e he
  obtain ⟨ha,hb,hd⟩ := split_info he
  by_cases h1 : a = []
  · simp [liftPair,h1]
  by_cases h2 : b = []
  · simp [liftPair,h2]
  obtain ⟨u,hu,_,du⟩ := pack_valid ha h1
  obtain ⟨v,hv,_,dv⟩ := pack_valid hb h2
  simp only [liftPair,hu,hv]
  apply h
  rw [du,dv,← hd,x.2.property.2.2.2]

def liftTriple (p n : ℕ) (f : Slot p n → Slot p n → Slot p n → ℕ → G)
    (a b c : Letters) (e : ℕ) : G :=
  match pack p n a, pack p n b, pack p n c with
  | some u,some v,some w => f u v w e
  | _,_,_ => 0

lemma cut_assoc (x : Slot p n) (f : Slot p n → Slot p n → Slot p n → ℕ → G) :
    cut x (fun u c e => cut u (fun a b k => f a b c (e+k))) =
    cut x (fun a v e => cut v (fun b c k => f a b c (e+k))) := by
  refine Eq.trans ?_ ((coassoc (p := p) (n := n) x.2.val (liftTriple p n f)).trans ?_)
  · apply unshuffle_congr
    intro u c e he
    by_cases h : u = []
    · simp [h,unshuffle,splits,liftPair,liftTriple]
    obtain ⟨v,hv,r,_⟩ := pack_valid (split_info he).1 h
    cases hc : pack p n c with
    | none =>
      simp only [liftPair,hv,hc]
      unfold unshuffle
      induction splits p n u with
      | nil => simp
      | cons t l ih =>
        rw [List.map_cons,List.sum_cons,← ih,add_zero]
        simp only [liftTriple,hc]
        split <;> simp_all
    | some w =>
      simp only [liftPair,hv,hc,cut,r]
      apply unshuffle_congr
      intro a b k _
      simp only [liftPair,liftTriple,hc]
      split <;> simp_all
  · apply unshuffle_congr
    intro a v e he
    by_cases h : v = []
    · simp [h,unshuffle,splits,liftPair,liftTriple]
    obtain ⟨u,hu,r,_⟩ := pack_valid (split_info he).2.1 h
    cases ha : pack p n a with
    | none => simp [liftPair,liftTriple,ha,unshuffle]
    | some w =>
      simp only [liftPair,hu,ha,cut,r]
      apply unshuffle_congr
      intro b c k _
      simp only [liftPair,liftTriple,ha]
      split <;> simp_all

lemma map_cut {H : Type} [AddCommGroup H] (φ : G →+ H) (x : Slot p n)
    (f : Slot p n → Slot p n → ℕ → G) :
    φ (cut x f) = cut x (fun a b e => φ (f a b e)) := by
  unfold cut unshuffle
  rw [map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,b,e⟩ _
  simp only [Function.comp_apply,liftPair]
  split <;> simp

lemma cut_sub (x : Slot p n) (f g : Slot p n → Slot p n → ℕ → G) :
    cut x (fun a b e => f a b e - g a b e) = cut x f - cut x g := by
  unfold cut unshuffle
  induction splits p n x.2.val with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [liftPair]
    split <;> abel

def walk : List (Slot p n) → (List (Slot p n) → ℕ → G) → G
  | [], _ => 0
  | x :: xs, f => cut x (fun a b e => f (a::b::xs) e) -
      walk xs (fun l e => f (x::l) e)

lemma walk_sub (xs : List (Slot p n)) (f g : List (Slot p n) → ℕ → G) :
    walk xs (fun l e => f l e - g l e) = walk xs f - walk xs g := by
  induction xs generalizing f g with
  | nil => simp [walk]
  | cons x xs ih =>
    simp only [walk,cut_sub,ih]
    abel

lemma cut_walk (x : Slot p n) (xs : List (Slot p n))
    (f : Slot p n → Slot p n → ℕ → List (Slot p n) → ℕ → G) :
    cut x (fun a b e => walk xs (f a b e)) =
      walk xs (fun l k => cut x (fun a b e => f a b e l k)) := by
  let φ : (List (Slot p n) → ℕ → G) →+ G :=
    AddMonoidHom.mk' (walk xs) (by
      intro f g
      have h := walk_sub xs (f+g) g
      simp only [Pi.add_apply,add_sub_cancel_right] at h
      exact (eq_sub_iff_add_eq.mp h).symm)
  refine (map_cut φ x f).symm.trans ?_
  change walk xs _ = _
  congr 1
  funext l k
  exact map_cut (AddMonoidHom.mk' (fun u : List (Slot p n) → ℕ → G => u l k)
    (by intros; rfl)) x f

lemma walk_twice (xs : List (Slot p n)) (f : List (Slot p n) → ℕ → G) :
    walk xs (fun l e => walk l (fun t k => f t (e+k))) = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [walk,cut_sub,walk_sub]
    rw [cut_assoc x (fun a b c k => f (a::b::c::xs) k),
      ih (fun t k => f (x::t) k)]
    rw [cut_walk x xs (fun a b e l k => f (a::b::l) (e+k))]
    simp only [Nat.add_comm]
    abel

lemma map_walk {H : Type} [AddCommGroup H] (φ : G →+ H)
    (xs : List (Slot p n)) (f : List (Slot p n) → ℕ → G) :
    φ (walk xs f) = walk xs (fun t e => φ (f t e)) := by
  induction xs generalizing f with
  | nil => simp [walk]
  | cons x xs ih => rw [walk,map_sub,map_cut,ih,walk]

lemma walk_congr (xs : List (Slot p n)) {f g : List (Slot p n) → ℕ → G}
    (h : ∀ t e, t.length = xs.length+1 →
      (t.map Sigma.fst).sum = (xs.map Sigma.fst).sum → f t e = g t e) :
    walk xs f = walk xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [walk,walk]
    congr 1
    · apply cut_congr
      intro a b e he
      apply h <;> simp [he,add_assoc]
    · apply ih
      intro t e ht hs
      apply h <;> simp [ht,hs]
end Unshuffle

lemma scan_walk (pre xs : List (Slot p n)) :
    scan i j pre xs = walk xs (fun t e => term (i+1) j (pre ++ t) (pre.length+1+e)) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    rw [scan,ih,walk,sub_eq_add_neg]
    congr 1
    · rw [← show ∀ v : V p n (i+1) j, (-AddMonoidHom.id _ : V p n (i+1) j →+ V p n (i+1) j) v = -v
        from fun _ => rfl, map_walk]
      apply walk_congr
      intro t e _ _
      simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
        show pre.length + 1 + 1 + e = pre.length + 1 + e + 1 by omega,term]
      change _ = -_
      split <;> simp [pow_succ]

lemma delta_term (xs : List (Slot p n)) (h : xs.length = i) (s : (xs.map Sigma.fst).sum = j)
    (r : ℕ) : δ p n i j (term i j xs r) =
    walk xs (fun t e => term (i+1) j t (r+(1+e))) := by
  rw [term,dite_eq_left ⟨h,s⟩,δ,Finsupp.linearCombination_single,scan_walk]
  let φ : V p n (i+1) j →+ V p n (i+1) j :=
    AddMonoidHom.mk' (fun z => (-1 : ZMod p)^r • z) (smul_add _)
  refine (map_walk φ xs _).trans ?_
  apply walk_congr
  intro t e _ _
  change (-1 : ZMod p)^r • term (i+1) j t (1+e) = _
  unfold term
  split <;> simp [Finsupp.smul_single,pow_add]

lemma delta_square (z : V p n i j) : δ p n (i+1) j (δ p n i j z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single x r =>
    rw [show δ p n i j (Finsupp.single x r) = r • scan i j [] x.val from
      Finsupp.linearCombination_single _ _ _ ,map_smul,scan_walk]
    suffices h : δ p n (i+1) j (walk x.val (fun t e => term (i+1) j t (1+e))) = 0 by
      simpa using congrArg (r • ·) h
    refine (map_walk (δ p n (i+1) j).toAddMonoidHom x.val _).trans ?_
    refine Eq.trans ?_ (walk_twice x.val (fun t e => term (i+2) j t (2+e)))
    apply walk_congr
    intro t e ht hs
    rw [x.property.1] at ht
    rw [x.property.2] at hs
    change δ p n (i+1) j (term (i+1) j t (1+e)) = _
    rw [delta_term t ht hs]
    apply walk_congr
    intro u k _ _
    rw [show 1+e+(1+k) = 2+(e+k) by omega]


theorem detect_of_matching (h : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ n, 0 < n →
    ∀ i j : ℕ, 2*n+1 < i+1+j → (i+1)*n ≤ j →
    Nonempty (Matching (δ p n i j) (δ p n (i+1) j) (Positions.At p n (i+1) j))) :
    DetectSpec := by
  intro p hp ho n hn i j hd
  let : Fact p.Prime := ⟨hp⟩
  cases i with
  | zero => exact detected_zero (by omega)
  | succ i =>
    by_cases he : (i+1)*n ≤ j
    · obtain ⟨m⟩ := h p ho n hn i j hd he
      exact detected_succ { m with critical := m.critical.trans Positions.encodeCounts } delta_square
    · exact detected_below (lt_of_not_ge he)


section Digits
variable {G : Type} [AddCommGroup G]

lemma pascal_sum (r : ℕ) (g : ℕ → G) :
    (∑ k ∈ Finset.range (r+1+1), (r+1).choose k • g k) =
      (∑ k ∈ Finset.range (r+1), r.choose k • g (k+1)) +
      ∑ k ∈ Finset.range (r+1), r.choose k • g k := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ',add_smul,Finset.sum_add_distrib,add_assoc]
  congr 1
  rw [Finset.sum_range_succ _ r]
  simp only [Nat.choose_succ_self,zero_smul,add_zero,Nat.choose_zero_right]
  rw [Finset.sum_range_succ' (fun k => r.choose k • g k) r,Nat.choose_zero_right]

lemma unshuffle_replicate (w : Word) (hw : Even (degree p n w)) (l : Letters)
    (r : ℕ) (f : Letters → Letters → ℕ → G)
    (hf : ∀ a b e, f a b (e+2) = f a b e) :
    unshuffle p n (List.replicate r w ++ l) f =
    ∑ k ∈ Finset.range (r+1), r.choose k • unshuffle p n l (fun a b e =>
      f (List.replicate k w ++ a) (List.replicate (r-k) w ++ b)
        (e + (r-k) * degree p n w * total p n a)) := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,unshuffle_cons,pascal_sum]
    congr 1
    · rw [ih _ (by intro a b e; apply hf)]
      simp only [Nat.succ_sub_succ_eq_sub,List.replicate_succ,List.cons_append]
    · rw [ih _ (by
        intro a b e
        rw [add_right_comm]
        apply hf)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkr := Finset.mem_range.mp hk
      rw [show r+1-k = (r-k)+1 by omega,List.replicate_succ]
      congr 1
      apply unshuffle_congr
      intro a b e _
      have he : ∀ z t, f (List.replicate k w ++ a) (w :: (List.replicate (r-k) w ++ b))
          (z + 2*t) = f (List.replicate k w ++ a) (w :: (List.replicate (r-k) w ++ b)) z := by
        intro z t
        induction t with
        | zero => simp
        | succ t ih' => rw [Nat.mul_succ,← add_assoc,hf,ih']
      have ht : total p n (List.replicate k w ++ a) = k * degree p n w + total p n a := by
        simp [total]
      obtain ⟨d,hd⟩ := hw
      rw [ht,show e + (r-k)*degree p n w*total p n a +
          degree p n w*(k*degree p n w + total p n a) =
          e + (r-k+1)*degree p n w*total p n a + 2*(d*k*degree p n w) by rw [hd]; ring]
      exact he _ _

/-- An entire p-power of an even word is a single primitive letter for
the unshuffle, also in the presence of a remaining ordered suffix. -/
lemma unshuffle_digit [Fact p.Prime] [Module (ZMod p) G] (w : Word)
    (hw : Even (degree p n w)) (l : Letters) (s : ℕ)
    (f : Letters → Letters → ℕ → G) (hf : ∀ a b e, f a b (e+2) = f a b e) :
    unshuffle p n (List.replicate (p^s) w ++ l) f =
    unshuffle p n l (fun a b e => f (List.replicate (p^s) w ++ a) b e) +
    unshuffle p n l (fun a b e =>
      f a (List.replicate (p^s) w ++ b) (e + p^s * degree p n w * total p n a)) := by
  rw [unshuffle_replicate w hw l _ f hf,Finset.sum_range_succ,add_comm]
  have hp := (Fact.out : Nat.Prime p)
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (pow_pos hp.pos s))]
  · simp
  · intro k hk hk0
    have hz : ((↑((p^s).choose k)) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff ..).mpr
        (hp.dvd_choose_pow hk0 (Finset.mem_range.mp hk).ne)
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),hz,zero_smul]

open Positions

def expand : Factor p n → Letters
  | .exterior w _ => [w.val]
  | .digit w k => List.replicate (p^k) w.val.val

def decode (xs : List (Factor p n)) := xs.flatMap expand

def atomSum : List (Factor p n) →
    (List (Factor p n) → List (Factor p n) → ℕ → G) → G
  | [], f => f [] [] 0
  | x::xs, f =>
    atomSum xs (fun a b e => f (x::a) b e) +
    atomSum xs (fun a b e => f a (x::b) (e + total p n (expand x) * total p n (decode a)))

lemma unshuffle_atom [Fact p.Prime] [Module (ZMod p) G] (x : Factor p n)
    (l : Letters) (f : Letters → Letters → ℕ → G)
    (hf : ∀ a b e, f a b (e+2) = f a b e) :
    unshuffle p n (expand x ++ l) f =
    unshuffle p n l (fun a b e => f (expand x ++ a) b e) +
    unshuffle p n l (fun a b e =>
      f a (expand x ++ b) (e + total p n (expand x) * total p n a)) := by
  cases x with
  | exterior w _ => simpa [expand,total] using unshuffle_cons (p := p) (n := n) w.val l f
  | digit w k => simpa [expand,total] using unshuffle_digit w.val.val w.property l k f hf

lemma unshuffle_decode [Fact p.Prime] [Module (ZMod p) G] (xs : List (Factor p n))
    (f : Letters → Letters → ℕ → G) (hf : ∀ a b e, f a b (e+2) = f a b e) :
    unshuffle p n (decode xs) f =
    atomSum xs (fun a b e => f (decode a) (decode b) e) := by
  induction xs generalizing f with
  | nil => simp [unshuffle,splits,decode,atomSum]
  | cons x xs ih =>
    rw [show decode (x::xs) = expand x ++ decode xs by simp [decode],
      unshuffle_atom x _ f hf,atomSum]
    rw [ih _ (by intro a b e; apply hf),ih _ (by intro a b e; rw [add_right_comm]; apply hf)]
    simp [decode]


lemma atomSum_witness (xs : List (Factor p n))
    (f : List (Factor p n) → List (Factor p n) → ℕ → G)
    (h : atomSum xs f ≠ 0) :
    ∃ a b e, a.Sublist xs ∧ b.Sublist xs ∧ (a ++ b).Perm xs ∧ f a b e ≠ 0 := by
  induction xs generalizing f with
  | nil => exact ⟨[],[],0,.refl _,.refl _,.refl _,h⟩
  | cons x xs ih =>
    rw [atomSum] at h
    by_cases h1 : atomSum xs (fun a b e => f (x::a) b e) = 0
    · rw [h1,zero_add] at h
      obtain ⟨a,b,e,ha,hb,hp,he⟩ := ih _ h
      exact ⟨a,x::b,_,ha.cons _,hb.cons_cons _,
        List.perm_middle.trans (hp.cons x),he⟩
    · obtain ⟨a,b,e,ha,hb,hp,he⟩ := ih _ h1
      exact ⟨x::a,b,e,ha.cons_cons _,hb.cons _,hp.cons x,he⟩

lemma pack_some {a : Letters} {u : Slot p n} (h : pack p n a = some u) :
    u.2.val = a := by
  unfold pack at h
  split at h
  · cases h; rfl
  · contradiction

lemma cut_witness [Fact p.Prime] [Module (ZMod p) G] {x : Slot p n}
    (xs : List (Factor p n)) (hx : decode xs = x.2.val)
    (f : Slot p n → Slot p n → ℕ → G) (hf : ∀ a b e, f a b (e+2) = f a b e)
    (h : cut x f ≠ 0) :
    ∃ a b e u v, a.Sublist xs ∧ b.Sublist xs ∧ (a ++ b).Perm xs ∧
      decode a = u.2.val ∧ decode b = v.2.val ∧ f u v e ≠ 0 := by
  unfold cut at h
  have hh : ∀ a b e, liftPair p n f a b (e+2) = liftPair p n f a b e := by
    intro a b e
    unfold liftPair
    split <;> simp [hf]
  rw [← hx,unshuffle_decode xs _ hh] at h
  obtain ⟨a,b,e,ha,hb,hp,he⟩ := atomSum_witness xs _ h
  simp only [liftPair] at he
  split at he
  · rename_i u v hu hv
    exact ⟨a,b,e,u,v,ha,hb,hp,(pack_some hu).symm,(pack_some hv).symm,he⟩
  · contradiction

end Digits

open Positions

/-- A possible matrix entry lies over an occurrence split of the digit
letters, preserving the order in each output slot. -/
def SplitsInto (x u v : Slot p n) : Prop :=
  ∀ xs : List (Factor p n), decode xs = x.2.val →
    ∃ a b, a.Sublist xs ∧ b.Sublist xs ∧ (a ++ b).Perm xs ∧
      decode a = u.2.val ∧ decode b = v.2.val

lemma scan_witness [Fact p.Prime] (pre xs : List (Slot p n)) (y : Basis p n (i+1) j)
    (h : scan i j pre xs y ≠ 0) :
    ∃ l x r u v, xs = l ++ x::r ∧ y.val = pre ++ l ++ u::v::r ∧ SplitsInto x u v := by
  induction xs generalizing pre with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    rw [scan,Finsupp.add_apply] at h
    by_cases ht : scan i j (pre ++ [x]) xs y = 0
    · rw [ht,add_zero] at h
      let f := fun u v : Slot p n => fun e =>
        term (i+1) j (pre ++ u::v::xs) (pre.length+1+e) y
      have hc : cut x f ≠ 0 := by
        have h' : (Finsupp.lapply y : V p n (i+1) j →ₗ[ZMod p] ZMod p)
            (cut x (fun u v e => term (i+1) j (pre ++ u::v::xs) (pre.length+1+e))) ≠ 0 := h
        rwa [show cut x f = _ from (map_cut
          (Finsupp.lapply y : V p n (i+1) j →ₗ[ZMod p] ZMod p).toAddMonoidHom x
          (fun u v e => term (i+1) j (pre ++ u::v::xs) (pre.length+1+e))).symm]
      have hf : ∀ a b e, f a b (e+2) = f a b e := by
        intro a b e
        simp only [f,term,← add_assoc]
        split <;> simp [pow_add]
      have get (a b : Slot p n) (e : ℕ) (he : f a b e ≠ 0) :
          y.val = pre ++ a::b::xs := by
        unfold f term at he
        split at he
        · by_contra hn
          exact he (Finsupp.single_eq_of_ne (fun heq => hn (congrArg Subtype.val heq)))
        · contradiction
      obtain ⟨u,v,e,he⟩ : ∃ u v e, f u v e ≠ 0 := by
        by_contra! hz
        apply hc
        unfold cut unshuffle
        have hl (t : Letters × Letters × ℕ) : liftPair p n f t.1 t.2.1 t.2.2 = 0 := by
          unfold liftPair
          split <;> simp [hz]
        simp [hl]
      refine ⟨[],x,xs,u,v,rfl,by simpa using get u v e he,?_⟩
      intro t hdec
      obtain ⟨a,b,k,u',v',ha,hb,hp,hu,hv,hk⟩ := cut_witness t hdec f hf hc
      have eq := List.append_cancel_left ((get u v e he).symm.trans (get u' v' k hk))
      cases eq
      exact ⟨a,b,ha,hb,hp,hu,hv⟩
    · obtain ⟨l,z,r,u,v,he,hy,hs⟩ := ih _ ht
      exact ⟨x::l,z,r,u,v,by simp [he],by simpa using hy,hs⟩

lemma delta_witness [Fact p.Prime] (x : Basis p n i j) (y : Basis p n (i+1) j)
    (h : δ p n i j (Finsupp.single x 1) y ≠ 0) :
    ∃ l z r u v, x.val = l ++ z::r ∧ y.val = l ++ u::v::r ∧ SplitsInto z u v := by
  rw [δ,Finsupp.linearCombination_single,one_smul] at h
  simpa using scan_witness [] x.val y h


section Pivot
variable {G : Type} [AddCommGroup G]

lemma unshuffle_empty_left (l : Letters) (f : Letters → Letters → ℕ → G)
    (h : ∀ a b e, a.Sublist l → a ≠ [] → f a b e = 0) :
    unshuffle p n l f = f [] l 0 := by
  induction l generalizing f with
  | nil => simp [unshuffle,splits]
  | cons w l ih =>
    rw [unshuffle_cons,ih _ (fun a b e ha _ => h _ _ _ (ha.cons_cons w) (by simp)),
      ih _ (fun a b e ha hn => h _ _ _ (ha.cons w) hn)]
    rw [h _ _ _ ((List.nil_sublist _).cons_cons w) (by simp)]
    simp [total]

lemma prefix_coefficient (w : Word) (hw : Even (degree p n w)) (l : Letters)
    (hl : w ∉ l) (r m : ℕ) (hm : m ≤ r) (f : Letters → Letters → ℕ → G)
    (hf : ∀ a b e, f a b (e+2) = f a b e)
    (ht : ∀ a b e, a ≠ List.replicate m w → f a b e = 0) :
    unshuffle p n (List.replicate r w ++ l) f =
      r.choose m • f (List.replicate m w) (List.replicate (r-m) w ++ l) 0 := by
  have zero (k : ℕ) (a b : Letters) (e : ℕ) (ha : a.Sublist l) (hne : a ≠ []) :
      f (List.replicate k w ++ a) b e = 0 := by
    apply ht
    intro h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
    have hx' : x ∈ List.replicate m w := h ▸ List.mem_append_right _ hx
    exact hl ((List.mem_replicate.mp hx').2 ▸ ha.subset hx)
  rw [unshuffle_replicate w hw l r f hf,
    Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · rw [unshuffle_empty_left _ _ (fun a b e ha hn => zero _ _ _ _ ha hn)]
    simp [total]
  · intro k hk hkm
    rw [unshuffle_empty_left _ _ (fun a b e ha hn => zero _ _ _ _ ha hn),
      ht _ _ _ (fun he => hkm (by simpa using congrArg List.length he)),smul_zero]

lemma pivot_coefficient (w : Word) (l : Letters) (hl : w ∉ l)
    (r m : ℕ) (hr : Even (degree p n w) ∨ r = 1) (hp : 0 < m) (hm : m ≤ r)
    (f : Letters → Letters → ℕ → G)
    (hf : ∀ a b e, f a b (e+2) = f a b e)
    (ht : ∀ a b e, a ≠ List.replicate m w → f a b e = 0) :
    unshuffle p n (List.replicate r w ++ l) f =
      r.choose m • f (List.replicate m w) (List.replicate (r-m) w ++ l) 0 := by
  rcases hr with hw | rfl
  · exact prefix_coefficient w hw l hl r m hm f hf ht
  have : m = 1 := by omega
  subst m
  simp only [List.replicate_one,List.singleton_append,Nat.sub_self,List.replicate_zero,
    List.nil_append,Nat.choose_self,one_smul] at *
  rw [unshuffle_cons,unshuffle_empty_left,unshuffle_empty_left]
  · rw [ht [] _ _ (by simp),add_zero]
  · intro a b e ha _
    apply ht
    rintro rfl
    exact hl (ha.subset (by simp))
  · intro a b e _ hn
    apply ht
    simp [hn]

lemma choose_pivot [Fact p.Prime] (k r m : ℕ) (hm : m ≤ r / p^k % p) :
    (↑(r.choose (m*p^k)) : ZMod p) ≠ 0 := by
  have e : (↑(r.choose (m*p^k)) : ZMod p) = ↑((r / p^k).choose m) := by
    clear hm
    induction k generalizing r with
    | zero => simp
    | succ k ih =>
      rw [ZMod.natCast_eq_natCast_iff]
      apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
      rw [pow_succ,← Nat.mul_assoc,Nat.mul_mod_left,
        Nat.mul_div_cancel _ (Fact.out : p.Prime).pos,Nat.choose_zero_right,one_mul,
        Nat.mul_comm (p^k) p,← Nat.div_div_eq_div_mul]
      exact (ZMod.natCast_eq_natCast_iff ..).mp (ih _)
  have hp := (Fact.out : p.Prime)
  have hlt := Nat.mod_lt (r / p^k) hp.pos
  rw [e, (ZMod.natCast_eq_natCast_iff ..).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := r / p^k) (k := m)),
    Nat.mod_eq_of_lt (hm.trans_lt hlt),Nat.div_eq_of_lt (hm.trans_lt hlt),
    Nat.choose_zero_right,mul_one,Ne,ZMod.natCast_eq_zero_iff]
  intro h
  have hd := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h m.factorial) (r / p^k % p - m).factorial
  rw [Nat.choose_mul_factorial_mul_factorial hm,hp.dvd_factorial] at hd
  omega
end Pivot

open Classical in
lemma eval_term (y : Basis p n i j) (t : List (Slot p n)) (e : ℕ) :
    term i j t e y = if y.val = t then (-1 : ZMod p)^e else 0 := by
  classical
  by_cases h : y.val = t
  · subst t
    rw [term,dite_eq_left y.property,ite_eq_left rfl,Finsupp.single_eq_same]
  · rw [ite_eq_right h,term]
    split
    · exact Finsupp.single_eq_of_ne (fun he => h (congrArg Subtype.val he))
    · rfl

lemma scan_apply (pre : List (Slot p n)) (x : Slot p n) (xs : List (Slot p n))
    (y : Basis p n (i+1) j) :
    scan i j pre (x::xs) y =
    cut x (fun a b e => term (i+1) j (pre ++ a::b::xs) (pre.length+1+e) y) +
    scan i j (pre ++ [x]) xs y := by
  rw [scan,Finsupp.add_apply]
  exact congrArg (· + _) (map_cut
    (Finsupp.lapply y : V p n (i+1) j →ₗ[ZMod p] ZMod p).toAddMonoidHom x
    (fun a b e => term (i+1) j (pre ++ a::b::xs) (pre.length+1+e)))

lemma scan_skip (hn : 0 < n) (pre mid : List (Slot p n)) (xs ys : List (Slot p n))
    (y : Basis p n (i+1) j) (hy : y.val = pre ++ mid ++ ys) :
    scan i j pre (mid ++ xs) y = scan i j (pre ++ mid) xs y := by
  induction mid generalizing pre with
  | nil => simp
  | cons x mid ih =>
    rw [List.cons_append,scan_apply,ih (pre ++ [x]) (by simpa using hy)]
    have hz : cut x (fun _ _ _ => (0 : ZMod p)) = 0 := by
      unfold cut unshuffle
      have hl (t : Letters × Letters × ℕ) :
          liftPair p n (fun _ _ _ => (0 : ZMod p)) t.1 t.2.1 t.2.2 = 0 := by
        unfold liftPair
        split <;> rfl
      simp [hl]
    rw [cut_congr (g := fun _ _ _ => (0 : ZMod p)) (by
      intro a b e he
      have ha : x ≠ a := by
        rintro rfl
        have := slot_degree b
        omega
      rw [eval_term]
      split
      · rename_i ht
        simp [hy,ha] at ht
      · rfl),hz,zero_add]
    simp

open Classical in
lemma delta_pivot [Fact p.Prime] (hn : 0 < n)
    (x : Basis p n i j) (y : Basis p n (i+1) j)
    (pre xs : List (Slot p n)) (z u v : Slot p n)
    (hx : x.val = pre ++ z::xs) (hy : y.val = pre ++ u::v::xs)
    (w : Word) (l : Letters) (hl : w ∉ l) (r m : ℕ)
    (hr : Even (degree p n w) ∨ r = 1) (hpos : 0 < m) (hm : m ≤ r)
    (hz : z.2.val = List.replicate r w ++ l)
    (hu : u.2.val = List.replicate m w)
    (hv : v.2.val = List.replicate (r-m) w ++ l) :
    δ p n i j (Finsupp.single x 1) y =
    (↑(r.choose m) : ZMod p) * (-1)^(pre.length+1) := by
  rw [δ,Finsupp.linearCombination_single,one_smul,hx,
      scan_skip hn [] pre _ (u::v::xs) y (by simpa using hy),List.nil_append,scan_apply]
  have hne : u ≠ z := by
    intro h
    have he := congrArg List.length (hu.symm.trans ((congrArg
      (fun t : Slot p n => t.2.val) h).trans hz))
    simp at he
    have hh := v.2.property.1
    rw [hv] at hh
    have : (List.replicate (r-m) w ++ l).length = 0 := by rw [List.length_append,List.length_replicate]; omega
    exact hh (List.length_eq_zero_iff.mp this)
  have tail : scan i j (pre ++ [z]) xs y = 0 := by
    by_contra h
    obtain ⟨a,b,c,d,e,_,he,_⟩ := scan_witness _ _ y h
    simp [hy,hne] at he
  rw [tail,add_zero,cut,hz]
  let f := fun a b e => term (i+1) j (pre ++ a::b::xs) (pre.length+1+e) y
  have ht (a b : Letters) (e : ℕ) (ha : a ≠ List.replicate m w) :
      liftPair p n f a b e = 0 := by
    unfold liftPair
    split
    · rename_i s t hs _
      have h : u ≠ s := by
        rintro rfl
        exact ha ((pack_some hs).symm.trans hu)
      simp [f,eval_term,hy,h]
    · rfl
  have hf (a b : Letters) (e : ℕ) :
      liftPair p n f a b (e+2) = liftPair p n f a b e := by
    unfold liftPair
    split <;> simp [f,eval_term,pow_add]
  rw [pivot_coefficient w l hl r m hr hpos hm _ hf ht]
  have pk (s : Slot p n) : pack p n s.2.val = some s := by
    obtain ⟨d,a,h1,h2,h3,rfl⟩ := s
    unfold pack
    rw [dite_eq_left ⟨h1,h2,h3⟩]
  rw [← hu,← hv]
  simp [liftPair,pk,f,eval_term,hy,nsmul_eq_mul]


namespace Positions
open Classical

def base : Factor p n → Word
  | .exterior w _ => w.val
  | .digit w _ => w.val.val

def height : Factor p n → ℕ
  | .exterior _ _ => 0
  | .digit _ k => k

def cap : Factor p n → ℕ
  | .exterior _ _ => 2
  | .digit _ _ => p

def before (a b : Factor p n) := base a < base b ∨ base a = base b ∧ height a ≤ height b

def Normal (xs : List (Factor p n)) :=
  xs.Pairwise before ∧ ∀ x, xs.count x < cap x

lemma normal_nil (hp : 0 < p) : Normal ([] : List (Factor p n)) := by
  refine ⟨by simp,?_⟩
  intro x
  cases x <;> simp [cap,hp]

lemma normal_append {xs ys : List (Factor p n)} (hx : Normal xs) (hy : Normal ys)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, before a b ∧ a ≠ b) : Normal (xs ++ ys) := by
  refine ⟨List.pairwise_append.mpr ⟨hx.1,hy.1,fun a ha b hb => (h a ha b hb).1⟩,?_⟩
  intro x
  rw [List.count_append]
  by_cases ha : x ∈ xs
  · have hb : x ∉ ys := fun hb => (h x ha x hb).2 rfl
    rw [List.count_eq_zero_of_not_mem hb,add_zero]
    exact hx.2 _
  · rw [List.count_eq_zero_of_not_mem ha,zero_add]
    exact hy.2 _

lemma normal_run (hp : 0 < p) (a : Factor p n) (r : ℕ) (hr : r < cap a) :
    Normal (List.replicate r a) := by
  refine ⟨List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl,le_rfl⟩)),?_⟩
  intro x
  by_cases e : a = x
  · subst x; simpa using hr
  · rw [List.count_eq_zero_of_not_mem (by simp [Ne.symm e])]
    cases x <;> simp [cap,hp]

lemma decode_append (xs ys : List (Factor p n)) :
    decode (xs ++ ys) = decode xs ++ decode ys := by simp [decode]

lemma decode_run (a : Factor p n) (r : ℕ) :
    decode (List.replicate r a) = List.replicate (r * p^height a) (base a) := by
  induction r with
  | zero => simp [decode]
  | succ r ih =>
    have e : expand a = List.replicate (p^height a) (base a) := by
      cases a <;> simp [expand,height,base]
    rw [List.replicate_succ,show decode (a :: List.replicate r a) =
      expand a ++ decode (List.replicate r a) by simp [decode],ih,e,
      List.replicate_append_replicate,Nat.succ_mul,add_comm]

lemma digit_runs (hp : 1 < p) (w : EvenGen p n) (r k : ℕ) :
    ∃ xs : List (Factor p n), Normal xs ∧
    decode xs = List.replicate (r*p^k) w.val.val ∧
    ∀ a ∈ xs, base a = w.val.val ∧ k ≤ height a := by
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
    by_cases hr : r = 0
    · exact ⟨[],normal_nil (by omega),by simp [hr,decode],by simp⟩
    obtain ⟨ys,hy,hd,hb⟩ := ih (r/p) (Nat.div_lt_self (by omega) hp) (k+1)
    let a := Factor.digit w k
    refine ⟨List.replicate (r%p) a ++ ys,normal_append
      (normal_run (by omega) a _ (Nat.mod_lt r (by omega))) hy ?_,?_,?_⟩
    · intro x hx b h
      rw [(List.mem_replicate.mp hx).2]
      obtain ⟨he,ht⟩ := hb b h
      have ha : height a = k := rfl
      exact ⟨Or.inr ⟨he.symm, by omega⟩,by intro he; rw [← he] at ht; omega⟩
    · rw [decode_append,decode_run,hd]
      change List.replicate (r%p*p^k) w.val.val ++ _ = _
      rw [List.replicate_append_replicate,pow_succ',← mul_assoc,← add_mul,
        Nat.mul_comm (r/p) p,Nat.mod_add_div]
    · intro b h
      rcases List.mem_append.mp h with h|h
      · rw [(List.mem_replicate.mp h).2]; exact ⟨rfl,le_rfl⟩
      · exact ⟨(hb b h).1,Nat.le_of_succ_le (hb b h).2⟩

lemma run_normal (hp : 2 < p) (w : Gen p n) (r : ℕ)
    (h : (List.replicate r w.val).Pairwise (ordered p n)) :
    ∃ xs : List (Factor p n), Normal xs ∧ decode xs = List.replicate r w.val ∧
      ∀ a ∈ xs, base a = w.val := by
  by_cases he : Even (degree p n w.val)
  · obtain ⟨xs,hx,hd,hb⟩ := digit_runs (by omega) (⟨w,he⟩ : EvenGen p n) r 0
    exact ⟨xs,hx,by simpa using hd,fun a ha => (hb a ha).1⟩
  · have hr : r < 2 := by
      rcases List.pairwise_replicate.mp h with h|h
      · omega
      · simp [ordered,he,show p ≠ 2 by omega] at h
    let a := Factor.exterior w he
    exact ⟨List.replicate r a,normal_run (by omega) a _ hr,
      by rw [decode_run]; simp [a,base,height],
      fun b hb => by rw [(List.mem_replicate.mp hb).2]; rfl⟩

lemma normal_exists (hp : 2 < p) (l : Letters)
    (hv : ∀ w ∈ l, admissible p w ∧ strict p n w)
    (ho : l.Pairwise (ordered p n)) :
    ∃ xs : List (Factor p n), Normal xs ∧ decode xs = l ∧ ∀ a ∈ xs, base a ∈ l := by
  induction l using List.replicateRecOn with
  | h0 => exact ⟨[],normal_nil (by omega),rfl,by simp⟩
  | hr w r hr =>
    have hw : w ∈ List.replicate r w := by simp [hr.ne']
    obtain ⟨xs,hx,hd,hb⟩ := run_normal hp (⟨w,hv w hw⟩ : Gen p n) r ho
    exact ⟨xs,hx,hd,fun a ha => by rw [hb a ha]; exact hw⟩
  | hi w v r l hne hr ih =>
    obtain ⟨h1,h2,h3⟩ := List.pairwise_append.mp ho
    have hw : w ∈ List.replicate r w := by simp [hr.ne']
    obtain ⟨xs,hx,hd,hb⟩ := run_normal hp
      (⟨w,hv w (List.mem_append_left _ hw)⟩ : Gen p n) r h1
    obtain ⟨ys,hy,hd',hb'⟩ := ih (fun b h => hv b (List.mem_append_right _ h)) h2
    refine ⟨xs ++ ys,normal_append hx hy ?_,by rw [decode_append,hd,hd'],?_⟩
    · intro a ha b h
      have hwv : w < v := (h3 w hw v (by simp)).resolve_right (fun e => hne e.1)
      have hle : v ≤ base b := by
        rcases List.mem_cons.mp (hb' b h) with e|e
        · exact e.ge
        rcases (List.pairwise_cons.mp h2).1 _ e with t|t
        · exact t.le
        · exact t.1.le
      have hlt : base a < base b := by rw [hb a ha]; exact hwv.trans_le hle
      exact ⟨Or.inl hlt,fun e => hlt.ne (congrArg base e)⟩
    · intro a h
      rcases List.mem_append.mp h with h|h
      · rw [hb a h]; exact List.mem_append_left _ hw
      · exact List.mem_append_right _ (hb' a h)

lemma normal_sublist {xs ys : List (Factor p n)} (h : xs.Sublist ys) (hy : Normal ys) :
    Normal xs := ⟨hy.1.sublist h,fun x => (h.count_le x).trans_lt (hy.2 x)⟩

lemma key_inj {a b : Factor p n} (h : base a = base b) (k : height a = height b) :
    a = b := by
  cases a with
  | exterior x hx =>
    cases b with
    | exterior y hy =>
      have : x = y := Subtype.ext h
      subst y
      rfl
    | digit y l =>
      exact (hx (by change x.val = y.val.val at h; rw [h]; exact y.property)).elim
  | digit x m =>
    cases b with
    | exterior y hy =>
      exact (hy (by change x.val.val = y.val at h; rw [← h]; exact x.property)).elim
    | digit y l =>
      have : x = y := Subtype.ext (Subtype.ext h)
      change m = l at k
      subst y l
      rfl

lemma before_total (a b : Factor p n) : before a b ∨ before b a := by
  rcases lt_trichotomy (base a) (base b) with h|h|h
  · exact .inl (.inl h)
  · rcases le_total (height a) (height b) with t|t
    · exact .inl (.inr ⟨h,t⟩)
    · exact .inr (.inr ⟨h.symm,t⟩)
  · exact .inr (.inl h)

lemma before_trans {a b c : Factor p n} (h : before a b) (t : before b c) : before a c := by
  rcases h with h|⟨h,k⟩ <;> rcases t with t|⟨t,l⟩
  · exact .inl (h.trans t)
  · exact .inl (h.trans_le t.le)
  · exact .inl (h.le.trans_lt t)
  · exact .inr ⟨h.trans t,k.trans l⟩

lemma before_antisymm {a b : Factor p n} (h : before a b) (t : before b a) : a = b := by
  rcases h with h|⟨h,k⟩ <;> rcases t with t|⟨t,l⟩
  · exact (h.asymm t).elim
  · exact (h.ne t.symm).elim
  · exact (t.ne h.symm).elim
  · exact key_inj h (le_antisymm k l)

lemma decode_mod (x : Factor p n) (xs : List (Factor p n)) (h : ∀ a ∈ xs, before x a) :
    (decode xs).count (base x) ≡ p^height x * xs.count x [MOD p^height x * p] := by
  induction xs with
  | nil => simp [decode,Nat.ModEq]
  | cons a xs ih =>
    have h' := ih (fun b hb => h b (.tail _ hb))
    have e : decode (a::xs) = List.replicate (p^height a) (base a) ++ decode xs := by
      have t := decode_append (List.replicate 1 a) xs
      rw [decode_run,List.replicate_one,List.singleton_append,one_mul] at t
      exact t
    rw [e,List.count_append,List.count_replicate,List.count_cons,Nat.mul_add,add_comm
      (p^height x * xs.count x)]
    apply Nat.ModEq.add _ h'
    by_cases he : a = x
    · subst a; simp [Nat.ModEq]
    simp only [beq_iff_eq,he,ite_false,mul_zero]
    by_cases hb : base a = base x
    · rw [ite_eq_left hb,Nat.modEq_zero_iff_dvd,← pow_succ]
      apply pow_dvd_pow
      rcases h a (by simp) with ht|⟨_,hk⟩
      · exact (ht.ne hb.symm).elim
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hk (fun e => he (key_inj hb e.symm)))
    · simp [hb,Nat.ModEq]

lemma head_mem (hp : 2 < p) {x : Factor p n} {xs ys : List (Factor p n)}
    (hx : Normal (x::xs)) (hy : Normal ys) (h : ∀ a ∈ ys, before x a)
    (he : decode (x::xs) = decode ys) : x ∈ ys := by
  have h1 := decode_mod x (x::xs) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h'
    · exact Or.inr ⟨rfl,le_rfl⟩
    · exact (List.pairwise_cons.mp hx.1).1 a h')
  rw [he] at h1
  have h2 := Nat.ModEq.mul_left_cancel' (pow_ne_zero (height x) (by omega : p ≠ 0))
    (h1.symm.trans (decode_mod x ys h))
  have hcap : cap x ≤ p := by cases x <;> simp [cap]; omega
  have eq := h2.eq_of_lt_of_lt ((hx.2 x).trans_le hcap) ((hy.2 x).trans_le hcap)
  rw [← List.count_pos_iff,← eq]
  simp

lemma head_eq_of_before (hp : 2 < p) {x y : Factor p n} {xs ys : List (Factor p n)}
    (hx : Normal (x::xs)) (hy : Normal (y::ys)) (h : before x y)
    (he : decode (x::xs) = decode (y::ys)) : x = y := by
  have hm := head_mem hp hx hy (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h'
    · exact h
    · exact before_trans h ((List.pairwise_cons.mp hy.1).1 a h')) he
  rcases List.mem_cons.mp hm with e|t
  · exact e
  · exact before_antisymm h ((List.pairwise_cons.mp hy.1).1 x t)

lemma decode_injective (hp : 2 < p) {xs ys : List (Factor p n)}
    (hx : Normal xs) (hy : Normal ys) (he : decode xs = decode ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (List.not_mem_nil (head_mem hp hy hx (by simp) he.symm)).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (List.not_mem_nil (head_mem hp hx hy (by simp) he)).elim
    | cons y ys =>
      have hxy : x = y := (before_total x y).elim
        (fun t => head_eq_of_before hp hx hy t he)
        (fun t => (head_eq_of_before hp hy hx t he.symm).symm)
      subst y
      apply congrArg (x :: ·)
      apply ih (normal_sublist (List.sublist_cons_of_sublist _ (.refl _)) hx)
        (normal_sublist (List.sublist_cons_of_sublist _ (.refl _)) hy)
      simp only [decode,List.flatMap_cons,List.append_cancel_left_eq] at he
      exact he

variable (hp : 2 < p)

def atoms (hp : 2 < p) (z : Slot p n) : List (Factor p n) :=
  (normal_exists hp z.2.val z.2.property.2.1 z.2.property.2.2.1).choose

lemma atoms_normal (z : Slot p n) : Normal (atoms hp z) :=
  (normal_exists hp z.2.val z.2.property.2.1 z.2.property.2.2.1).choose_spec.1

lemma atoms_decode (z : Slot p n) : decode (atoms hp z) = z.2.val :=
  (normal_exists hp z.2.val z.2.property.2.1 z.2.property.2.2.1).choose_spec.2.1

lemma atoms_nonempty (z : Slot p n) : atoms hp z ≠ [] := by
  intro he
  have e := atoms_decode hp z
  rw [he] at e
  exact z.2.property.1 e.symm

lemma atoms_injective : Function.Injective (atoms (n := n) hp) := by
  rintro ⟨d,a,ha,ha',ha'',rfl⟩ ⟨e,b,hb,hb',hb'',rfl⟩ h
  have he := congrArg decode h
  rw [atoms_decode,atoms_decode] at he
  change a = b at he
  subst b
  rfl

lemma atoms_split {z u v : Slot p n} (h : SplitsInto z u v) :
    (atoms hp u).Sublist (atoms hp z) ∧ (atoms hp v).Sublist (atoms hp z) ∧
    (atoms hp u ++ atoms hp v).Perm (atoms hp z) := by
  obtain ⟨a,b,ha,hb,ht,hu,hv⟩ := h _ (atoms_decode hp z)
  have ea := decode_injective hp (normal_sublist ha (atoms_normal hp z))
    (atoms_normal hp u) (hu.trans (atoms_decode hp u).symm)
  have eb := decode_injective hp (normal_sublist hb (atoms_normal hp z))
    (atoms_normal hp v) (hv.trans (atoms_decode hp v).symm)
  subst a b
  exact ⟨ha,hb,ht⟩

end Positions
end Cobar
end IndexGeometry.TOP05.UniversalOddUpperBound

namespace IndexGeometry.TOP05.UniversalOddUpperBound.Cobar.Positions
open UniversalHomologySpec Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n i j : ℕ} {hp : 2 < p}

abbrev Row (p n : ℕ) := List (Slot p n)
abbrev Chunk (p n : ℕ) := List (Factor p n)

/-- A slot is blocked if it starts the row or cannot be merged with
the preceding slot. A minimal blocked slot has no shorter nonempty
blocked prefix. -/
def Blocked (a b : Chunk p n) := a = [] ∨ ¬Normal (a ++ b)

structure Minimal (a b : Chunk p n) : Prop where
  blocked : Blocked a b
  short : ∀ u v, b = u ++ v → u ≠ [] → v ≠ [] → ¬ Blocked a u

lemma Blocked.extend {a b : Chunk p n} (h : Blocked a b) (c : Chunk p n) :
    Blocked a (b ++ c) := by
  rcases h with h|h
  · exact .inl h
  · exact .inr fun t => h (normal_sublist (List.sublist_append_left _ _)
      (by rw [List.append_assoc]; exact t))

lemma Minimal.unique {a b c d e : Chunk p n} (h : Minimal a b) (g : Minimal a c)
    (hb : b ≠ []) (hc : c ≠ []) (he : b ++ d = c ++ e) : b = c ∧ d = e := by
  have aux {u v w t : Chunk p n} (hu : Minimal a u) (hv : Minimal a v)
      (hne : v ≠ []) (eq : u ++ w = v ++ t) (hle : v.length ≤ u.length) : u = v := by
    have hpre : v <+: u := by
      have z : v <+: u ++ w := eq.symm ▸ List.prefix_append _ _
      exact List.prefix_of_prefix_length_le z (List.prefix_append _ _) hle
    obtain ⟨l,hl⟩ := hpre
    by_cases h0 : l = []
    · simpa [h0] using hl.symm
    · exact (hu.short v l hl.symm hne h0 hv.blocked).elim
  have eq := (le_total c.length b.length).elim (aux h g hc he)
    (fun z => (aux g h hb he.symm z).symm)
  subst c
  exact ⟨rfl,List.append_cancel_left he⟩

/-- Pair a row with the row obtained by splitting off the shortest
blocked prefix after k completed slots. This adapts the prefix matching
in Jöllenbeck and Welker, arXiv:math/0501179, Definition 4.1.
Straight splits preserve the flattened list of digit letters. -/
inductive Pivot (hp : 2 < p) : Chunk p n → Row p n → Row p n → ℕ → Prop where
  | here {a z u v xs} (m : Minimal a (atoms hp u))
      (e : atoms hp z = atoms hp u ++ atoms hp v) :
      Pivot hp a (z::xs) (u::v::xs) 0
  | next {a z xs ys k} (m : Minimal a (atoms hp z))
      (t : Pivot hp (atoms hp z) xs ys k) :
      Pivot hp a (z::xs) (z::ys) (k+1)

inductive Straight (hp : 2 < p) : Row p n → Row p n → Prop where
  | here {z u v xs} (e : atoms hp z = atoms hp u ++ atoms hp v) :
      Straight hp (z::xs) (u::v::xs)
  | next {z xs ys} (t : Straight hp xs ys) : Straight hp (z::xs) (z::ys)

variable {a : Chunk p n} {xs ys xs' ys' : Row p n} {k l : ℕ}

lemma Pivot.straight (h : Pivot hp a xs ys k) : Straight hp xs ys := by
  induction h with
  | here _ e => exact .here e
  | next _ _ ih => exact .next ih

lemma Pivot.bound (h : Pivot hp a xs ys k) : k < xs.length := by
  induction h <;> simp_all

lemma Pivot.starts {z : Slot p n} (h : Pivot hp a xs (z::ys) k) :
    Minimal a (atoms hp z) := by cases h <;> assumption

lemma Pivot.first {z : Slot p n} (h : Pivot hp a (z::xs) ys k) :
    Blocked a (atoms hp z) := by
  cases h with
  | here m e => rw [e]; exact m.blocked.extend _
  | next m _ => exact m.blocked

lemma Pivot.head_eq {z : Slot p n} (h : Pivot hp a (z::xs) ys k)
    (g : Minimal a (atoms hp z)) : 0 < k := by
  cases h with
  | here m e => exact (g.short _ _ e (atoms_nonempty hp _) (atoms_nonempty hp _) m.blocked).elim
  | next => omega

/-- Among straight entries from a source to a target, every entry
other than the matched one goes to a strictly earlier pivot. -/
lemma Pivot.compare (e : Straight hp xs ys) (s : Pivot hp a xs ys' k)
    (t : Pivot hp a xs' ys l) : l < k ∨ (k = l ∧ xs = xs' ∧ ys = ys') := by
  induction e generalizing a xs' ys' k l with
  | @here z u v rs he =>
    have m := t.starts
    cases t with
    | next _ ht =>
      have h := ht.starts.blocked
      exact (h.elim (atoms_nonempty hp _) (fun h' => h' (he ▸ atoms_normal hp z))).elim
    | here _ ht =>
      have ez := atoms_injective hp (ht.trans he.symm)
      subst_vars
      cases s with
      | next => exact .inl (by omega)
      | here m' e' =>
        obtain ⟨h1,h2⟩ := m.unique m' (atoms_nonempty hp _) (atoms_nonempty hp _) (he.symm.trans e')
        rw [atoms_injective hp h1,atoms_injective hp h2]
        exact .inr ⟨rfl,rfl,rfl⟩
  | @next z rs ss e ih =>
    have m := t.starts
    have hk := s.head_eq m
    cases t with
    | here => exact .inl hk
    | next _ t =>
      cases s with
      | here => omega
      | next _ s =>
        rcases ih s t with h|⟨rfl,rfl,rfl⟩
        · exact .inl (by omega)
        · exact .inr ⟨rfl,rfl,rfl⟩

lemma Pivot.source_unique (s : Pivot hp a xs ys k) (t : Pivot hp a xs ys' l) :
    k = l ∧ ys = ys' := by
  rcases compare s.straight t s with h|⟨rfl,_,he⟩
  · rcases compare t.straight s t with h'|⟨e,_⟩ <;> omega
  · exact ⟨rfl,he⟩

lemma Pivot.target_unique (s : Pivot hp a xs ys k) (t : Pivot hp a xs' ys l) :
    k = l ∧ xs = xs' := by
  rcases compare s.straight s t with h|⟨rfl,he,_⟩
  · rcases compare t.straight t s with h'|⟨e,_⟩ <;> omega
  · exact ⟨rfl,he⟩

def inversions : Chunk p n → ℕ
  | [] => 0
  | b::bs => (bs.map (fun c => if before b c then 0 else 1 : Factor p n → ℕ)).sum + inversions bs

lemma inv_zero (b : Chunk p n) : inversions b = 0 ↔ b.Pairwise before := by
  induction b with
  | nil => simp [inversions]
  | cons x b ih =>
    rw [inversions,Nat.add_eq_zero_iff,ih,List.pairwise_cons]
    apply and_congr_left
    intro htemp; clear htemp
    clear ih
    induction b with
    | nil => simp
    | cons y b ih => simp only [List.map_cons,List.sum_cons,Nat.add_eq_zero_iff,ih]; simp

lemma inv_le (b : Chunk p n) : inversions b ≤ b.length ^ 2 := by
  induction b with
  | nil => simp [inversions]
  | cons x b ih =>
    have h : (b.map (fun c => if before x c then 0 else 1 : Factor p n → ℕ)).sum ≤ b.length := by
      clear ih
      induction b with
      | nil => simp
      | cons y b ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        split <;> omega
    rw [inversions,List.length_cons]
    nlinarith

lemma inv_replace {b c : Chunk p n} (he : b.Perm c) (u v : Chunk p n) :
    inversions (u ++ b ++ v) + inversions c = inversions (u ++ c ++ v) + inversions b := by
  have aux (z : Chunk p n) :
      inversions (z ++ v) = inversions z + inversions v +
        (z.map (fun x => (v.map (fun y => if before x y then 0 else 1 : Factor p n → ℕ)).sum)).sum := by
    induction z with
    | nil => simp [inversions]
    | cons x z ih =>
      simp only [List.cons_append,inversions,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
      omega
  induction u with
  | nil =>
    rw [List.nil_append,List.nil_append,aux,aux c,(he.map _).sum_eq]
    omega
  | cons x u ih =>
    simp only [List.cons_append,inversions]
    rw [(((he.append_left u).append_right v).map _).sum_eq]
    omega

def flat (hp : 2 < p) (xs : Row p n) := xs.flatMap (atoms hp)

lemma Straight.flat_eq (e : Straight hp xs ys) : flat hp xs = flat hp ys := by
  induction e with
  | here h => simp [flat,h]
  | next _ ih => simp [flat] at *; exact ih

lemma Pivot.flat_eq (s : Pivot hp a xs ys k) : flat hp xs = flat hp ys := by
  induction s with
  | here _ e => simp [flat,e]
  | next _ _ ih => simp [flat] at *; exact ih

/-- A non-straight entry introduces inversions within the split slot.
All pairs crossing the ends of the slot contribute the same number of
inversions before and after the split. -/
lemma entry_order [Fact p.Prime] (hp : 2 < p)
    (x : Basis p n i j) (y : Basis p n (i+1) j)
    (he : δ p n i j (Finsupp.single x 1) y ≠ 0) :
    Straight hp x.val y.val ∨
    ((flat hp x.val).length = (flat hp y.val).length ∧
      inversions (flat hp x.val) < inversions (flat hp y.val)) := by
  obtain ⟨l,z,r,u,v,hx,hy,hs⟩ := delta_witness x y he
  obtain ⟨_,_,ht⟩ := atoms_split hp hs
  rw [hx,hy]
  by_cases h : (atoms hp u ++ atoms hp v).Pairwise before
  · left
    have e := ht.eq_of_pairwise (fun _ _ _ _ => before_antisymm) h (atoms_normal hp z).1
    clear hx hy
    induction l with
    | nil => exact .here e.symm
    | cons _ _ ih => exact .next ih
  · right
    have h0 := (inv_zero _).mpr (atoms_normal hp z).1
    have hn := mt (inv_zero _).mp h
    have eq := inv_replace ht (flat hp l) (flat hp r)
    have le := ht.length_eq
    have eq1 : flat hp (l ++ z::r) = flat hp l ++ atoms hp z ++ flat hp r := by simp [flat]
    have eq2 : flat hp (l ++ u::v::r) = flat hp l ++ (atoms hp u ++ atoms hp v) ++ flat hp r := by simp [flat]
    rw [eq1,eq2]
    exact ⟨by simp only [List.length_append,le],by omega⟩

lemma expand_eq (x : Factor p n) :
    expand x = List.replicate (p^height x) (base x) := by
  cases x <;> simp [expand,height,base]

lemma base_of_mem {x : Factor p n} {w : Word} (h : w ∈ expand x) : w = base x := by
  rw [expand_eq] at h
  exact (List.mem_replicate.mp h).2

lemma valid_decode {b : Chunk p n} (h : Normal b) :
    (decode b).Pairwise (ordered p n) := by
  induction b with
  | nil => simp [decode]
  | cons x b ih =>
    have ht := normal_sublist (List.sublist_cons_of_sublist x (.refl b)) h
    rw [show decode (x::b) = expand x ++ decode b by simp [decode],List.pairwise_append]
    refine ⟨?_,ih ht,?_⟩
    · cases x with
      | exterior => simp [expand]
      | digit w k => exact List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl,Or.inr w.property⟩))
    intro u hu v hv
    obtain ⟨y,hy,hv⟩ := List.mem_flatMap.mp hv
    rw [base_of_mem hu,base_of_mem hv]
    rcases (List.pairwise_cons.mp h.1).1 y hy with hl|⟨he,_⟩
    · exact .inl hl
    refine .inr ⟨he,.inr ?_⟩
    by_contra hodd
    have hx (z : Factor p n) (e : base x = base z) : height z = 0 ∧ cap z = 2 := by
      cases z with
      | exterior => exact ⟨rfl,rfl⟩
      | digit w k => exact (hodd (e.symm ▸ w.property)).elim
    have h1 := hx x rfl
    have heq := key_inj he (h1.1.trans (hx y he).1.symm)
    subst y
    have hc := h.2 x
    rw [List.count_cons_self,h1.2] at hc
    have := List.count_pos_iff.mpr hy
    omega

lemma exists_slot (hp : 2 < p) (b : Chunk p n) (h : Normal b) (hn : b ≠ []) :
    ∃ z : Slot p n, atoms hp z = b := by
  have hne : decode b ≠ [] := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
    have hm : base x ∈ decode b := List.mem_flatMap.mpr ⟨x,hx,by
      rw [expand_eq]
      exact List.mem_replicate.mpr ⟨pow_ne_zero _ (by omega),rfl⟩⟩
    intro e
    rw [e] at hm
    contradiction
  have hv : ∀ w ∈ decode b, admissible p w ∧ strict p n w := by
    intro w hw
    obtain ⟨x,_,he⟩ := List.mem_flatMap.mp hw
    rw [base_of_mem he]
    cases x with
    | exterior w _ => exact w.property
    | digit w _ => exact w.val.property
  let z : Slot p n := ⟨total p n (decode b),decode b,hne,hv,valid_decode h,rfl⟩
  exact ⟨z,decode_injective hp (atoms_normal hp z) h (atoms_decode hp z)⟩

lemma minimal_prefix {b : Chunk p n} (h : Blocked a b) (hne : b ≠ []) :
    ∃ u v, b = u ++ v ∧ u ≠ [] ∧ Minimal a u := by
  let P (r : ℕ) := ∃ u v, b = u ++ v ∧ u ≠ [] ∧ Blocked a u ∧ u.length = r
  have ex : ∃ r, P r := ⟨_,b,[],by simp,hne,h,rfl⟩
  obtain ⟨u,v,e,hu,ht,eq⟩ := Nat.find_spec ex
  refine ⟨u,v,e,hu,ht,?_⟩
  intro x y he hx hy hb
  have le : Nat.find ex ≤ x.length := Nat.find_min' ex
    ⟨x,y++v,by rw [e,he,List.append_assoc],hx,hb,rfl⟩
  rw [he,List.length_append] at eq
  have := List.length_pos_iff.mpr hy
  omega

inductive Complete (hp : 2 < p) : Chunk p n → Row p n → Prop where
  | nil {a : Chunk p n} : Complete hp a []
  | cons {a : Chunk p n} {z : Slot p n} {xs : Row p n} (m : Minimal a (atoms hp z)) (h : Complete hp (atoms hp z) xs) :
      Complete hp a (z::xs)

/-- Read minimal blocked slots from the left. At the first deviation
either split the oversized slot or merge the last two slots. -/
lemma classify (hp : 2 < p) (a : Chunk p n) (xs : Row p n)
    (hb : ∀ z zs, xs = z::zs → Blocked a (atoms hp z)) :
    Complete hp a xs ∨ (∃ ys k, Pivot hp a xs ys k) ∨ ∃ ys k, Pivot hp a ys xs k := by
  induction xs generalizing a with
  | nil => exact .inl .nil
  | cons z xs ih =>
    obtain ⟨u,v,e,hu,hm⟩ := minimal_prefix (hb z xs rfl) (atoms_nonempty hp z)
    by_cases hv : v = []
    · subst v
      rw [List.append_nil] at e
      subst u
      by_cases ht : ∀ y ys, xs = y::ys → Blocked (atoms hp z) (atoms hp y)
      · rcases ih _ ht with h|⟨ys,k,t⟩|⟨ys,k,t⟩
        · exact .inl (.cons hm h)
        · exact .inr (.inl ⟨_,_,.next hm t⟩)
        · exact .inr (.inr ⟨_,_,.next hm t⟩)
      · push Not at ht
        obtain ⟨y,ys,rfl,ht⟩ := ht
        have hn : Normal (atoms hp z ++ atoms hp y) := by
          by_contra h; exact ht (.inr h)
        obtain ⟨w,hw⟩ := exists_slot hp _ hn (by simp [atoms_nonempty])
        exact .inr (.inr ⟨_,_,.here hm hw⟩)
    · have h := atoms_normal hp z
      rw [e] at h
      obtain ⟨x,hx⟩ := exists_slot hp u (normal_sublist (List.sublist_append_left _ _) h) hu
      obtain ⟨y,hy⟩ := exists_slot hp v (normal_sublist (List.sublist_append_right _ _) h) hv
      subst u v
      exact .inr (.inl ⟨_,_,.here hm e⟩)

lemma before_self (x : Factor p n) : before x x := .inr ⟨rfl,le_rfl⟩

lemma first_run {b : Chunk p n} (m : Minimal [] b) (hn : b ≠ []) : ∃ x, b = [x] := by
  cases b with
  | nil => contradiction
  | cons x b =>
    by_cases e : b = []
    · exact ⟨x,by rw [e]⟩
    · exact (m.short [x] b rfl (by simp) e (.inl rfl)).elim

lemma count_prefix {b : Chunk p n} (x : Factor p n) (h : b.Pairwise before)
    (he : ∀ y ∈ b, before x y) {t : ℕ} (ht : t ≤ b.count x) :
    ∃ v, b = List.replicate t x ++ v := by
  induction t generalizing b with
  | zero => exact ⟨b,rfl⟩
  | succ t ih =>
    have hm := List.count_pos_iff.mp (show 0 < b.count x by omega)
    cases b with
    | nil => contradiction
    | cons y b =>
      have hy : y = x := by
        rcases List.mem_cons.mp hm with e|e
        · exact e.symm
        exact before_antisymm ((List.pairwise_cons.mp h).1 _ e) (he y (by simp))
      subst y
      rw [List.count_cons_self] at ht
      obtain ⟨v,hv⟩ := ih (List.pairwise_cons.mp h).2
        (fun y hy => he y (.tail _ hy)) (by omega)
      exact ⟨v,by rw [hv,List.replicate_succ,List.cons_append]⟩

/-- The next minimal blocked slot either descends to a single
smaller letter or completes a run up to its truncation exponent. -/
lemma next_run {x : Factor p n} {t : ℕ} {b : Chunk p n} (ht : 0 < t)
    (hc : t < cap x) (m : Minimal (List.replicate t x) b)
    (h : Normal b) (hn : b ≠ []) :
    (∃ y, b = [y] ∧ ¬before x y) ∨ b = List.replicate (cap x - t) x := by
  have hx : x ∈ List.replicate t x := by simp [ht.ne']
  by_cases he : ∀ y ∈ b, before x y
  · have hle : cap x - t ≤ b.count x := by
      by_contra hlt
      apply m.blocked.resolve_left (fun e => by simp [e] at hx)
      refine ⟨List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr
        (.inr (before_self x)),h.1,?_⟩,?_⟩
      · intro a ha y hy
        rw [(List.mem_replicate.mp ha).2]
        exact he y hy
      · intro y
        rw [List.count_append,List.count_replicate]
        by_cases e : x = y
        · subst y; simp; omega
        · simpa [e] using h.2 y
    obtain ⟨v,hv⟩ := count_prefix x h.1 he hle
    by_cases h0 : v = []
    · exact .inr (by simpa [h0] using hv)
    · have hn' : List.replicate (cap x - t) x ≠ [] := by simp; omega
      have ha := m.short _ _ hv hn' h0
      apply False.elim
      apply ha
      right
      intro hz
      have := hz.2 x
      rw [List.count_append,List.count_replicate_self,List.count_replicate_self] at this
      omega
  · left
    cases b with
    | nil => contradiction
    | cons y b =>
      have hy : ¬ before x y := by
        intro hxy
        apply he
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hxy
        · exact before_trans hxy ((List.pairwise_cons.mp h.1).1 z hz)
      by_cases h0 : b = []
      · exact ⟨y,by rw [h0],hy⟩
      · exfalso
        apply m.short [y] b rfl (by simp) h0
        right
        intro hv
        exact hy ((List.pairwise_append.mp hv.1).2.2 x hx y (by simp))

def Pure (a : Chunk p n) : Prop :=
  a = [] ∨ ∃ x t, 0 < t ∧ t < cap x ∧ a = List.replicate t x

lemma pure_next {b : Chunk p n} (ha : Pure a) (m : Minimal a b) (h : Normal b)
    (hn : b ≠ []) : ∃ x t, 0 < t ∧ t < cap x ∧ b = List.replicate t x := by
  suffices ∃ x t, b = List.replicate t x by
    obtain ⟨x,t,rfl⟩ := this
    exact ⟨x,t,by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hn,
      by simpa using h.2 x,rfl⟩
  rcases ha with rfl|⟨x,t,ht,hc,rfl⟩
  · obtain ⟨x,e⟩ := first_run m hn
    exact ⟨x,1,e⟩
  · rcases next_run ht hc m h hn with ⟨y,e,_⟩|e
    · exact ⟨y,1,e⟩
    · exact ⟨_,_,e⟩

lemma word_run {l : Letters} (w : Word) (h : l.Pairwise (ordered p n))
    (hle : ∀ v ∈ l, w ≤ v) :
    ∃ r s, l = List.replicate r w ++ s ∧ w ∉ s := by
  induction l with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := List.pairwise_cons.mp h
    by_cases e : v = w
    · subst v
      obtain ⟨r,s,hr,hs⟩ := ih hl (fun z hz => hle _ (.tail _ hz))
      exact ⟨r+1,s,by rw [hr,List.replicate_succ,List.cons_append],hs⟩
    · refine ⟨0,v::l,rfl,?_⟩
      intro hw
      rcases List.mem_cons.mp hw with ht|ht
      · exact e ht.symm
      · have h' := hle v (by simp)
        rcases hv w ht with t|t
        · exact t.not_ge h'
        · exact e t.1

/-- Taking a pure prefix at the first occupied digit gives the
signed binomial coefficient. The digit bound ensures it is a unit. -/
lemma pivot_entry [Fact p.Prime] (hp : 2 < p) (hn : 0 < n)
    (x : Basis p n i j) (y : Basis p n (i+1) j)
    (pre rs : Row p n) (z u v : Slot p n)
    (hx : x.val = pre ++ z::rs) (hy : y.val = pre ++ u::v::rs)
    (a : Factor p n) (t : ℕ) (ht : 0 < t)
    (hu : atoms hp u = List.replicate t a)
    (hz : atoms hp z = atoms hp u ++ atoms hp v) :
    δ p n i j (Finsupp.single x 1) y ≠ 0 := by
  have hd : u.2.val = List.replicate (t * p^height a) (base a) := by
    rw [← atoms_decode hp u,hu,decode_run]
  have hcat : z.2.val = u.2.val ++ v.2.val := by
    rw [← atoms_decode hp z,hz,decode_append,atoms_decode,atoms_decode]
  have hm : 0 < t * p^height a := Nat.mul_pos ht (pow_pos (by omega) _)
  have hw : base a ∈ u.2.val := by rw [hd]; simp [hm.ne']
  have ho := z.2.property.2.2.1
  rw [hcat] at ho
  obtain ⟨r,l,hr,hl⟩ := word_run (p := p) (n := n) (l := v.2.val) (base a)
    (List.pairwise_append.mp ho).2.1 (by
      intro w h
      rcases (List.pairwise_append.mp ho).2.2 _ hw _ h with h'|h'
      · exact h'.le
      · exact h'.1.le)
  let R := t * p^height a + r
  have he : z.2.val = List.replicate R (base a) ++ l := by
    rw [hcat,hd,hr,← List.append_assoc,List.replicate_append_replicate]
  have hR : Even (degree p n (base a)) ∨ R = 1 := by
    have ho' := z.2.property.2.2.1
    rw [he] at ho'
    rcases List.pairwise_replicate.mp (List.pairwise_append.mp ho').1 with h|h
    · right; unfold R at *; omega
    · simpa [ordered,show p ≠ 2 by omega] using (show ordered p n (base a) (base a) ∨ R = 1 from .inl h)
  rw [delta_pivot hn x y pre rs z u v hx hy (base a) l hl R _ hR hm
    (Nat.le_add_right _ _) he hd (by simpa [R] using hr)]
  apply mul_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  apply choose_pivot
  have hin : a ∈ atoms hp u := by rw [hu]; simp [ht.ne']
  have hle : ∀ b ∈ atoms hp z, before a b := by
    have h := (atoms_normal hp z).1
    rw [hz] at h ⊢
    intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · rw [hu] at hb
      rw [(List.mem_replicate.mp hb).2]
      exact before_self _
    · exact (List.pairwise_append.mp h).2.2 a hin b hb
  have hc := decode_mod a _ hle
  rw [atoms_decode,he,List.count_append,List.count_replicate_self,
    List.count_eq_zero_of_not_mem hl,add_zero] at hc
  have hdig : R / p^height a % p = (atoms hp z).count a := by
    have hpos : 0 < p^height a := pow_pos (by omega) _
    have hc' : (atoms hp z).count a < p := ((atoms_normal hp z).2 a).trans_le
      (by cases a <;> simp [cap]; omega)
    rw [← Nat.mod_mul_right_div_self,show R % _ = _ from hc,
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hc' hpos),Nat.mul_div_cancel_left _ hpos]
  rw [hdig,hz,hu,List.count_append,List.count_replicate_self]
  omega

lemma Pivot.entry [Fact p.Prime] (hn : 0 < n) (x : Basis p n i j) (y : Basis p n (i+1) j)
    (m : Pivot hp [] x.val y.val k) : δ p n i j (Finsupp.single x 1) y ≠ 0 := by
  suffices ∀ {a : Chunk p n} {xs ys : Row p n} {k : ℕ}, Pivot hp a xs ys k →
      Pure a → ∀ pre, x.val = pre ++ xs → y.val = pre ++ ys →
        δ p n i j (Finsupp.single x 1) y ≠ 0 from this m (.inl rfl) [] rfl rfl
  intro a xs ys k h
  induction h with
  | @here a z u v rs hm he =>
    intro ha pre hx hy
    obtain ⟨b,t,ht,_,hu⟩ := pure_next ha hm (atoms_normal hp u) (atoms_nonempty hp u)
    exact pivot_entry hp hn x y pre rs z u v hx hy b t ht hu he
  | @next a z xs ys k hm _ ih =>
    intro ha pre hx hy
    apply ih (.inr (pure_next ha hm (atoms_normal hp z) (atoms_nonempty hp z))) (pre ++ [z])
    · simpa using hx
    · simpa using hy

open Periodic

def Least (x : Factor p n) (f : Counts p n) := ∀ y, f y ≠ 0 → before x y

def LastRun (a : Chunk p n) (f : Counts p n) : Prop :=
  (a = [] ∧ f = 0) ∨ ∃ x r, Least x f ∧ f x = r+1 ∧
    a = List.replicate (step (cap x) r) x

/-- Build a critical row from left to right, alternating run lengths
1 and q-1 for each letter with truncation exponent q. -/
inductive Built (hp : 2 < p) : Row p n → Counts p n → Prop where
  | nil : Built hp [] 0
  | add {rs : Row p n} {f : Counts p n} {z : Slot p n} {x : Factor p n}
      (h : Built hp rs f) (hl : Least x f)
      (e : atoms hp z = List.replicate (step (cap x) (f x)) x) :
      Built hp (rs ++ [z]) (f + Finsupp.single x 1)

lemma cap_ge (hp : 2 < p) (x : Factor p n) : 2 ≤ cap x := by
  cases x <;> simp [cap]; omega

lemma next_letter {f : Counts p n} {z : Slot p n} (hl : LastRun a f)
    (hm : Minimal a (atoms hp z)) :
    ∃ x, Least x f ∧ atoms hp z = List.replicate (step (cap x) (f x)) x := by
  rcases hl with ⟨rfl,rfl⟩|⟨x,r,hx,hf,rfl⟩
  · obtain ⟨x,e⟩ := first_run hm (atoms_nonempty hp z)
    exact ⟨x,by simp [Least],e⟩
  · have hc := cap_ge hp x
    have h1 : 0 < step (cap x) r ∧ step (cap x) r < cap x := by
      unfold step; split <;> omega
    rcases next_run h1.1 h1.2 hm (atoms_normal hp z) (atoms_nonempty hp z) with ⟨y,e,hy⟩|e
    · have hxy := (before_total x y).resolve_left hy
      have h0 : f y = 0 := by by_contra h; exact hy (hx _ h)
      exact ⟨y,fun b hb => before_trans hxy (hx b hb),by rw [h0]; exact e⟩
    · have h := adjacent hc r
      exact ⟨x,hx,by rw [hf,show step (cap x) (r+1) = cap x - step (cap x) r by omega]; exact e⟩

lemma least_add {x : Factor p n} {f : Counts p n} (h : Least x f) :
    Least x (f + Finsupp.single x 1) := by
  intro y hy
  by_cases e : y = x
  · subst y; exact before_self _
  · apply h; simpa [Finsupp.single_eq_of_ne e] using hy

lemma Complete.built (h : Complete hp a xs) {rs : Row p n} {f : Counts p n}
    (hb : Built hp rs f) (hl : LastRun a f) : ∃ g, Built hp (rs ++ xs) g := by
  induction h generalizing rs f with
  | nil => exact ⟨_,by simpa using hb⟩
  | @cons a z xs m _ ih =>
    obtain ⟨x,hx,he⟩ := next_letter hl m
    have hl' : LastRun (atoms hp z) (f + Finsupp.single x 1) :=
      .inr ⟨x,f x,least_add hx,by simp,he⟩
    simpa using ih (.add hb hx he) hl'

lemma least_same {x y : Factor p n} {f g : Counts p n} (hx : Least x f) (hy : Least y g)
    (e : f + Finsupp.single x 1 = g + Finsupp.single y 1) : x = y := by
  apply before_antisymm
  · apply least_add hx
    rw [e]
    simp
  · apply least_add hy
    rw [← e]
    simp

lemma Built.unique {f : Counts p n} (h : Built hp xs f) (g : Built hp ys f) : xs = ys := by
  induction h generalizing ys with
  | nil =>
    generalize he : (0 : Counts p n) = q at g
    cases g with
    | nil => rfl
    | @add _ _ _ x _ _ _ =>
      have := DFunLike.congr_fun he x
      simp at this
  | @add rs f z x hb hl ha ih =>
    generalize he : f + Finsupp.single x 1 = q at g
    cases g with
    | nil =>
      have := DFunLike.congr_fun he x
      simp at this
    | @add rs' g w y hb' hl' ha' =>
      have ht := least_same hl hl' he
      subst y
      have hf := add_right_cancel he
      subst g
      rw [ih hb',atoms_injective hp (ha.trans ha'.symm)]

lemma increment_sum (f : Counts p n) (x : Factor p n) (g : Factor p n → ℕ → ℕ)
    (hg : ∀ y, g y 0 = 0) (v : ℕ) (hv : g x (f x + 1) = g x (f x) + v) :
    (f + Finsupp.single x 1).sum g = f.sum g + v := by
  let s := insert x f.support
  have h1 : f.support ⊆ s := Finset.subset_insert _ _
  have h2 : (f + Finsupp.single x 1).support ⊆ s := by
    intro y hy
    by_cases e : y = x
    · simp [s,e]
    · apply h1
      simpa [Finsupp.mem_support_iff,Finsupp.single_eq_of_ne e] using hy
  rw [Finsupp.sum_of_support_subset _ h2 g (fun y _ => hg y),
    Finsupp.sum_of_support_subset _ h1 g (fun y _ => hg y)]
  have hxs : x ∈ s := Finset.mem_insert_self _ _
  rw [← Finset.sum_erase_add _ _ hxs,← Finset.sum_erase_add s (fun a => g a (f a)) hxs,
    Finsupp.add_apply,Finsupp.single_eq_same,hv,add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hy).1,add_zero]

lemma cost_formula (x : Factor p n) (r : ℕ) :
    cost x r = exponent (cap x) r * (p^height x * degree p n (base x)) := by
  cases x <;> simp [cost,cap,height,base]

lemma Built.degrees {f : Counts p n} (h : Built hp xs f) :
    f.sum (fun _ r => r) = xs.length ∧ f.sum cost = (xs.map Sigma.fst).sum := by
  induction h with
  | nil => simp
  | @add rs f z x hb hl he ih =>
    have hz : z.1 = step (cap x) (f x) * (p^height x * degree p n (base x)) := by
      rw [← z.2.property.2.2.2,← atoms_decode hp z,he,decode_run]
      simp [total,mul_assoc]
    rw [increment_sum f x (fun _ r => r) (fun _ => rfl) 1 rfl,
      increment_sum f x cost (by intro a; simp [cost_formula,exponent]) z.1 (by
        rw [cost_formula,cost_formula,weight_step (cap_ge hp x),add_mul,hz]),ih.1,ih.2]
    simp

def Unmatched (hp : 2 < p) (xs : Row p n) :=
  (¬ ∃ ys k, Pivot hp [] ys xs k) ∧ ¬ ∃ ys k, Pivot hp [] xs ys k

lemma complete_of_unmatched (h : Unmatched hp xs) : Complete hp [] xs :=
  ((classify hp [] xs (fun _ _ _ => .inl rfl)).resolve_right
    (fun e => e.elim h.2 h.1))

def criticalEmbedding (hp : 2 < p) :
    {x : Basis p n i j // Unmatched hp x.val} ↪ At p n i j := by
  have h (x : {x : Basis p n i j // Unmatched hp x.val}) :
      ∃ f : At p n i j, Built hp x.val.val f.val := by
    obtain ⟨f,hf⟩ := (complete_of_unmatched x.property).built .nil (.inl ⟨rfl,rfl⟩)
    exact ⟨⟨f,(hf.degrees.1.trans x.val.property.1),(hf.degrees.2.trans x.val.property.2)⟩,hf⟩
  choose f hf using h
  refine ⟨f,fun x y e => Subtype.ext (Subtype.ext ?_)⟩
  have hx := hf x
  rw [e] at hx
  exact hx.unique (hf y)

lemma Pivot.sizes (h : Pivot hp a xs ys k) :
    ys.length = xs.length + 1 ∧ (xs.map Sigma.fst).sum = (ys.map Sigma.fst).sum := by
  induction h with
  | @here a z u v rs m e =>
    have hz : z.1 = u.1 + v.1 := by
      rw [← z.2.property.2.2.2,← u.2.property.2.2.2,← v.2.property.2.2.2,
        ← atoms_decode hp z,e,decode_append,atoms_decode,atoms_decode]
      simp [total]
    simp [hz,add_assoc]
  | next _ _ ih => simp [ih.1,ih.2]

def sourceDepth (hp : 2 < p) (xs : Row p n) : ℕ :=
  if h : ∃ k ys, Pivot hp [] xs ys k then Nat.find h else 0

def targetDepth (hp : 2 < p) (ys : Row p n) : ℕ :=
  if h : ∃ k xs, Pivot hp [] xs ys k then Nat.find h else 0

lemma Pivot.depths (h : Pivot hp [] xs ys k) :
    sourceDepth hp xs = k ∧ targetDepth hp ys = k := by
  have hs : ∃ k ys, Pivot hp [] xs ys k := ⟨_,_,h⟩
  have ht : ∃ k xs, Pivot hp [] xs ys k := ⟨_,_,h⟩
  rw [sourceDepth,targetDepth,dite_eq_left hs,dite_eq_left ht]
  obtain ⟨_,hs'⟩ := Nat.find_spec hs
  obtain ⟨_,ht'⟩ := Nat.find_spec ht
  exact ⟨(hs'.source_unique h).1,(ht'.target_unique h).1⟩

/-- Use opposite inversion orders for the incoming and outgoing
matrices. Within one flattened list the pivot depths break ties. -/
def inRank (hp : 2 < p) (x : Basis p n i j) : ℕ :=
  ((flat hp x.val).length ^ 2 - inversions (flat hp x.val)) * (i+1) + targetDepth hp x.val

def outRank (hp : 2 < p) (x : Basis p n i j) : ℕ :=
  inversions (flat hp x.val) * (i+1) + (i - sourceDepth hp x.val)

lemma rank_lt {a b i k l : ℕ} (h : a < b) (hk : k ≤ i) :
    a * (i+1) + k < b * (i+1) + l := by
  have h' := Nat.mul_le_mul_right (i+1) h
  rw [Nat.succ_mul] at h'
  omega

lemma incoming_lt [Fact p.Prime] {x : Basis p n i j} {y y' : Basis p n (i+1) j}
    (s : Pivot hp [] x.val y.val k) (t : Pivot hp [] xs' y'.val l)
    (hne : y' ≠ y) (he : δ p n i j (Finsupp.single x 1) y' ≠ 0) :
    inRank hp y' < inRank hp y := by
  unfold inRank
  rw [s.depths.2,t.depths.2,← s.flat_eq]
  rcases entry_order hp x y' he with e|⟨hlen,hi⟩
  · rcases Pivot.compare e s t with hl|⟨_,_,heq⟩
    · have eq : flat hp x.val = flat hp y'.val := by
        exact e.flat_eq
      rw [eq]
      exact Nat.add_lt_add_left hl _
    · exact (hne (Subtype.ext heq)).elim
  · have hb := inv_le (flat hp y'.val)
    have ht := t.bound
    have h1 := t.sizes.1
    have h2 := y'.property.1
    apply rank_lt
    · rw [hlen]; omega
    · omega

lemma outgoing_lt [Fact p.Prime] {x x' : Basis p n i j} {y : Basis p n (i+1) j}
    (t : Pivot hp [] x.val y.val k) (s : Pivot hp [] x'.val ys' l)
    (hne : x' ≠ x) (he : δ p n i j (Finsupp.single x' 1) y ≠ 0) :
    outRank hp x' < outRank hp x := by
  unfold outRank
  rw [t.depths.1,s.depths.1,t.flat_eq]
  rcases entry_order hp x' y he with e|⟨_,hi⟩
  · rcases Pivot.compare e s t with hl|⟨_,heq,_⟩
    · have eq : flat hp x'.val = flat hp y.val := by
        exact e.flat_eq
      rw [eq]
      have := t.bound
      rw [x.property.1] at this
      omega
    · exact (hne (Subtype.ext heq)).elim
  · exact rank_lt hi (Nat.sub_le _ _)

def matching [Fact p.Prime] (hp : 2 < p) (hn : 0 < n) (i j : ℕ) :
    Matching (δ p n i j) (δ p n (i+1) j) (At p n (i+1) j) where
  target x := ∃ ys k, Pivot hp [] ys x.val k
  source x := ∃ ys k, Pivot hp [] x.val ys k
  incoming := (measure (inRank hp)).rel
  outgoing := (measure (outRank hp)).rel
  wfIn := (measure (inRank hp)).wf
  wfOut := (measure (outRank hp)).wf
  left := by
    rintro y ⟨xs,k,s⟩
    have h := s.sizes
    have h' := y.property.1
    let x : Basis p n i j := ⟨xs,by omega,h.2.trans y.property.2⟩
    refine ⟨x,Pivot.entry hn x y s,?_⟩
    rintro y' ⟨_,_,t⟩ hne he
    exact incoming_lt s t hne he
  right := by
    rintro x ⟨ys,k,t⟩
    have h := t.sizes
    let y : Basis p n (i+1+1) j := ⟨ys,by rw [h.1,x.property.1],h.2.symm.trans x.property.2⟩
    refine ⟨y,Pivot.entry hn x y t,?_⟩
    rintro x' ⟨_,_,s⟩ hne he
    exact outgoing_lt t s hne he
  critical := criticalEmbedding hp

end IndexGeometry.TOP05.UniversalOddUpperBound.Cobar.Positions

namespace IndexGeometry.TOP05.UniversalOddUpperBound.Cobar

theorem detect : DetectSpec := by
  apply detect_of_matching
  intro p h ho n hn i j _ _
  have h2 := h.out.two_le
  obtain ⟨k,hk⟩ := ho
  exact ⟨Positions.matching (by omega) hn i j⟩

end IndexGeometry.TOP05.UniversalOddUpperBound.Cobar
