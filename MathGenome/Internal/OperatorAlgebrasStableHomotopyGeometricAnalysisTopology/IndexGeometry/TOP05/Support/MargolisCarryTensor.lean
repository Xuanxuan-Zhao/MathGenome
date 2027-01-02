import Mathlib.Data.Nat.Choose.Dvd
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisCarryTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisCarryPolynomial
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Factorial
noncomputable section
namespace IndexGeometry.TOP05.MargolisNilpotence
namespace Odd
set_option maxHeartbeats 800000
open Finset
variable {p : ℕ} [Fact p.Prime]
variable {V W U : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module (ZMod p) V] [Module (ZMod p) W] [Module (ZMod p) U]

/-- R i appends a letter with exponent i+1. -/
structure Transport (d : V →ₗ[ZMod p] W) (e : V) (R : ℕ → V →ₗ[ZMod p] W) where
  T : Module.End (ZMod p) V
  S : Module.End (ZMod p) W
  cycle : d e = 0
  step : ∀ v, d (T v) = S (d v) + R 0 v
  raise : ∀ i v, S (R i v) = R i (T v) + R (i+1) v

namespace Transport
variable {d : V →ₗ[ZMod p] W} {e : V} {R : ℕ → V →ₗ[ZMod p] W}
  (H : Transport d e R)

def iter (n : ℕ) := (H.T ^ n) e

theorem iter_zero : H.iter 0 = e := rfl

theorem iter_succ (i : ℕ) : H.iter (i+1) = H.T (H.iter i) := by
  rw [iter,pow_succ']; rfl

theorem expansion (n : ℕ) :
    d (H.iter n) = ∑ i ∈ range n,
      (n.choose (i+1) : ZMod p) • R i (H.iter (n-1-i)) := by
  induction n with
  | zero => simp [H.iter_zero,H.cycle]
  | succ n ih =>
    rw [iter_succ,H.step,ih,map_sum]
    simp only [map_smul,H.raise,smul_add,sum_add_distrib]
    have h1 : (∑ i ∈ range n, (n.choose (i+1) : ZMod p) •
        R i (H.T (H.iter (n-1-i)))) =
        ∑ i ∈ range (n+1), (n.choose (i+1) : ZMod p) • R i (H.iter (n-i)) := by
      rw [sum_range_succ (fun i => (n.choose (i+1) : ZMod p) • R i (H.iter (n-i))) n,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero,zero_smul,add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [← iter_succ,show n-1-i+1 = n-i by omega]
    rw [h1,add_assoc]
    have h2 : (∑ i ∈ range n, (n.choose (i+1) : ZMod p) •
        R (i+1) (H.iter (n-1-i))) + R 0 (H.iter n) =
        ∑ i ∈ range (n+1), (n.choose i : ZMod p) • R i (H.iter (n-i)) := by
      rw [sum_range_succ' (fun i => (n.choose i : ZMod p) • R i (H.iter (n-i))) n]
      simp [Nat.sub_sub,add_comm]
    rw [h2,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_smul,Nat.choose_succ_succ,Nat.cast_add,add_comm, Nat.add_sub_cancel]

theorem propagate : d (H.iter p) = R (p-1) e := by
  have hp : p.Prime := Fact.out
  rw [expansion,sum_eq_single_of_mem (p-1) (mem_range.mpr (by have := hp.pos; omega))]
  · simp [Nat.sub_add_cancel hp.pos,iter_zero]
  · intro i hi hne
    rw [mem_range] at hi
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) (by omega)),zero_smul]

end Transport

def weight (p n : ℕ) : ZMod p := (n.factorial : ZMod p)⁻¹

theorem fact_ne {n : ℕ} (hn : n < p) : (n.factorial : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rwa [Ne,ZMod.natCast_eq_zero_iff,hp.dvd_factorial,not_le]

theorem weight_choose {n i : ℕ} (hn : n < p) (hi : i ≤ n) :
    weight p n * (n.choose i : ZMod p) = weight p i * weight p (n-i) := by
  unfold weight
  have h : (n.choose i : ZMod p) * (i.factorial : ZMod p) *
      ((n-i).factorial : ZMod p) = n.factorial := by
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hi]
  have ha := fact_ne hn
  have hb := fact_ne (hi.trans_lt hn)
  have hc := fact_ne (show n-i < p by omega)
  field_simp
  linear_combination h

def divide (R : ℕ → V →ₗ[ZMod p] W) (i : ℕ) := weight p (i+1) • R i

namespace Transport
variable {d : V →ₗ[ZMod p] W} {e : V} {R : ℕ → V →ₗ[ZMod p] W}
  (H : Transport d e R)

def series (n : ℕ) := weight p n • H.iter n

theorem series_zero : H.series 0 = e := by simp [series,weight,iter_zero]

theorem series_diff {n : ℕ} (hn : n < p) :
    d (H.series n) = ∑ i ∈ range n, divide R i (H.series (n-1-i)) := by
  rw [series,map_smul,expansion,smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [divide,LinearMap.smul_apply,series,map_smul,smul_smul,smul_smul,
    weight_choose hn hi,show n-(i+1) = n-1-i by omega]

include H in
/-- The last obstruction of the truncated series is the divided carry.
The two triangular sums cancel after grouping by total exponent. -/
theorem carry (D : W →ₗ[ZMod p] U) (L : ℕ → W →ₗ[ZMod p] U)
    (hd : ∀ i, i+1 < p → ∀ v, D (divide R i v) =
      L i (d v) - ∑ j ∈ range i, L j (divide R (i-1-j) v)) :
    ∃ w, D w = ∑ j ∈ range (p-1), L j (divide R (p-2-j) e) := by
  have hp := (Fact.out : p.Prime).two_le
  let F := fun j k => L j (divide R k (H.series (p-2-j-k)))
  refine ⟨∑ i ∈ range (p-1), divide R i (H.series (p-1-i)),?_⟩
  rw [map_sum]
  have he : ∀ i ∈ range (p-1), D (divide R i (H.series (p-1-i))) =
      (∑ k ∈ range (p-1-i), F i k) - ∑ j ∈ range i, L j (divide R (i-1-j) (H.series (p-1-i))) := by
    intro i hi
    rw [mem_range] at hi
    rw [hd i (by omega),series_diff H (by omega),map_sum,show p-1-i-1 = p-2-i by omega]
  rw [sum_congr rfl he,sum_sub_distrib,← sum_range_diag_flip (p-1) F]
  have ht : (∑ i ∈ range (p-1), ∑ j ∈ range i,
      L j (divide R (i-1-j) (H.series (p-1-i)))) =
      ∑ m ∈ range (p-2), ∑ j ∈ range (m+1), F j (m-j) := by
    rw [show p-1 = p-2+1 by omega,sum_range_succ',range_zero,sum_empty,add_zero]
    refine sum_congr rfl fun m hm => sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [F,Nat.add_sub_cancel,show p-2+1-(m+1) = p-2-j-(m-j) by omega]
  rw [ht,show p-1 = p-2+1 by omega,sum_range_succ,add_sub_cancel_left]
  refine sum_congr rfl fun j hj => ?_
  simp [F,series_zero]

end Transport
variable (p) (S : Type*) [Ring S] [Algebra (ZMod p) S]

structure Complex where
  σ : S →ₐ[ZMod p] S
  d : Module.End (ZMod p) S
  K : Module.End (ZMod p) S
  b : S
  inv : ∀ v, σ (σ v) = v
  db : d b = 0
  kb : K b = 0
  sb : σ b = b
  sd : ∀ v, d (σ v) = -σ (d v)
  sk : ∀ v, σ (K v) = -K (σ v)
  dm : ∀ v w, d (v*w) = d v * w + σ v * d w
  km : ∀ v w, K (v*w) = K v * w + σ v * K w
  dk : ∀ v, d (K v) + K (d v) = b*v-v*b

variable {p S} (C : Complex p S)

structure Primitive where
  a : ℕ → S
  D : Module.End (ZMod p) S
  sa : ∀ i, C.σ (a i) = -a i
  Ds : ∀ v, C.σ (D v) = D (C.σ v)
  Dm : ∀ v w, D (v*w) = D v * w + v * D w
  Da : ∀ i, D (a i) = a (i+1)
  Db : D C.b = C.K (a 0)
  dD : ∀ v, C.d (D v) - D (C.d v) = C.σ v * a 0 - a 0 * v

namespace Complex
theorem d1 : C.d 1 = 0 := by simpa using (C.dm 1 1).symm
theorem k1 : C.K 1 = 0 := by simpa using (C.km 1 1).symm

def delta : Module.End (ZMod p) (S × S) where
  toFun v := (C.d v.1 + (C.b-1)*v.2,-C.d v.2)
  map_add' v w := by simp [mul_add,add_add_add_comm]; abel
  map_smul' t v := by simp

def Exact (a : S) := ∃ v, C.delta v = (a,0)

theorem parity_lift (h2 : (2 : ZMod p) ≠ 0) {a : S} (ha : C.σ a = -a) (he : C.Exact a) :
    ∃ g z, C.σ g = g ∧ C.σ z = -z ∧ C.d g + (C.b-1)*z = a ∧ C.d z = 0 := by
  obtain ⟨⟨g,z⟩,hg⟩ := he
  change (C.d g + (C.b-1)*z,-C.d z) = (a,0) at hg
  rw [Prod.mk.injEq,neg_eq_zero] at hg
  have ht := congrArg C.σ hg.1
  rw [map_add,map_mul,map_sub,C.sb,map_one,ha] at ht
  refine ⟨(2 : ZMod p)⁻¹ • (g + C.σ g),(2 : ZMod p)⁻¹ • (z - C.σ z),?_,?_,?_,?_⟩
  · simp [C.inv,add_comm]
  · simp [C.inv,← smul_neg]
  · rw [map_smul,mul_smul_comm,← smul_add,map_add,C.sd,mul_sub (C.b-1)]
    have h : C.d g + -C.σ (C.d g) + ((C.b-1)*z - (C.b-1)*C.σ z) = a+a := by
      rw [← sub_eq_add_neg,sub_add_sub_comm,hg.1,ht,sub_neg_eq_add]
    rw [h,← two_smul (ZMod p),inv_smul_smul₀ h2]
  · simp [C.sd,hg.2]

end Complex

namespace Primitive
variable {C} (P : Primitive C)

theorem D1 : P.D 1 = 0 := by simpa using (P.Dm 1 1).symm

def R (i : ℕ) : Module.End (ZMod p) (S × S) where
  toFun v := (C.σ v.1 * P.a i,-(C.σ v.2 * P.a i))
  map_add' v w := by simp [add_mul]; abel
  map_smul' t v := by simp

def T (g z : S) : Module.End (ZMod p) (S × S) where
  toFun v := (P.D v.1 + g*v.1 - C.K g*v.2,
    P.D v.2 + z*v.1 + (g+C.K z)*v.2)
  map_add' v w := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,mul_add,Prod.mk_add_mk,Prod.mk.injEq]
    constructor <;> abel
  map_smul' t v := by simp [smul_sub,smul_add]

theorem raise (g z : S) (hg : C.σ g = g) (hz : C.σ z = -z) (i : ℕ) (v : S × S) :
    P.T g z (P.R i v) = P.R i (P.T g z v) + P.R (i+1) v := by
  simp only [T,R,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_add_mk,Prod.mk.injEq,
    P.Dm,map_add,map_neg,map_mul,map_sub,P.Da,P.Ds,C.sk,hg,hz]
  constructor <;> noncomm_ring

theorem step (g z : S) (hg : C.σ g = g) (hz : C.σ z = -z)
    (h : C.d g + (C.b-1)*z = P.a 0) (h0 : C.d z = 0) (v : S × S) :
    C.delta (P.T g z v) = P.T g z (C.delta v) + P.R 0 v := by
  have hk := congrArg C.K h
  rw [map_add,C.km,map_sub,C.kb,C.k1,sub_zero,zero_mul,zero_add,map_sub,C.sb,map_one] at hk
  have hg' := C.dk g
  rw [eq_sub_of_add_eq hk] at hg'
  have hz' := C.dk z
  rw [h0,map_zero,add_zero] at hz'
  have hD (r : S) := sub_eq_iff_eq_add.mp (P.dD r)
  simp only [Complex.delta,T,R,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_add_mk,Prod.mk.injEq,
    map_add,map_neg,map_sub,C.dm,P.Dm,hD,C.sk,hg,hz,h0,P.Db,P.D1,hz',
    eq_sub_of_add_eq hg',eq_sub_of_add_eq h]
  constructor <;> noncomm_ring

theorem transport (h2 : (2 : ZMod p) ≠ 0) (h : C.Exact (P.a 0)) :
    Nonempty (Transport C.delta (1,0) P.R) := by
  obtain ⟨g,z,hg,hz,h,h0⟩ := C.parity_lift h2 (P.sa 0) h
  exact ⟨P.T g z,P.T g z,by simp [Complex.delta,C.d1],P.step g z hg hz h h0,P.raise g z hg hz⟩

theorem advance (h2 : (2 : ZMod p) ≠ 0) (h : C.Exact (P.a 0)) : C.Exact (P.a (p-1)) := by
  obtain ⟨H⟩ := P.transport h2 h
  exact ⟨_,H.propagate.trans (by simp [R])⟩

def letter (i : ℕ) := weight p (i+1) • P.a i

theorem sl (i : ℕ) : C.σ (P.letter i) = -P.letter i := by simp [letter,P.sa]

theorem apply_div (v : S × S) (i : ℕ) :
    divide P.R i v = (C.σ v.1 * P.letter i,-(C.σ v.2 * P.letter i)) := by
  simp [divide,R,letter]

theorem twice (i j : ℕ) (v : S × S) :
    -(divide P.R j (divide P.R i v)) =
      (v.1 * (P.letter i * P.letter j),v.2 * (P.letter i * P.letter j)) := by
  simp [apply_div,P.sl,C.inv,mul_assoc]

theorem finish (h2 : (2 : ZMod p) ≠ 0) (h : C.Exact (P.a 0))
    (hd : ∀ i, i+1 < p → C.d (P.letter i) =
      -(∑ j ∈ range i, P.letter (i-1-j)*P.letter j))
    (hb : C.b = ∑ j ∈ range (p-1), P.letter (p-2-j)*P.letter j) : C.Exact C.b := by
  obtain ⟨H⟩ := P.transport h2 h
  have hh (i : ℕ) (hi : i+1 < p) (v : S × S) :
      C.delta (divide P.R i v) =
        -(divide P.R i) (C.delta v) -
          ∑ j ∈ range i, -(divide P.R j) (divide P.R (i-1-j) v) := by
    simp only [twice,← prod_mk_sum]
    simp only [apply_div,Complex.delta,LinearMap.coe_mk,
      AddHom.coe_mk,C.dm,C.inv,C.sd,hd i hi,map_add,map_neg,map_mul,map_sub,C.sb,map_one,
      ← mul_sum,Prod.mk.injEq,Prod.mk_sub_mk,Prod.neg_mk]
    constructor <;> noncomm_ring
  obtain ⟨w,hw⟩ := H.carry C.delta (fun i => -divide P.R i) hh
  refine ⟨w,hw.trans ?_⟩
  simp [twice,← prod_mk_sum,hb]

end Primitive

namespace Complex

theorem descend (h : C.Exact C.b)
    (proj : ℕ → Module.End (ZMod p) S)
    (hfin : ∀ v, ∃ n, proj (2*(n+1)) v = 0)
    (hd0 : ∀ v, proj 0 (C.d v) = 0)
    (hb0 : ∀ v, proj 0 (C.b*v) = 0)
    (hd : ∀ i v, proj (i+1) (C.d v) = C.d (proj i v))
    (hb : ∀ i v, proj (i+2) (C.b*v) = C.b * proj i v)
    (hu : ∀ i, proj (2*i) 1 = if i = 0 then 1 else 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ g, C.d g = C.b ^ n := by
  obtain ⟨⟨g,z⟩,he⟩ := h
  have he : C.d g + (C.b*z - z) = C.b*1 := by
    simpa [delta,sub_mul] using congrArg Prod.fst he
  have h0 := congrArg (proj 0) he
  rw [map_add,map_sub,hd0,hb0,hb0,zero_add,zero_sub,neg_eq_zero] at h0
  have hs (i : ℕ) := congrArg (proj (2*i+2)) he
  have hs' (i : ℕ) : C.d (proj (2*i+1) g) + (C.b*proj (2*i) z - proj (2*i+2) z)
      = C.b * (if i = 0 then 1 else 0) := by
    simpa only [map_add,map_sub,hd (2*i+1),hb (2*i),hu] using hs i
  have aux (n : ℕ) : ∃ v, C.d v = C.b^(n+1) + proj (2*(n+1)) z := by
    induction n with
    | zero =>
      have hh := hs' 0
      simp [h0] at hh
      rw [← sub_eq_add_neg] at hh
      exact ⟨proj 1 g,by simpa using sub_eq_iff_eq_add.mp hh⟩
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      have hh := hs' (n+1)
      rw [ite_eq_right (Nat.succ_ne_zero n),mul_zero] at hh
      refine ⟨C.b*v + proj (2*(n+1)+1) g,?_⟩
      rw [map_add,C.dm,C.db,C.sb,hv,mul_add,zero_mul,zero_add,← pow_succ',
        eq_neg_of_add_eq_zero_left hh,show 2*(n+1+1) = 2*(n+1)+2 by omega]
      abel
  obtain ⟨n,hn⟩ := hfin z
  obtain ⟨v,hv⟩ := aux n
  exact ⟨_,Nat.succ_pos n,v,by rwa [hn,add_zero] at hv⟩

end Complex

theorem cone_exact {a g : S} (hg : C.d g = C.b * a) (ha : C.d a = 0) : C.Exact a := by
  refine ⟨(g,-a),?_⟩
  simp [Complex.delta,ha,hg,sub_mul]

theorem carry_exact (h2 : (2 : ZMod p) ≠ 0) (P : ℕ → Primitive C)
    {k j : ℕ} (hj : j ≤ k)
    (hs : ∀ i, j ≤ i → i < k → (P i).a (p-1) = (P (i+1)).a 0)
    {g : S} (hg : C.d g = C.b * (P j).a 0) (ha : C.d ((P j).a 0) = 0)
    (hd : ∀ i, i+1 < p → C.d ((P k).letter i) =
      -(∑ l ∈ range i, (P k).letter (i-1-l)*(P k).letter l))
    (hb : C.b = ∑ l ∈ range (p-1), (P k).letter (p-2-l)*(P k).letter l) :
    C.Exact C.b := by
  apply (P k).finish h2 _ hd hb
  have aux (i : ℕ) (h : j ≤ i) (hi : i ≤ k) : C.Exact ((P i).a 0) := by
    induction i, h using Nat.le_induction with
    | base => exact cone_exact C hg ha
    | succ i h ih =>
      rw [← hs i h hi]
      exact (P i).advance h2 (ih (by omega))
  exact aux k hj le_rfl

end Odd
end IndexGeometry.TOP05.MargolisNilpotence
namespace IndexGeometry.TOP05.CarryTensor
open scoped TensorProduct
open TensorAlgebra MargolisNilpotence.Odd CarryPolynomial Finset
set_option maxHeartbeats 1200000
variable {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] [Algebra (ZMod p) B]
local notation "F" => ZMod p
local notation "T" => TensorAlgebra F B
local notation "I" => (ι F (M := B))
local notation "A" => B ⊗[F] B
local notation "G" => B ⊗[F] (B ⊗[F] B)

variable (s : TensorAlgebra (ZMod p) B →ₐ[ZMod p] TensorAlgebra (ZMod p) B) (f : B →ₗ[ZMod p] TensorAlgebra (ZMod p) B)
/-- The triangular action on pairs has diagonal entries v and s(v). Its lower left entry defines the twisted derivation. -/
def act : T →ₐ[F] Module.End F (T × T) :=
  lift F {
    toFun := fun a => {
      toFun := fun v => (I a * v.1, f a * v.1 + s (I a) * v.2)
      map_add' := by intros; simp [mul_add]; abel
      map_smul' := by intros; simp [smul_add] }
    map_add' := by intros; apply LinearMap.ext; intro v; simp [add_mul]; abel
    map_smul' := by intros; apply LinearMap.ext; intro v; simp [smul_add] }

def der : Module.End F T where
  toFun v := (act s f v (1,0)).2
  map_add' := by intros; simp
  map_smul' := by intros; simp

@[simp] lemma di (a : B) : der s f (I a) = f a := by
  simp [der,act]

lemma dm (a b : T) : der s f (a*b) = der s f a*b + s a*der s f b := by
  have aux (x : T) (v : T × T) :
      act s f x v = (x*v.1, der s f x*v.1 + s x*v.2) := by
    induction x using TensorAlgebra.induction generalizing v with
    | algebraMap r => simp [der, Algebra.algebraMap_eq_smul_one]; rfl
    | ι x => rw [di]; simp [act]
    | add x y hx hy =>
      simp only [der,map_add,LinearMap.add_apply,add_mul] at *
      rw [hx v,hy v,Prod.mk_add_mk]; congr 1; abel
    | mul x y hx hy =>
      have h : der s f (x*y) = der s f x*y + s x*der s f y := by
        change (act s f (x*y) (1,0)).2 = _
        rw [map_mul,Module.End.mul_apply,hx]
        simp [hy]
      rw [map_mul,Module.End.mul_apply,hx,hy,h,map_mul]
      simp [mul_assoc,add_mul,mul_add,add_assoc]
  change (act s f (a*b) (1,0)).2 = _
  rw [map_mul,Module.End.mul_apply,aux]
  simp [aux]

@[simp] lemma dscalar (r : F) : der s f (algebraMap F T r) = 0 := by
  simp [der,Algebra.algebraMap_eq_smul_one]

def sig : T →ₐ[F] T := lift F (-I)

@[simp] lemma si (a : B) : sig (I a) = -I a := by simp [sig]
@[simp] lemma ss (v : T) : sig (sig v) = v := by
  induction v using TensorAlgebra.induction <;> simp_all

lemma oddDer (hf : ∀ a, sig (f a) = f a) (v : T) :
    sig (der sig f v) = -der sig f (sig v) := by
  induction v using TensorAlgebra.induction with
  | algebraMap => simp
  | ι => simp [hf]
  | add a b ha hb => simp [ha,hb,add_comm]
  | mul a b ha hb => simp [dm,ha,hb,add_comm]

@[simp] theorem J_tmul (a b : B) : J p (a ⊗ₜ[F] b) = I a * I b := rfl
@[simp] lemma sJ (v : A) : sig (J p v) = J p v := by
  induction v using TensorProduct.inductionOn <;> simp_all

def left : B →ₐ[F] A := Algebra.TensorProduct.includeLeft
def right : B →ₐ[F] A := Algebra.TensorProduct.includeRight
def front : A →ₐ[F] G :=
  (Algebra.TensorProduct.assoc F F F B B B).toAlgHom.comp Algebra.TensorProduct.includeLeft
def back : A →ₐ[F] G := Algebra.TensorProduct.includeRight
variable (Δ : B →ₐ[ZMod p] B ⊗[ZMod p] B)
def first : A →ₐ[F] G :=
  (Algebra.TensorProduct.assoc F F F B B B).toAlgHom.comp
    (Algebra.TensorProduct.map Δ (AlgHom.id F B))
def last : A →ₐ[F] G := Algebra.TensorProduct.map (AlgHom.id F B) Δ

def triple : G →ₗ[F] T := TensorProduct.lift ((LinearMap.mul F T).compl₁₂ I (J p))
@[simp] lemma triple_pure (v : A) (a : B) :
    triple (a ⊗ₜ[F] v) = I a * J p v := rfl
lemma triple_assoc (v : A) (a : B) :
    triple (Algebra.TensorProduct.assoc F F F B B B (v ⊗ₜ[F] a)) = J p v * I a := by
  induction v using TensorProduct.inductionOn <;>
    simp_all [TensorProduct.add_tmul,add_mul,mul_assoc]
lemma trF (v : A) : triple (front v) = J p v * I 1 := triple_assoc v 1
lemma trB (v : A) : triple (back v) = I 1 * J p v := rfl
lemma trFM (v : A) (a : B) :
    triple (front v * back (right a)) = J p v * I a := by
  have h : front v * back (right a) =
      Algebra.TensorProduct.assoc F F F B B B (v ⊗ₜ[F] a) := by
    change Algebra.TensorProduct.assoc F F F B B B (v ⊗ₜ[F] (1:B)) *
      Algebra.TensorProduct.assoc F F F B B B ((1:A) ⊗ₜ[F] a) = _
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [h,triple_assoc]

def df : B →ₗ[F] T := (J p).comp (right.toLinearMap - Δ.toLinearMap + left.toLinearMap)
def kf (w : A) : B →ₗ[F] T :=
  (J p).comp ((LinearMap.mul F A w).comp Δ.toLinearMap)
abbrev diff := der sig (df Δ)
abbrev K (w : A) := der sig (kf Δ w)
@[simp] lemma df_apply (a : B) : df Δ a = I 1 * I a - J p (Δ a) + I a * I 1 := by
  change J p (1 ⊗ₜ[F] a - Δ a + a ⊗ₜ[F] 1) = _
  simp
@[simp] lemma kf_apply (w : A) (a : B) : kf Δ w a = J p (w * Δ a) := rfl
lemma dJ (v : A) : diff Δ (J p v) =
    I 1 * J p v - triple (first Δ v) + triple (last Δ v) - J p v * I 1 := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,mul_add,add_mul]; abel
  | tmul a b =>
    rw [J_tmul,dm,di,di,si,df_apply,df_apply]
    change _ = _ - triple (Algebra.TensorProduct.assoc F F F B B B (Δ a ⊗ₜ[F] b)) +
      triple (a ⊗ₜ[F] Δ b) - _
    rw [triple_assoc,triple_pure]
    noncomm_ring
lemma kJ (w v : A) : K Δ w (J p v) =
    triple (front w * first Δ v) - triple (back w * last Δ v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,mul_add]; abel
  | tmul a b =>
    rw [J_tmul,dm,di,di,si,kf_apply,kf_apply]
    change _ = triple (Algebra.TensorProduct.assoc F F F B B B (w ⊗ₜ[F] (1:B)) *
      Algebra.TensorProduct.assoc F F F B B B (Δ a ⊗ₜ[F] b)) -
      triple (((1:B) ⊗ₜ[F] w) * (a ⊗ₜ[F] Δ b))
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      one_mul,one_mul,triple_assoc,triple_pure,neg_mul,sub_eq_add_neg]

lemma sd (v : T) : sig (diff Δ v) = -diff Δ (sig v) :=
  oddDer _ (by intro; simp) v
lemma sk (w : A) (v : T) : sig (K Δ w v) = -K Δ w (sig v) :=
  oddDer _ (by intro; simp) v

/-- Coassociativity and the additive carry identity cancel the middle terms on generators. -/
lemma dk (hc : coassoc p Δ) (w : A)
    (hw : front w + first Δ w = back w + last Δ w) (v : T) :
    diff Δ (K Δ w v) + K Δ w (diff Δ v) = J p w * v - v * J p w := by
  induction v using TensorAlgebra.induction with
  | algebraMap r =>
    simp only [diff,K,dscalar,map_zero,add_zero,Algebra.commutes r,sub_self]
  | add a b ha hb =>
    simp only [map_add,add_mul,mul_add]
    rw [add_add_add_comm,ha,hb]; abel
  | mul a b ha hb =>
    simp only [dm,map_add,ss,sd,sk] 
    rw [eq_sub_of_add_eq ha,eq_sub_of_add_eq hb]
    noncomm_ring
  | ι a =>
    have ht : first Δ (Δ a) = last Δ (Δ a) := hc a
    have h := congrArg triple (congrArg (fun t => t * last Δ (Δ a)) hw)
    simp only [add_mul,map_add] at h
    simp only [di,kf_apply,df_apply,dJ,kJ,map_add,map_sub,dm,si,map_mul,ht,map_one,mul_one]
    rw [eq_sub_of_add_eq h]
    noncomm_ring

def X1 (a : B) : G := front (left a)
def X2 (a : B) : G := front (right a)
def X3 (a : B) : G := back (right a)
lemma fl (a : B) : first Δ (left a) = front (Δ a) := rfl
lemma fr (a : B) : first Δ (right a) = X3 (p := p) a := by
  change Algebra.TensorProduct.assoc F F F B B B (Δ 1 ⊗ₜ[F] a) = _
  rw [map_one]; rfl
lemma ll (a : B) : last Δ (left a) = X1 (p := p) a := by
  change a ⊗ₜ[F] Δ 1 = _
  rw [map_one]; rfl
lemma lr (a : B) : last Δ (right a) = back (Δ a) := rfl
lemma bl (a : B) : back (left a) = X2 (p := p) a := rfl

def pair (p : ℕ) [Fact p.Prime] {B : Type} [CommRing B] [Algebra (ZMod p) B]
    (a : B) : B ⊗[ZMod p] B := W p (left a) (right a)

lemma mapW {R S : Type} [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
    (h : R →ₐ[F] S) (a b : R) :
    h (W p a b) = W p (h a) (h b) := by simp [W]

lemma coc (h2 : p ≠ 2) (x : B) (hx : Δ x = left x + right x) (hn : x^p = 0) :
    let w := pair p x
    front w + first Δ w = back w + last Δ w ∧
    front w * first Δ w = back w * last Δ w := by
  simp only [pair,mapW,fl,fr,ll,lr,hx,map_add,bl]
  exact ⟨additive p (X1 x) (X2 x) (X3 x),multiplicative p (X1 x) (X2 x) (X3 x) h2
    (by simp [X1,← map_pow,hn]) (by simp [X2,← map_pow,hn]) (by simp [X3,← map_pow,hn])⟩

/-- The multiplicative cocycle makes K kill the carry, while the additive cocycle makes it closed. -/
def complex (hc : coassoc p Δ) (h2 : p ≠ 2) (x : B)
    (hx : Δ x = left x + right x) (hn : x^p = 0) : Complex p T where
  σ := sig
  d := diff Δ
  K := K Δ (pair p x)
  b := J p (pair p x)
  inv := ss
  db := by
    have h := congrArg triple (coc Δ h2 x hx hn).1
    rw [map_add,map_add,trF,trB] at h
    rw [dJ,eq_sub_of_add_eq h.symm]; abel
  kb := by rw [kJ,(coc Δ h2 x hx hn).2,sub_self]
  sb := sJ _
  sd v := by rw [sd,neg_neg]
  sk := sk _ _
  dm := dm _ _
  km := dm _ _
  dk := dk Δ hc _ (coc Δ h2 x hx hn).1

/-- Apply the initial polynomial relation in three slots, then concatenate. -/
lemma start (x y z : B) (hx : Δ x = left x + right x) (hn : x^p = 0)
    (hy : Δ y = left y + right y)
    (hz : Δ z = left z + right z + left x * right y) :
    ∃ g, diff Δ g = J p (pair p x) * I (y^p) := by
  refine ⟨J p (L p (left x,left y,left z) (right x,right y,right z)),?_⟩
  rw [dJ,← trB,← trF,← trFM,← map_sub,← map_add,← map_sub]
  apply congrArg triple
  have h := initial p (R := G) (X1 x,X1 y,X1 z) (X2 x,X2 y,X2 z) (X3 x,X3 y,X3 z)
    (by simp [X1,← map_pow,hn])
  simp only [L,pair,mapW,map_add,map_mul,fl,fr,ll,lr,hx,hy,hz,bl,map_pow]
  exact h
section
def Df (a : B) : B →ₗ[F] T := (I).comp (LinearMap.mul F B a)
abbrev D (a : B) := der (AlgHom.id F T) (Df a)
@[simp] lemma Di (a b : B) : D (p := p) a (I b) = I (a*b) := di (AlgHom.id F T) (Df a) b
lemma Dm (a : B) (v w : T) : D a (v*w) = D a v*w + v*D a w := dm _ _ _ _
lemma DJ (a : B) (v : A) : D a (J p v) = J p ((left a + right a)*v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp [mul_add,hx,hy]
  | tmul b c =>
    rw [J_tmul,Dm,Di,Di,add_mul]
    change _ = J p (a ⊗ₜ[F] (1:B) * (b ⊗ₜ[F] c) + (1:B) ⊗ₜ[F] a * (b ⊗ₜ[F] c))
    simp [Algebra.TensorProduct.tmul_mul_tmul]

lemma Ds (a : B) (v : T) : sig (D a v) = D a (sig v) := by
  induction v using TensorAlgebra.induction with
  | algebraMap => simp [D]
  | ι => rw [Di,si,si,map_neg,Di]
  | add x y hx hy => simp [hx,hy]
  | mul x y hx hy => simp [Dm,hx,hy]

lemma dD (a : B) (ha : Δ a = left a + right a) (v : T) :
    diff Δ (D a v) - D a (diff Δ v) = sig v * I a - I a * v := by
  induction v using TensorAlgebra.induction with
  | algebraMap r => simp [D,diff,Algebra.commutes r]
  | add x y hx hy =>
    simp only [map_add,add_mul,mul_add]
    rw [add_sub_add_comm,hx,hy]; abel
  | mul x y hx hy =>
    rw [Dm,dm,map_add,map_add,dm,dm,Dm,Dm,Ds,map_mul,
      sub_eq_iff_eq_add.mp hx,sub_eq_iff_eq_add.mp hy]
    noncomm_ring
  | ι b =>
    rw [Di,di,di,df_apply,df_apply,map_add,map_sub,Dm,Dm,Di,Di,DJ,map_mul Δ,ha,si,mul_one]
    noncomm_ring

variable {Δ} {x : B}
variable (hc : coassoc p Δ) (h2 : p ≠ 2) (hx : Δ x = left x + right x) (hn : x^p = 0)
def prim (a : B) (ha : Δ a = left a + right a) :
    Primitive (complex Δ hc h2 x hx hn) where
  a i := I (a^(i+1))
  D := D a
  sa _ := si _
  Ds := Ds a
  Dm := Dm a
  Da i := by rw [Di,← pow_succ']
  Db := by
    change D a (J p (pair p x)) = K Δ (pair p x) (I (a^1))
    rw [DJ,pow_one,di,kf_apply,ha,mul_comm]
  dD v := by rw [Nat.zero_add,pow_one]; exact dD Δ a ha v

lemma primPower (y : B) (hy : Δ y = left y + right y) (j : ℕ) :
    Δ (y^(p^j)) = left (y^(p^j)) + right (y^(p^j)) := by
  nontriviality A
  have : CharP A p := (Algebra.charP_iff F A p).mp inferInstance
  rw [map_pow,hy,add_pow_char_pow,map_pow,map_pow]

lemma diff_cycle (y : B) (hy : Δ y = left y + right y) : diff Δ (I y) = 0 := by
  change Δ y = y ⊗ₜ[F] 1 + 1 ⊗ₜ[F] y at hy
  rw [di,df_apply,hy,map_add,J_tmul,J_tmul]; abel

lemma left_right (a b : B) : left a * right b = a ⊗ₜ[F] b := by
  change a ⊗ₜ[F] (1:B) * ((1:B) ⊗ₜ[F] b) = _
  simp [Algebra.TensorProduct.tmul_mul_tmul]

def term (a : B) (i : ℕ) : T := weight p i • I (a^i)
lemma pairJ (a : B) :
    J p (pair p a) = ∑ i ∈ Ico 1 p, term (p := p) a i * term a (p-i) := by
  rw [pair,W,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_pow,← map_pow,← Algebra.smul_def,← Algebra.smul_def,smul_mul_assoc,
    mul_smul_comm,left_right,map_smul,map_smul,J_tmul]
  rw [term,term,smul_mul_assoc,mul_smul_comm]; rfl
lemma carry_eq (a : B) : carry p a = J p (pair p a) := by
  rw [carry,pairJ]
  refine sum_congr rfl fun i _ => ?_
  rw [term,term,smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv]; rfl

lemma pair_rev (a : B) : J p (pair p a) =
    ∑ j ∈ range (p-1), term (p := p) a (p-2-j+1) * term a (j+1) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [pair,W] -- use symmetry to reverse the exponent order
  rw [← W,symmetry,mapW_aux]
  where
    mapW_aux : J p (W p (right a) (left a)) =
        ∑ j ∈ range (p-1), term (p := p) a (p-2-j+1) * term a (j+1) := by
      rw [W,map_sum,sum_Ico_eq_sum_range]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [mul_comm,← map_pow,← map_pow,← Algebra.smul_def,← Algebra.smul_def,
        smul_mul_assoc,mul_smul_comm,left_right,map_smul,map_smul,J_tmul,
        term,term,smul_mul_assoc,mul_smul_comm,show p-(1+j) = p-2-j+1 by omega,add_comm 1]
      rfl

lemma divided (a : B) (ha : Δ a = left a + right a) (n : ℕ) (hn : n < p) :
    weight p n • J p (Δ (a^n)) =
      ∑ j ∈ range (n+1), term (p := p) a (n-j) * term a j := by
  rw [map_pow,ha,add_comm,add_pow,map_sum,smul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [mul_comm _ (↑(n.choose j) : A),← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul F]
  rw [mul_comm,← map_pow,← map_pow,left_right,map_smul,J_tmul,
    smul_smul,weight_choose hn (by omega),term,term,smul_mul_assoc,mul_smul_comm,
    smul_smul,mul_comm]

lemma divided_diff (a : B) (ha : Δ a = left a + right a) (i : ℕ) (hi : i+1 < p) :
    diff Δ (term a (i+1)) =
      -(∑ j ∈ range i, term a (i-1-j+1) * term a (j+1)) := by
  have ht : term (p := p) a 0 = I 1 := by simp [term,weight]
  rw [term,map_smul,di,df_apply,smul_add,smul_sub,divided a ha _ hi,
    sum_range_succ,sum_range_succ',Nat.sub_self,Nat.sub_zero,ht]
  have e : (∑ j ∈ range i, term (p := p) a (i+1-(j+1)) * term a (j+1)) =
      ∑ j ∈ range i, term (p := p) a (i-1-j+1) * term a (j+1) := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show i+1-(j+1) = i-1-j+1 by omega]
  rw [e,show term (p := p) a (i+1) = weight p (i+1) • I (a^(i+1)) from rfl,mul_smul_comm,smul_mul_assoc]
  abel

include hc h2 hx hn in
lemma cone (u : ℕ) (hu : 0 < u) (y z : B) (he : y^(p^u) = x)
    (hy : Δ y = left y + right y)
    (hz : Δ z = left z + right z + left x * right y) :
    (complex Δ hc h2 x hx hn).Exact (J p (pair p x)) := by
  have htwo : (2 : F) ≠ 0 := by
    have hp := (Fact.out : p.Prime).two_le
    simpa using (show (↑(2 : ℕ) : F) ≠ 0 from by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  let P := fun i => prim hc h2 hx hn _ (primPower y hy i)
  obtain ⟨g,hg⟩ := start Δ x y z hx hn hy hz
  refine carry_exact (complex Δ hc h2 x hx hn) htwo P (j := 1) (k := u) hu ?_ (g := g) ?_ ?_ ?_ ?_
  · intro i _ _
    change I ((y^(p^i))^(p-1+1)) = I ((y^(p^(i+1)))^1)
    rw [Nat.sub_add_cancel (Fact.out : p.Prime).pos,pow_one,← pow_mul,← pow_succ]
  · change diff Δ g = J p (pair p x) * I ((y^(p^1))^1)
    simpa using hg
  · change diff Δ (I ((y^(p^1))^1)) = 0
    rw [pow_one]; exact diff_cycle _ (primPower y hy 1)
  · intro i hi
    exact divided_diff _ (primPower y hy u) i hi
  · change J p (pair p x) =
      ∑ j ∈ range (p-1), term (p := p) (y^(p^u)) (p-2-j+1) * term (y^(p^u)) (j+1)
    rw [he,pair_rev]
end

open Polynomial
/-- Record length by multiplying each generator by a central indeterminate. -/
def grade : T →ₐ[F] Polynomial T :=
  lift F {
    toFun := fun a => C (I a) * X
    map_add' := by intros; simp [add_mul]
    map_smul' := by intros; ext n; simp }

def proj (i : ℕ) : Module.End F T where
  toFun a := (grade a).coeff i
  map_add' := by intros; simp
  map_smul' := by intros; simp

lemma pr0 (a : B) (v : T) : proj 0 (I a * v) = 0 := by
  simp [proj,grade,mul_assoc]
lemma pr (i : ℕ) (a : B) (v : T) : proj (i+1) (I a * v) = I a * proj i v := by
  simp [proj,grade,mul_assoc,coeff_C_mul,coeff_X_mul]

lemma pb0 (w : A) (v : T) : proj 0 (J p w * v) = 0 := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp [add_mul,ha,hb]
  | tmul a b => rw [J_tmul,mul_assoc,pr0]
lemma pb1 (w : A) (v : T) : proj 1 (J p w * v) = 0 := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp [add_mul,ha,hb]
  | tmul a b => rw [J_tmul,mul_assoc,pr,pr0,mul_zero]
lemma pb (w : A) (i : ℕ) (v : T) : proj (i+2) (J p w * v) = J p w * proj i v := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp [add_mul,ha,hb]
  | tmul a b => rw [J_tmul,mul_assoc,pr,pr,mul_assoc]

lemma word_ind {P : T → Prop} (one : P 1)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : F) a, P a → P (r • a))
    (pre : ∀ (b : B) a, P a → P (I b * a)) (v : T) : P v := by
  have aux (u a : T) (ha : P a) : P (u*a) := by
    induction u using TensorAlgebra.induction generalizing a with
    | algebraMap r => rw [← Algebra.smul_def]; exact smul _ _ ha
    | ι b => exact pre _ _ ha
    | add x y hx hy => rw [add_mul]; exact add _ _ (hx a ha) (hy a ha)
    | mul x y hx hy => rw [mul_assoc]; exact hx _ (hy _ ha)
  simpa using aux v 1 one

lemma dpre (a : B) (v : T) : diff Δ (I a * v) =
    J p (right a - Δ a + left a) * v - I a * diff Δ v := by
  rw [dm,di,si,neg_mul,← sub_eq_add_neg]; rfl

lemma pd (v : T) : proj 0 (diff Δ v) = 0 ∧
    ∀ i, proj (i+1) (diff Δ v) = diff Δ (proj i v) := by
  induction v using word_ind with
  | one =>
    have h : diff Δ 1 = 0 := by simpa using (dm sig (df Δ) 1 1).symm
    refine ⟨by rw [h,map_zero],fun i => ?_⟩
    have hu : proj i (1 : T) = if i = 0 then 1 else 0 := by simp [proj,coeff_one]
    rw [h,map_zero,hu]; split <;> simp [h]
  | add x y hx hy => simp only [map_add,hx.1,hy.1,hx.2,hy.2,add_zero,true_and,forall_const]
  | smul r x hx => simp only [map_smul,hx.1,hx.2,smul_zero,true_and,forall_const]
  | pre b a ha =>
    rw [dpre]
    refine ⟨by rw [map_sub,pb0,pr0,sub_zero],fun i => ?_⟩
    cases i with
    | zero => rw [map_sub,pb1,pr,ha.1,mul_zero,sub_zero,pr0,map_zero]
    | succ i => rw [map_sub,pb,pr,ha.2,pr,dpre]

lemma finite (v : T) : ∃ n, proj (2*(n+1)) v = 0 := by
  refine ⟨(grade v).natDegree,?_⟩
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma unitProj (i : ℕ) : proj (2*i) (1 : T) = if i = 0 then 1 else 0 := by
  simp [proj,coeff_one]

/-- A positive concatenation power of the carry is exact for the signed tensor differential. -/
theorem result :
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ {B : Type} [CommRing B] [Algebra (ZMod p) B]
    (Δ : B →ₐ[ZMod p] B ⊗[ZMod p] B), coassoc p Δ →
  ∀ (u : ℕ), 0 < u → ∀ (y z : B),
    let x := y^(p^u)
    x^p = 0 →
    Δ y = y ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] y →
    Δ z = z ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] z + x ⊗ₜ[ZMod p] y →
    ∃ (σ : TensorAlgebra (ZMod p) B →ₐ[ZMod p] TensorAlgebra (ZMod p) B)
      (d : Module.End (ZMod p) (TensorAlgebra (ZMod p) B)),
      (∀ a, σ (ι (ZMod p) a) = -ι (ZMod p) a) ∧
      (∀ v, σ (σ v) = v) ∧
      (∀ a, d (ι (ZMod p) a) = ι (ZMod p) (1 : B) * ι (ZMod p) a -
        J p (Δ a) + ι (ZMod p) a * ι (ZMod p) (1 : B)) ∧
      (∀ v w, d (v*w) = d v*w + σ v*d w) ∧
      ∃ n : ℕ, 0 < n ∧ ∃ g, d g = carry p x ^ n := by
  intro p hp h2 B _ _ Δ hc u hu y z x hn hy hz
  have hx : Δ x = left x + right x := primPower y hy u
  have hz' : Δ z = left z + right z + left x * right y := by
    rw [left_right]; exact hz
  refine ⟨sig,diff Δ,si,ss,fun a => ?_,dm _ _,?_⟩
  · rw [di,df_apply]
  rw [carry_eq]
  exact (complex Δ hc h2 x hx hn).descend (cone hc h2 hx hn u hu y z rfl hy hz')
    proj finite (fun v => (pd Δ v).1) (pb0 _) (fun i v => (pd Δ v).2 i) (pb _) unitProj

end IndexGeometry.TOP05.CarryTensor
