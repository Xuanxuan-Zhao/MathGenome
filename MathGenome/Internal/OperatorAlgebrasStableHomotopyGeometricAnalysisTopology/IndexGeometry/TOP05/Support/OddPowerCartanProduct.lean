import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerEvaluation

noncomputable section
open CategoryTheory P202Specs.SingularChains
open P202Specs.RelativeSingularChains (Pair)
universe w
namespace IndexGeometry.TOP05.OddCartan
open ProductSpec OddPowerSpec OddEvaluationSpec OddDiagonalSpec OddEvaluation
open OrdinaryProducts OddDiagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {p n m : ℕ} {X : TopCat.{w}}
open RelativeLaws (ExactOn move)
abbrev mult (p : ℕ) := LinearMap.mul ℤ (ZMod p)
lemma rotate_eval (ho : Odd p) (a : Co X n (ZMod p)) (k : ℕ)
    {z : Tensor X} (hz : z ∈ piece X p m) : evaluate a ((t X ^ k) z) = evaluate a z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply,ih (rotate_piece hz),← pair_const a 0]
    exact pair_rotate ho (fun _ => a) (fun _ => a) (fun _ => rfl) rfl hz

/-- The triangular part of the even resolution diagonal pairs to zero,
including when both input degrees are odd. -/
lemma triangular_zero (ho : Odd p) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    {r s : ℕ} {x y : Tensor X} (hx : x ∈ piece X p r) (hy : y ∈ piece X p s) :
    (∑ j ∈ Finset.range p, ∑ k ∈ Finset.range j,
      evaluate a ((t X ^ k) x) * evaluate b ((t X ^ j) y)) = 0 := by
  have h : (∑ j ∈ Finset.range p, (j : ZMod p)) = 0 := by
    rw [← Nat.cast_sum,Finset.sum_range_id]
    obtain ⟨k,rfl⟩ := ho
    rw [Nat.add_sub_cancel,show (2*k+1)*(2*k) = ((2*k+1)*k)*2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.cast_mul,ZMod.natCast_self,zero_mul]
  simp only [rotate_eval ho a _ hx,rotate_eval ho b _ hy,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,← Finset.sum_mul,h,zero_mul]

section Periodic
variable {A : Type*} [AddCommGroup A]

/-- Telescoping the first rotation in the odd-odd part of Δ(e₂ᵣ). -/
lemma triangle_first (p : ℕ) (f : ℕ → ℕ → A) :
    (∑ j ∈ Finset.range p, ∑ k ∈ Finset.range j, (f (k+1) j - f k j)) =
    (∑ j ∈ Finset.range p, f j j) - ∑ j ∈ Finset.range p, f 0 j := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_range_sub (fun k => f k j) j

lemma triangle_second_aux (p : ℕ) (f : ℕ → ℕ → A) :
    (∑ j ∈ Finset.range p, ∑ k ∈ Finset.range j, (f k (j+1) - f k j)) =
    (∑ k ∈ Finset.range p, f k p) - ∑ k ∈ Finset.range p, f k (k+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_sub_distrib,
      Finset.sum_range_succ (fun k => f k (p+1)),Finset.sum_range_succ (fun k => f k (k+1))]
    abel

lemma triangle_second (p : ℕ) (f : ℕ → ℕ → A) (hf : ∀ k, f k p = f k 0) :
    (∑ j ∈ Finset.range p, ∑ k ∈ Finset.range j, (f k (j+1) - f k j)) =
    (∑ k ∈ Finset.range p, f k 0) - ∑ k ∈ Finset.range p, f k (k+1) := by
  rw [triangle_second_aux]; simp only [hf]

lemma triangle_both (p : ℕ) (f : ℕ → ℕ → A) (hf : ∀ k, f k p = f k 0) :
    (∑ j ∈ Finset.range p, ∑ k ∈ Finset.range j, (f (k+1) (j+1) - f k j)) =
    (∑ k ∈ Finset.range p, f k 0) - ∑ j ∈ Finset.range p, f 0 j := by
  have h := triangle_first p (fun k j => f k (j+1))
  have e : (∑ j ∈ Finset.range p, f 0 (j+1)) = ∑ j ∈ Finset.range p, f 0 j := by
    rw [← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_range_sub (f 0),hf,sub_self]
  rw [e] at h
  rw [← sub_add_sub_cancel (∑ k ∈ Finset.range p, f k 0)
        (∑ k ∈ Finset.range p, f k (k+1)) (∑ j ∈ Finset.range p, f 0 j),
      ← triangle_second p f hf,← h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  abel
end Periodic

def unscaled (D : Diagonal.{w} p) (i : ℕ) (a : Co X n (ZMod p)) :
    Co X (deg p i n) (ZMod p) :=
  if 2*i ≤ n then (evaluate a).comp (realize (D.D ((n-2*i)*(p-1))) X (deg p i n)) else 0

def raw (D : Diagonal.{w} p) (a : Co X m (ZMod p)) (r : ℕ) :
    Co X (p*m-r) (ZMod p) :=
  (evaluate a).comp (realize (D.D r) X (p*m-r))

def evenTerm (D : Diagonal.{w} p) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    (l : ℕ) (r : ℕ × ℕ) : Co X l (ZMod p) :=
  if h : Even r.1 ∧ Even r.2 ∧ p*m-r.1 + (p*n-r.2) = l then
    move h.2.2 (cup (mult p) rfl (raw D a r.1) (raw D b r.2))
  else 0

def fullTerms (D : Diagonal.{w} p) (i : ℕ) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) :=
  ∑ r ∈ Finset.HasAntidiagonal.antidiagonal ((m+n-2*i)*(p-1)),
    evenTerm D a b (deg p i (m+n)) r

def FullLaw (D : Diagonal.{w} p) : Prop :=
  ∀ (X : TopCat.{w}) (U V : Set X) (i m n : ℕ) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)),
    2*i ≤ m+n → d a = 0 → d b = 0 → pull (Pair.mk X U).inclusion a = 0 →
    pull (Pair.mk X V).inclusion b = 0 →
    ExactOn {U,V} (unscaled D i (cup (mult p) rfl a b) -
      (-1 : ZMod p)^(p.choose 2*m*n) • fullTerms D i a b)

/-- A chain action on model families. The arity k can be either p or 2p. -/
structure Resolution (k : ℕ) where
  op : ℕ → Module.End ℤ Family.{w}
  grade : ∀ j {r x}, homogeneous k r x → homogeneous k r (op j x)
  commute : ∀ j r x, diff r (op j x) = op j (diff r x)
  square : ∀ j {r x}, homogeneous k r x → op (j+1) (op j x) = 0

def cyclic (p : ℕ) : Resolution.{w} p where
  op j := {
    toFun := coeff p j
    map_add' := by intros; funext n; simp [coeff]
    map_smul' := by intros; funext n; simp [coeff] }
  grade j := coeff_grade j
  commute j r := diff_coeff r p j
  square j := coeff_sq j

variable {k : ℕ}

/-- Only agreement on the point is needed at index zero. The remainder is
in the image of a resolution differential and is killed by the next one. -/
lemma Resolution.fill (R : Resolution.{w} k) (x : ℕ → Family.{w})
    (hg : ∀ i, homogeneous k i (x i)) (hz : x 0 0 = 0) (hc : diff 0 (x 0) = 0)
    (hs : ∀ i, diff (i+1) (x (i+1)) = R.op i (x i)) (i : ℕ) :
    ∃ y z : Family.{w}, homogeneous k (i+1) y ∧ diff (i+1) y = x i - z ∧
      R.op i z = 0 ∧ (z = 0 ∨ ∃ j u, i = j+1 ∧ homogeneous k i u ∧ z = R.op j u) := by
  induction i with
  | zero =>
    obtain ⟨hy,he⟩ := primitive_spec (hg 0) hc (fun _ => hz)
    exact ⟨_,0,hy,by rw [he,sub_zero],map_zero _,Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨y,z,hy,he,hz',_⟩ := ih
    have h : diff (i+1) (x (i+1) - R.op i y) = 0 := by
      rw [diff_sub,hs,R.commute,he,map_sub,hz',sub_zero,sub_self]
    obtain ⟨hb,hd⟩ := primitive_spec (grade_sub (hg _) (R.grade i hy)) h (by omega)
    exact ⟨_,_,hb,hd,R.square i hy,Or.inr ⟨i,y,rfl,hy,rfl⟩⟩

lemma Resolution.exact (R : Resolution.{w} k) (x : ℕ → Family.{w})
    (hg : ∀ i, homogeneous k i (x i)) (hz : x 0 0 = 0) (hc : diff 0 (x 0) = 0)
    (hs : ∀ i, diff (i+1) (x (i+1)) = R.op i (x i))
    (S : Set (Set X)) (f : Tensor X →ₗ[ℤ] ZMod p)
    (hf : ∀ v, f (dT X v) = 0)
    (hr : ∀ {r y}, homogeneous k r y → ∀ l, ∀ U ∈ S,
      pull (Pair.mk X U).inclusion (f.comp (realize y X l)) = 0)
    (ht : ∀ j {r y}, homogeneous k r y → ∀ l (s : Simplex X l), f (value (R.op j y) s) = 0)
    (i l : ℕ) : ExactOn S (f.comp (realize (x i) X l)) := by
  obtain ⟨y,z,hy,he,_,hrem⟩ := R.fill x hg hz hc hs i
  have ev {q : ℕ} (s : Simplex X q) : f (value (diff (i+1) y) s) = f (value (x i) s) := by
    have hv : f (value z s) = 0 := by
      rcases hrem with h|⟨j,u,_,hu,h⟩
      · simp [h,value]
      · rw [h]; exact ht j hu _ s
    rw [he]
    simp only [value,Pi.sub_apply,map_sub] at hv ⊢
    rw [hv,sub_zero]
  constructor
  · rintro rfl
    apply on_basis
    intro s
    simp only [LinearMap.comp_apply,realize,extend_single,LinearMap.zero_apply,← ev]
    exact (congrArg f (push_d (show Model 0 ⟶ X from s.down) (y 0))).trans (hf _)
  · rintro j rfl
    refine ⟨(-1 : ℤ)^i • f.comp (realize y X j),?_,?_⟩
    · intro U hU
      have h := hr hy j U hU
      unfold pull at *
      rw [LinearMap.smul_comp,h,smul_zero]
    apply on_basis
    intro s
    have h := ev s
    rw [value_diff,map_sub,hf,map_zsmul,zero_sub,pow_succ',neg_mul,one_mul,neg_smul,neg_neg] at h
    simp only [move,LinearMap.comp_apply,realize,extend_single]
    exact h

namespace Koszul
open Equiv
variable {q : ℕ}

def pre (d : Fin q → ℕ) (k : Fin q) : ℤ :=
  ∏ i, if i < k then (-1:ℤ) ^ d i else 1

def factor (σ : Perm (Fin q)) (i j : Fin q) : ℤ :=
  if i < j ∧ σ j < σ i then -1 else 1

def sg (σ : Perm (Fin q)) (d : Fin q → ℕ) : ℤ :=
  ∏ j, ∏ i, (factor σ i j) ^ (d i * d j)

def reord {A : Type*} (σ : Perm (Fin q)) (d : Fin q → A) (i : Fin q) := d (σ.symm i)

lemma pre_sq (d : Fin q → ℕ) (k : Fin q) : pre d k * pre d k = 1 := by
  unfold pre
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split
  · rw [← mul_pow]; simp
  · simp

lemma pre_reord (σ : Perm (Fin q)) (d : Fin q → ℕ) (k : Fin q) :
    pre (reord σ d) (σ k) = ∏ i, if σ i < σ k then (-1:ℤ)^d i else 1 := by
  unfold pre
  rw [← Equiv.prod_comp σ]
  simp [reord]

lemma sg_step (σ : Perm (Fin q)) (d : Fin q → ℕ) (k : Fin q) :
    sg σ (Function.update d k (d k + 1)) =
      sg σ d * (pre d k * pre (reord σ d) (σ k)) := by
  let a := fun i : Fin q => if i = k then (1:ℕ) else 0
  have he : Function.update d k (d k+1) = fun i => d i + a i := by
    funext i; by_cases hi : i=k <;> simp [hi,a]
  have h (i j : Fin q) : factor σ i j ^ ((d i+a i)*(d j+a j)) =
      factor σ i j ^ (d i*d j) *
        ((if i=k then factor σ k j ^ d j else 1) *
         (if j=k then factor σ i k ^ d i else 1)) := by
    by_cases hi : i=k <;> by_cases hj : j=k
    · simp [hi,hj,factor]
    · simp [hi,hj,a,add_mul,pow_add]
    · simp [hi,hj,a,mul_add,pow_add]
    · simp [hi,hj,a]
  rw [he,pre_reord]
  unfold sg pre
  simp only [h,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  rw [Finset.prod_comm (f := fun j i => if j=k then factor σ i k ^ d i else 1)]
  simp only [Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases lt_trichotomy i k with hi|hi|hi
  · have hn := σ.injective.ne hi.ne
    rcases lt_or_gt_of_ne hn with h1|h1
    · simp [factor,hi,h1,hi.not_gt,h1.not_gt,← mul_pow]
    · simp [factor,hi,h1,hi.not_gt,h1.not_gt]
  · simp [hi,factor]
  · have hn := σ.injective.ne hi.ne
    rcases lt_or_gt_of_ne hn with h1|h1 <;> simp [factor,hi,h1,hi.not_gt,h1.not_gt]

lemma sg_const (σ : Perm (Fin q)) (m : ℕ) :
    sg σ (fun _ => m) = (σ.sign : ℤ)^m := by
  rw [Perm.sign_eq_prod_prod_Iio]
  simp only [sg,Units.coe_prod,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_filter_of_ne (p := fun i => i < j) (by
    intro i _ h; by_contra hn; simp [factor,hn] at h)]
  have he : Finset.univ.filter (fun i => i < j) = Finset.Iio j := by ext; simp
  rw [he]
  apply Finset.prod_congr rfl
  intro i hi
  have hij := Finset.mem_Iio.mp hi
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h|h
  · simp [factor,h,h.not_gt]
  · simp [factor,hij,h,h.not_gt]
    rw [pow_mul]
    rcases Nat.even_or_odd m with hm|hm
    · rw [hm.neg_one_pow,one_pow]
    · rw [hm.neg_one_pow,hm.neg_one_pow]

lemma reord_mul {A : Type*} (σ τ : Perm (Fin q)) (x : Fin q → A) :
    reord (τ * σ) x = reord τ (reord σ x) := rfl

lemma reord_up {A : Type*} (σ : Perm (Fin q)) (x : Fin q → A) (k : Fin q) (a : A) :
    reord σ (Function.update x k a) = Function.update (reord σ x) (σ k) a := by
  funext i
  obtain ⟨i,rfl⟩ := σ.surjective i
  by_cases h : i = k <;> simp [h,reord]

lemma sg_mul (σ τ : Perm (Fin q)) (d : Fin q → ℕ) :
    sg (τ * σ) d = sg σ d * sg τ (reord σ d) := by
  by_cases h : ∀ k, d k = 0
  · simp [sg,reord,h]
  push Not at h
  obtain ⟨k,hk⟩ := h
  let e := Function.update d k (d k-1)
  have hd : d = Function.update e k (e k+1) := by
    simp [e,Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  have hi := sg_mul σ τ e
  rw [hd,sg_step,sg_step,reord_up σ e k (e k+1)]
  have hf : reord σ e (σ k) = e k := by simp [reord]
  rw [show Function.update (reord σ e) (σ k) (e k+1) =
        Function.update (reord σ e) (σ k) (reord σ e (σ k)+1) by rw [hf],
    sg_step,hi,reord_mul,Perm.mul_apply]
  generalize h1 : pre (reord σ e) (σ k) = z
  have hz := pre_sq (reord σ e) (σ k)
  rw [h1] at hz
  symm
  apply Eq.trans _ (show _ * (z*z) = _ by rw [hz,mul_one])
  ring
termination_by ∑ i, d i
decreasing_by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : i=k <;> simp [hi]
  · exact ⟨k,Finset.mem_univ k,by simp; omega⟩

def left (q : ℕ) := (finRotate q).symm

lemma left_succ (i : Fin q) : left (q+1) i.succ = i.castSucc := by
  apply Fin.ext
  rw [left,coe_finRotate_symm_of_ne_zero (Fin.succ_ne_zero i)]
  simp

lemma left_zero : left (q+1) 0 = Fin.last q := by
  exact (finRotate _).symm_apply_eq.mpr finRotate_last.symm

lemma sg_left (d : Fin (q+1) → ℕ) :
    sg (left (q+1)) d = (-1:ℤ) ^ (d 0 * ∑ i : Fin q, d i.succ) := by
  rw [Finset.mul_sum,← Finset.prod_pow_eq_pow_sum,sg,Fin.prod_univ_succ]
  have h0 (i : Fin (q+1)) : factor (left (q+1)) i 0 = 1 := by
    simp [factor]
  simp only [h0,one_pow,Finset.prod_const_one,one_mul]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fin.prod_univ_succ]
  have he : factor (left (q+1)) 0 j.succ = -1 := by
    simp [factor,left_zero,left_succ,Fin.castSucc_lt_last]
  rw [he]
  suffices h : ∀ i : Fin q, factor (left (q+1)) i.succ j.succ = 1 by simp [h]
  intro i
  simp [factor,left_succ]; exact fun h => h.le

lemma sg_id (d : Fin q → ℕ) : sg 1 d = 1 := by
  have h (i j : Fin q) : factor 1 i j = 1 := by simp [factor,show ¬ (i < j ∧ j < i) from fun h => (h.1.not_gt h.2)]
  simp [sg,h]

lemma reord_left {A : Type*} (f : Fin (q+1) → A) :
    List.ofFn (reord (left _) f) = List.ofFn (fun i : Fin q => f i.succ) ++ [f 0] := by
  rw [List.ofFn_succ',List.concat_eq_append]
  have he (i : Fin q) : reord (left _) f i.castSucc = f i.succ := by
    rw [← left_succ i,reord,Equiv.symm_apply_apply]
  simp only [he]
  rw [← left_zero,reord,Equiv.symm_apply_apply]

lemma pre_succ (d : Fin (q+1) → ℕ) (i : Fin q) :
    pre d i.succ = (-1:ℤ)^(d 0) * pre (fun j => d j.succ) i := by
  simp [pre,Fin.prod_univ_succ]

lemma pre_up (d : Fin q → ℕ) (k : Fin q) (m : ℕ) :
    pre (Function.update d k m) k = pre d k := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j=k <;> simp [h]

lemma sg_dec (σ : Perm (Fin q)) (d : Fin q → ℕ) (k : Fin q) (m : ℕ) (hm : d k = m+1) :
    sg σ d * pre (reord σ d) (σ k) =
      pre d k * sg σ (Function.update d k m) := by
  have h := sg_step σ (Function.update d k m) k
  rw [Function.update_self,Function.update_idem,← hm,Function.update_eq_self,pre_up,
    reord_up σ d k m,pre_up] at h
  rw [h,mul_assoc, mul_assoc,pre_sq,mul_one,mul_comm]

variable {Y : TopCat.{w}}

def dims (x : Fin q → Cell X) (i : Fin q) := (x i).1

def basis (x : Fin q → Cell X) : Tensor X := pureWord (List.ofFn x)

def permute (X : TopCat.{w}) (σ : Perm (Fin q)) : Module.End ℤ (Tensor X) :=
  OddDiagonalSpec.extend fun l =>
    if h : l.length = q then
      let x : Fin q → Cell X := fun i => l.get (Fin.cast h.symm i)
      sg σ (dims x) • basis (reord σ x)
    else 0

lemma perm_basis (σ : Perm (Fin q)) (x : Fin q → Cell X) :
    permute X σ (basis x) = sg σ (dims x) • basis (reord σ x) := by
  unfold permute basis pureWord
  rw [extend_single,dite_eq_left List.length_ofFn]
  have he : (fun i : Fin q => (List.ofFn x).get (Fin.cast List.length_ofFn.symm i)) = x := by
    funext i; simp
  dsimp only
  rw [he]

lemma perm_other (σ : Perm (Fin q)) (x : Fin m → Cell X) (h : m ≠ q) :
    permute X σ (basis x) = 0 := by
  unfold permute basis pureWord
  rw [extend_single,dite_eq_right (by simpa)]

lemma perm_mul (σ τ : Perm (Fin q)) (x : Fin q → Cell X) :
    permute X τ (permute X σ (basis x)) = permute X (τ*σ) (basis x) := by
  rw [perm_basis,map_zsmul,perm_basis,perm_basis,sg_mul,smul_smul]
  rfl

lemma perm_id (x : Fin q → Cell X) :
    permute X (1 : Perm (Fin q)) (basis x) = basis x := by
  rw [perm_basis,sg_id,one_smul]; rfl

lemma perm_left (x : Fin q → Cell X) : permute X (left q) (basis x) = t X (basis x) := by
  cases q with
  | zero =>
    rw [perm_basis]
    simp [basis,sg,t,pureWord,extend_single,rotateWord]
  | succ q =>
    rw [perm_basis,sg_left]
    have he : t X (basis x) = rotateWord (List.ofFn x) := extend_single _ _
    rw [he,List.ofFn_succ,rotateWord,basis,reord_left]
    simp only [degree,List.map_ofFn,List.sum_ofFn,dims,Function.comp_def]

lemma perm_pow (x : Fin q → Cell X) (r : ℕ) :
    permute X (left q ^ r) (basis x) = (t X ^ r) (basis x) := by
  induction r with
  | zero => rw [pow_zero,perm_id]; rfl
  | succ r ih =>
    rw [pow_succ' (left q),← perm_mul,pow_succ' (t X),Module.End.mul_apply,← ih,
      perm_basis (left q ^ r),map_zsmul,map_zsmul,perm_left]

def cellD (g : Cell X → Tensor X) : Cell X → Tensor X
  | ⟨0,_⟩ => 0
  | ⟨m+1,s⟩ => ∑ i : Fin (m+2), (-1:ℤ)^i.val • g ⟨m,face i s⟩

lemma map_cellD (L : Module.End ℤ (Tensor X)) (g : Cell X → Tensor X) (c : Cell X) :
    L (cellD g c) = cellD (fun z => L (g z)) c := by
  obtain ⟨_|m,s⟩ := c <;> simp [cellD,map_sum]

def partialD (x : Fin q → Cell X) (k : Fin q) : Tensor X :=
  cellD (fun z => basis (Function.update x k z)) (x k)

lemma pd_zero (x : Fin (q+1) → Cell X) :
    partialD x 0 = firstD (List.ofFn (fun i : Fin q => x i.succ)) (x 0) := by
  have he (z : Cell X) : basis (Function.update x 0 z) =
      pureWord (z :: List.ofFn (fun i : Fin q => x i.succ)) := by
    simp [basis,List.ofFn_succ]
  unfold partialD
  simp only [he]
  cases x 0 with
  | mk n s =>
    cases n with
    | zero => rfl
    | succ m => rw [first_sum]; rfl

lemma pd_succ (x : Fin (q+1) → Cell X) (k : Fin q) :
    partialD x k.succ = prepend (x 0) (partialD (fun i : Fin q => x i.succ) k) := by
  unfold partialD
  rw [map_cellD]
  congr 1
  funext z
  unfold basis
  rw [List.ofFn_succ,prepend_pure,Function.update_of_ne (Fin.succ_ne_zero k).symm]
  congr 3
  funext i
  by_cases h : i=k <;> simp [h]

lemma d_basis (x : Fin q → Cell X) :
    dT X (basis x) = ∑ k, pre (dims x) k • partialD x k := by
  induction q with
  | zero => simp [basis,d_pure,boundaryWord]
  | succ q ih =>
    let y := fun i : Fin q => x i.succ
    have h : basis x = pureWord (x 0 :: List.ofFn y) := by rw [basis,List.ofFn_succ]
    rw [h,d_pure,boundaryWord,Fin.sum_univ_succ,pd_zero,
      show pre (dims x) 0 = 1 by simp [pre],one_smul]
    change _ + (-1:ℤ)^(x 0).1 • prepend (x 0) (boundaryWord (List.ofFn y)) = _
    rw [← d_pure,show pureWord (List.ofFn y) = basis y from rfl,ih,map_sum,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pd_succ,pre_succ,mul_smul,map_zsmul]
    rfl

lemma dims_up (x : Fin q → Cell X) (k : Fin q) (z : Cell X) :
    dims (Function.update x k z) = Function.update (dims x) k z.1 := by
  funext i
  by_cases h : i=k <;> simp [dims,h]

lemma perm_pd (σ : Perm (Fin q)) (x : Fin q → Cell X) (k : Fin q) :
    sg σ (dims x) • pre (dims (reord σ x)) (σ k) • partialD (reord σ x) (σ k) =
      pre (dims x) k • permute X σ (partialD x k) := by
  unfold partialD
  rw [map_cellD,show reord σ x (σ k) = x k by simp [reord]]
  cases he : x k with
  | mk r s =>
    cases r with
    | zero => simp [cellD]
    | succ r =>
      have hr : dims x k = r+1 := by simp [dims,he]
      rw [smul_smul,show dims (reord σ x) = reord σ (dims x) from rfl,sg_dec σ _ k r hr]
      simp only [cellD,Finset.smul_sum,perm_basis,reord_up,dims_up]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul,smul_comm (sg _ _)]

lemma d_perm_basis (σ : Perm (Fin q)) (x : Fin m → Cell X) :
    dT X (permute X σ (basis x)) = permute X σ (dT X (basis x)) := by
  by_cases h : m=q
  · subst m
    rw [perm_basis,map_zsmul,d_basis,d_basis,map_sum,Finset.smul_sum,
      ← Equiv.sum_comp σ]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul,perm_pd]
  · rw [perm_other _ _ h,map_zero,d_basis,map_sum]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [map_zsmul,partialD,map_cellD]
    obtain ⟨_|r,s⟩ := x k <;> simp [cellD,fun y => perm_other σ y h]

lemma on_words {A : Type*} [AddCommGroup A] {f g : Tensor X →ₗ[ℤ] A}
    (h : ∀ m (x : Fin m → Cell X), f (basis x) = g (basis x)) : f = g := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Tensor X)).ext
  intro l
  have he := h l.length l.get
  rw [basis,List.ofFn_get] at he
  exact he

lemma d_perm (σ : Perm (Fin q)) (z : Tensor X) :
    dT X (permute X σ z) = permute X σ (dT X z) := by
  suffices h : (dT X).comp (permute X σ) = (permute X σ).comp (dT X) from
    DFunLike.congr_fun h z
  exact on_words fun _ x => d_perm_basis σ x

lemma push_basis (f : X ⟶ Y) (x : Fin m → Cell X) :
    push f (basis x) = basis (transport f ∘ x) := by rw [basis,push_pure,List.map_ofFn]; rfl

lemma push_perm (σ : Perm (Fin q)) (f : X ⟶ Y) (z : Tensor X) :
    push f (permute X σ z) = permute Y σ (push f z) := by
  suffices h : (push f).comp (permute X σ) = (permute Y σ).comp (push f) from
    DFunLike.congr_fun h z
  apply on_words
  intro m x
  simp only [LinearMap.comp_apply,push_basis]
  by_cases e : m=q
  · subst m
    rw [perm_basis,perm_basis,map_zsmul,push_basis]
    rfl
  · rw [perm_other _ _ e,perm_other _ _ e,map_zero]

lemma tuple_of_length (l : Word X) (h : l.length = q) :
    ∃ x : Fin q → Cell X, l = List.ofFn x := by
  subst q
  exact ⟨l.get,List.ofFn_get _ |>.symm⟩

lemma perm_piece (σ : Perm (Fin q)) {z : Tensor X} (hz : z ∈ piece X q n) :
    permute X σ z ∈ piece X q n := by
  refine piece_induction hz (P := fun z => permute X σ z ∈ piece X q n)
    (by simp) ?_ (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r a ha => by rw [map_zsmul]; exact Submodule.smul_mem _ _ ha)
  intro l hl hd
  obtain ⟨x,rfl⟩ := tuple_of_length l hl
  change permute X σ (basis x) ∈ _
  rw [perm_basis]
  apply Submodule.smul_mem
  apply piece_pure _ List.length_ofFn
  simp only [degree,List.map_ofFn,List.sum_ofFn] at hd ⊢
  exact (Equiv.sum_comp σ.symm (dims x)).trans hd

lemma perm_eval_basis (σ : Perm (Fin q)) (x : Fin q → Cell X) (a : Co X m (ZMod p)) :
    evaluate a (permute X σ (basis x)) =
      ((σ.sign : ℤ) : ZMod p)^m * evaluate a (basis x) := by
  have he (y : Fin q → Cell X) :
      evaluate a (basis y) = ∏ i, evalCell a (y i) := by
    simp [basis,OddDiagonalSpec.evaluate,pureWord,OddDiagonalSpec.extend,List.prod_ofFn]
  rw [perm_basis,map_zsmul,he,he,zsmul_eq_mul,
    show (∏ i, evalCell a (reord σ x i)) = ∏ i, evalCell a (x i) from
      Equiv.prod_comp σ.symm (fun i => evalCell a (x i))]
  by_cases h : ∀ i, dims x i = m
  · rw [show dims x = fun _ => m from funext h,sg_const,Int.cast_pow]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hz : evalCell a (x i) = 0 := by
      unfold evalCell
      exact dite_eq_right hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero,mul_zero]

lemma perm_eval (σ : Perm (Fin q)) (a : Co X m (ZMod p)) {z : Tensor X}
    (hz : z ∈ piece X q n) :
    evaluate a (permute X σ z) = ((σ.sign : ℤ) : ZMod p)^m * evaluate a z := by
  refine piece_induction hz (P := fun v => evaluate a (permute X σ v) =
    ((σ.sign : ℤ) : ZMod p)^m * evaluate a v)
    (by simp) ?_ (fun b c hb hc => by rw [map_add,map_add,hb,hc,map_add,mul_add])
    (fun r b hb => by rw [map_zsmul,map_zsmul,hb,map_zsmul,mul_smul_comm])
  intro l hl _
  obtain ⟨x,rfl⟩ := tuple_of_length l hl
  exact perm_eval_basis σ x a

def action (σ : Perm (Fin q)) : Module.End ℤ Family.{w} where
  toFun x n := permute _ σ (x n)
  map_add' := by intros; funext n; simp
  map_smul' := by intros; funext n; simp

lemma action_diff (σ : Perm (Fin q)) (r : ℕ) (x : Family.{w}) :
    diff r (action σ x) = action σ (diff r x) := by
  funext n
  cases n with
  | zero => exact d_perm _ _
  | succ n =>
    change dT _ (permute _ σ (x (n+1))) -
      (-1:ℤ)^r • cofaces n (permute _ σ (x n)) = permute _ σ (diff r x (n+1))
    simp only [diff,d_perm,cofaces,LinearMap.sum_apply,LinearMap.smul_apply,map_sub,
      map_zsmul,map_sum,push_perm]

lemma perm_replicate (σ : Perm (Fin q)) (s : Simplex X 0) :
    permute X σ (pureWord (List.replicate q (⟨0,s⟩ : Cell X))) =
      pureWord (List.replicate q (⟨0,s⟩ : Cell X)) := by
  let x := fun _ : Fin q => (⟨0,s⟩ : Cell X)
  have he : pureWord (List.replicate q (⟨0,s⟩ : Cell X)) = basis x := by
    rw [basis,List.ofFn_const]
  rw [he,perm_basis,show dims x = fun _ => 0 from rfl,sg_const,pow_zero,one_smul]
  rfl

lemma action_vertex (hp : 0 < p) (σ : Perm (Fin p)) :
    action σ (start.{w} p) 0 = start p 0 := by
  let s : Simplex (Model.{w} 0) 0 := ULift.up (𝟙 _)
  change permute _ σ (awIter _ (p-1) 0 (gen s)) = awIter _ (p-1) 0 (gen s)
  rw [aw_zero,show p-1+1=p by omega,perm_replicate]

end Koszul

/- The diagonal of the periodic resolution, as in Cantero-Morán and
Medina-Mardones, arXiv:2305.08973, §3.2. The grid indices are the two
rotation exponents. At odd-odd bidegrees the triangular sum is needed
for the chain identity even though its eventual pairing vanishes. -/
namespace Coproduct
variable {A : Type*} [AddCommGroup A]
abbrev Grid (A : Type*) := ℕ → ℕ → A

def weight (p r s : ℕ) (f : Grid A) : A :=
  if r % 2 = 0 then f 0 0
  else if s % 2 = 0 then f 0 1
  else ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, f i j

def leftD (p r : ℕ) (f : Grid A) : Grid A := fun i j =>
  if r % 2 = 0 then f (i+1) j - f i j else ∑ k ∈ Finset.range p, f (i+k) j

def rightD (p r s : ℕ) (f : Grid A) : Grid A := fun i j =>
  (-1 : ℤ)^r • (if s % 2 = 0 then f i (j+1) - f i j else ∑ k ∈ Finset.range p, f i (j+k))

lemma weight_map (p r s : ℕ) (f : Grid A) {B : Type*} [AddCommGroup B]
    (L : A →ₗ[ℤ] B) :
    L (weight p r s f) = weight p r s (fun i j => L (f i j)) := by
  unfold weight
  split_ifs <;> simp only [map_sum]

lemma weight_add (p r s : ℕ) (f g : Grid A) :
    weight p r s (f+g) = weight p r s f + weight p r s g := by
  unfold weight
  split_ifs <;> simp only [Pi.add_apply,Finset.sum_add_distrib]

@[simp] lemma weight_zero (p r s : ℕ) : weight p r s (0 : Grid A) = 0 := by
  simp [weight]

lemma local_chain (p r s : ℕ) (T : Module.End ℤ A) (f : Grid A)
    (hp : ∀ k, f k p = f k 0) (ht : ∀ i j, T (f i j) = f (i+1) (j+1)) :
    weight p (r+1) s (leftD p r f) + weight p r (s+1) (rightD p r s f) =
      step p (r+s) T (weight p r s f) := by
  have pow (k i j : ℕ) : (T^k) (f i j) = f (i+k) (j+k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Module.End.mul_apply,ih,ht]; rfl
  by_cases hr : r%2 = 0
  · have er : (-1:ℤ)^r = 1 := (Nat.even_iff.mpr hr).neg_one_pow
    by_cases hs : s%2 = 0
    · simp only [weight,leftD,rightD,step,hr,hs,show (r+1)%2 ≠ 0 by omega,
        show (r+s)%2 = 0 by omega,ite_true,ite_false,er,one_smul,LinearMap.sub_apply,
        Module.End.one_apply,ht]
      abel
    · simp only [weight,leftD,rightD,step,hr,hs,show (r+1)%2 ≠ 0 by omega,
        show (r+s)%2 ≠ 0 by omega,ite_true,ite_false,er,one_smul,LinearMap.sum_apply,
        pow,Nat.zero_add,triangle_first p f]
      abel
  · have er : (-1:ℤ)^r = -1 := (Nat.odd_iff.mpr (show r%2 = 1 by omega)).neg_one_pow
    by_cases hs : s%2 = 0
    · simp only [weight,leftD,rightD,step,hr,hs,show (r+1)%2 = 0 by omega,
        show (s+1)%2 ≠ 0 by omega,show (r+s)%2 ≠ 0 by omega,ite_true,ite_false,er,
        neg_one_smul,LinearMap.sum_apply,pow,Nat.zero_add,Finset.sum_neg_distrib,
        triangle_second p f hp]
      simp only [Nat.add_comm 1]
      abel
    · simp only [weight,leftD,rightD,step,hr,hs,show (r+1)%2 = 0 by omega,
        show (s+1)%2 = 0 by omega,show (r+s)%2 = 0 by omega,ite_true,ite_false,er,
        neg_one_smul,Nat.zero_add,LinearMap.sub_apply,Module.End.one_apply,map_sum,ht]
      have e : (∑ j ∈ Finset.range p, f 0 (j+1)) = ∑ j ∈ Finset.range p, f 0 j := by
        rw [← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_range_sub (f 0),hp,sub_self]
      simp only [Nat.add_comm 1,e,← sub_eq_add_neg,triangle_both p f hp]

def dl (p : ℕ) (F : ℕ → ℕ → Grid A) : ℕ → ℕ → Grid A
  | 0, _ => 0
  | r+1, s => leftD p r (F r s)

def dr (p : ℕ) (F : ℕ → ℕ → Grid A) : ℕ → ℕ → Grid A
  | _, 0 => 0
  | r, s+1 => rightD p r s (F r s)

def total (p : ℕ) (F : ℕ → ℕ → Grid A) (n : ℕ) : A :=
  ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, weight p x.1 x.2 (F x.1 x.2)

lemma chain (p : ℕ) (F : ℕ → ℕ → Grid A) (T : Module.End ℤ A)
    (δ : ℕ → Module.End ℤ A)
    (hp : ∀ r s k, F r s k p = F r s k 0)
    (ht : ∀ r s i j, T (F r s i j) = F r s (i+1) (j+1))
    (hd : ∀ r s i j, δ (r+s) (F r s i j) = dl p F r s i j + dr p F r s i j)
    (n : ℕ) :
    δ (n+1) (total p F (n+1)) = step p n T (total p F n) := by
  have h (r s : ℕ) (e : r+s=n+1) :
      δ (n+1) (weight p r s (F r s)) =
        weight p r s (dl p F r s) + weight p r s (dr p F r s) := by
    rw [← e,weight_map,← weight_add]
    exact congrArg (weight p r s) (funext fun i => funext fun j => hd r s i j)
  unfold total
  rw [map_sum,map_sum,Finset.sum_congr rfl (fun x hx => h x.1 x.2
    (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)),Finset.sum_add_distrib,
    Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ'
      (f := fun x => weight p x.1 x.2 (dr p F x.1 x.2))]
  simp only [dl,dr,weight_zero,zero_add,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  exact local_chain p _ _ T _ (hp _ _) (ht _ _)
end Coproduct

namespace Blocks
variable {Y : TopCat.{w}} {q r s : ℕ}

def cat (X : TopCat.{w}) : Tensor X →ₗ[ℤ] Module.End ℤ (Tensor X) :=
  extend fun l => extend fun v => pureWord (l ++ v)

@[simp] lemma cat_pure (l v : Word X) :
    cat X (pureWord l) (pureWord v) = pureWord (l ++ v) := by
  unfold cat
  simp only [pureWord,extend_single]

lemma cat_pre (c : Cell X) (x y : Tensor X) :
    cat X (prepend c x) y = prepend c (cat X x y) := by
  suffices e : (cat X).flip y ∘ₗ prepend c = prepend c ∘ₗ (cat X).flip y from
    DFunLike.congr_fun e x
  apply on_basis
  intro l
  change cat X (prepend c (pureWord l)) y = prepend c (cat X (pureWord l) y)
  suffices e : cat X (prepend c (pureWord l)) = prepend c ∘ₗ cat X (pureWord l) from
    DFunLike.congr_fun e y
  apply on_basis
  intro v
  change cat X (prepend c (pureWord l)) (pureWord v) =
    prepend c (cat X (pureWord l) (pureWord v))
  simp

lemma cat_first (a : Cell X) (l v : Word X) :
    cat X (firstD l a) (pureWord v) = firstD (l ++ v) a := by
  obtain ⟨_|n,t⟩ := a
  · simp [firstD]
  simp only [first_sum,map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,
    cat_pure,List.cons_append]

lemma boundary_cat (l v : Word X) :
    boundaryWord (l ++ v) = cat X (boundaryWord l) (pureWord v) +
      (-1 : ℤ)^degree l • cat X (pureWord l) (boundaryWord v) := by
  induction l with
  | nil =>
    have e : cat X (pureWord []) = LinearMap.id := by
      apply on_basis
      intro l
      change cat X (pureWord []) (pureWord l) = pureWord l
      rw [cat_pure,List.nil_append]
    simp [boundaryWord,e]
  | cons a l ih =>
    rw [List.cons_append,boundaryWord,ih,boundaryWord,degree_cons,pow_add,
      map_add (cat X),map_zsmul (cat X),LinearMap.add_apply,LinearMap.smul_apply,cat_first,cat_pre,
      ← prepend_pure,cat_pre,map_add,map_zsmul,mul_smul,smul_add,add_assoc]

lemma cat_grade {x y : Tensor X} (hx : x ∈ piece X p r) (hy : y ∈ piece X q s) :
    cat X x y ∈ piece X (p+q) (r+s) := by
  refine piece_induction hx (P := fun x => cat X x y ∈ piece X (p+q) (r+s))
    (by simp) ?_ (fun _ _ ha hb => by rw [map_add,LinearMap.add_apply]; exact add_mem ha hb) (fun z _ h => by rw [map_zsmul,LinearMap.smul_apply]; exact Submodule.smul_mem _ z h)
  intro l hl hd
  refine piece_induction hy (P := fun y => cat X (pureWord l) y ∈ piece X (p+q) (r+s))
    (by simp) ?_ (fun _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun z _ h => by rw [map_zsmul]; exact Submodule.smul_mem _ z h)
  intro v hv he
  rw [cat_pure]
  exact piece_pure _ (by simp [hl,hv]) (by simp [hd,he])

lemma split_induction {z : Tensor X} (hz : z ∈ piece X (p+q) n)
    {P : Tensor X → Prop} (zero : P 0)
    (basis : ∀ l v : Word X, l.length = p → v.length = q → P (cat X (pureWord l) (pureWord v)))
    (add : ∀ a b, P a → P b → P (a+b)) (mul : ∀ (r : ℤ) a, P a → P (r • a)) : P z := by
  refine piece_induction hz zero ?_ add mul
  intro l hl _
  simpa only [cat_pure,List.take_append_drop] using basis (l.take p) (l.drop p)
    (by simp [hl]) (by simp [hl])

def pair (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) : Tensor X →ₗ[ℤ] ZMod p :=
  extend fun l => evaluate a (pureWord (l.take p)) * evaluate b (pureWord (l.drop p))

/-- Rotate both blocks independently, with the boundary sign in each block. -/
def shift (p : ℕ) (X : TopCat.{w}) : Module.End ℤ (Tensor X) :=
  extend fun l => cat X (t X (pureWord (l.take p))) (t X (pureWord (l.drop p)))

lemma split_cat {A : Type*} [AddCommGroup A] (f : Tensor X →ₗ[ℤ] A)
    (g : Tensor X →ₗ[ℤ] Tensor X →ₗ[ℤ] A)
    (h : ∀ l, f (pureWord l) = g (pureWord (l.take p)) (pureWord (l.drop p)))
    {x : Tensor X} (hx : x ∈ piece X p r) (y : Tensor X) :
    f (cat X x y) = g x y := by
  refine piece_induction hx (P := fun x => f (cat X x y) = g x y)
    (by simp) ?_ (fun _ _ ha hb => by simp only [map_add,LinearMap.add_apply,ha,hb])
    (fun z _ h => by simp only [map_zsmul,LinearMap.smul_apply,h])
  intro l hl _
  suffices e : f ∘ₗ cat X (pureWord l) = g (pureWord l) from DFunLike.congr_fun e y
  apply on_basis
  intro v
  change f (cat X (pureWord l) (pureWord v)) = g (pureWord l) (pureWord v)
  rw [cat_pure,h,← hl,List.take_left,List.drop_left]

lemma pair_cat (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    {x : Tensor X} (hx : x ∈ piece X p r) (y : Tensor X) :
    pair a b (cat X x y) = evaluate a x * evaluate b y := by
  exact split_cat (pair a b) (((mult p).comp (evaluate a)).compl₂ (evaluate b))
    (fun l => by unfold pair; rw [pureWord,extend_single]; rfl) hx y

lemma shift_cat {x : Tensor X} (hx : x ∈ piece X p r) (y : Tensor X) :
    shift p X (cat X x y) = cat X (t X x) (t X y) := by
  exact split_cat (shift p X) (((cat X).comp (t X)).compl₂ (t X))
    (fun l => by unfold shift; rw [pureWord,extend_single]; rfl) hx y

lemma boundary_grade {x : Tensor X} (hx : x ∈ piece X p r) :
    dT X x ∈ piece X p (r-1) := by
  refine piece_induction hx (P := fun z => dT X z ∈ piece X p (r-1)) (by simp) ?_
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun z a ha => by rw [map_zsmul]; exact Submodule.smul_mem _ z ha)
  intro l hl he
  rw [d_pure,← hl]
  cases r with
  | zero => rw [boundary_zero _ he]; exact zero_mem _
  | succ r => exact boundary_piece _ _ he

lemma d_cat {x : Tensor X} (hx : x ∈ piece X p r) (y : Tensor X) :
    dT X (cat X x y) = cat X (dT X x) y + (-1 : ℤ)^r • cat X x (dT X y) := by
  refine piece_induction hx (P := fun x =>
    dT X (cat X x y) = cat X (dT X x) y + (-1 : ℤ)^r • cat X x (dT X y))
    (by simp) ?_ ?_ ?_
  · intro l _ hd
    suffices e : dT X ∘ₗ cat X (pureWord l) =
        cat X (dT X (pureWord l)) + (-1 : ℤ)^r • (cat X (pureWord l) ∘ₗ dT X) from
      DFunLike.congr_fun e y
    apply on_basis
    intro v
    change dT X (cat X (pureWord l) (pureWord v)) =
      cat X (dT X (pureWord l)) (pureWord v) + (-1 : ℤ)^r • cat X (pureWord l) (dT X (pureWord v))
    rw [cat_pure,d_pure,d_pure,d_pure,boundary_cat,hd]
  · intro a b ha hb
    simp only [map_add,LinearMap.add_apply,ha,hb,smul_add]
    abel
  · intro z a ha
    simp only [map_zsmul,LinearMap.smul_apply,ha,smul_add]
    rw [smul_comm z ((-1 : ℤ)^r)]

lemma split_ext {A : Type*} [AddCommGroup A] {f g : Tensor X →ₗ[ℤ] A}
    (p : ℕ) (short : ∀ l : Word X, l.length < p → f (pureWord l) = g (pureWord l))
    (long : ∀ {r} {x : Tensor X}, x ∈ piece X p r → ∀ y, f (cat X x y) = g (cat X x y)) :
    f = g := by
  apply on_basis
  intro l
  by_cases h : l.length < p
  · exact short l h
  change f (pureWord l) = g (pureWord l)
  simpa only [cat_pure,List.take_append_drop] using
    long (piece_pure (l.take p) (by simp [Nat.le_of_not_lt h]) rfl) (pureWord (l.drop p))

lemma short_eval {A : Type*} [AddCommGroup A] (f g : Tensor X →ₗ[ℤ] A)
    (he : ∀ l : Word X, l.length < p → f (pureWord l) = g (pureWord l))
    {x : Tensor X} (hx : x ∈ piece X q r) (hq : q < p) : f x = g x := by
  refine piece_induction hx (P := fun z => f z = g z) (by simp) ?_
    (fun _ _ ha hb => by rw [map_add,map_add,ha,hb])
    (fun _ _ ha => by rw [map_zsmul,map_zsmul,ha])
  intro l hl _
  exact he l (hl ▸ hq)

lemma shift_short (l : Word X) (hl : l.length < p) :
    shift p X (pureWord l) = t X (pureWord l) := by
  have h : t X (pureWord []) = pureWord [] := by rw [t,pureWord,extend_single,rotateWord]; rfl
  have e : (cat X).flip (pureWord []) = LinearMap.id := by
    apply on_basis
    intro v
    change cat X (pureWord v) (pureWord []) = pureWord v
    simp
  change extend _ (Finsupp.single l 1) = _
  rw [extend_single,List.take_of_length_le hl.le,List.drop_eq_nil_of_le hl.le,h]
  exact DFunLike.congr_fun e _

lemma d_shift (p : ℕ) (z : Tensor X) : dT X (shift p X z) = shift p X (dT X z) := by
  suffices e : dT X ∘ₗ shift p X = shift p X ∘ₗ dT X from DFunLike.congr_fun e z
  apply split_ext p
  · intro l hl
    simp only [LinearMap.comp_apply,shift_short l hl,d_rotate]
    exact (short_eval _ _ shift_short (boundary_grade (piece_pure l rfl rfl)) hl).symm
  intro r x hx y
  simp only [LinearMap.comp_apply,shift_cat hx,d_cat (rotate_piece hx),d_cat hx,d_rotate,
    map_add,map_zsmul,shift_cat (boundary_grade hx)]

lemma shift_piece {x : Tensor X} (hx : x ∈ piece X (p+p) r) :
    shift p X x ∈ piece X (p+p) r := by
  refine piece_induction hx (P := fun z => shift p X z ∈ piece X (p+p) r) (by simp) ?_
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun z a ha => by rw [map_zsmul]; exact Submodule.smul_mem _ z ha)
  intro l hl hd
  have e : degree (l.take p) + degree (l.drop p) = r := by rw [← degree_append,List.take_append_drop,hd]
  rw [← e]
  unfold shift pureWord
  rw [extend_single]
  exact cat_grade (rotate_piece (piece_pure (l.take p) (by simp [hl]) rfl))
    (rotate_piece (piece_pure (l.drop p) (by simp [hl]) rfl))

lemma push_cat (f : X ⟶ Y) (x y : Tensor X) :
    push f (cat X x y) = cat Y (push f x) (push f y) := by
  suffices e : push f ∘ₗ (cat X).flip y = (cat Y).flip (push f y) ∘ₗ push f from
    DFunLike.congr_fun e x
  apply on_basis
  intro l
  suffices e : push f ∘ₗ cat X (pureWord l) = cat Y (push f (pureWord l)) ∘ₗ push f from
    DFunLike.congr_fun e y
  apply on_basis
  intro v
  change push f (cat X (pureWord l) (pureWord v)) =
    cat Y (push f (pureWord l)) (push f (pureWord v))
  simp

lemma push_shift (f : X ⟶ Y) (p : ℕ) (z : Tensor X) :
    push f (shift p X z) = shift p Y (push f z) := by
  suffices e : push f ∘ₗ shift p X = shift p Y ∘ₗ push f from DFunLike.congr_fun e z
  apply on_basis
  intro l
  change push f (shift p X (pureWord l)) = shift p Y (push f (pureWord l))
  rw [push_pure]
  have h {W : TopCat.{w}} (l : Word W) : shift p W (pureWord l) =
      cat W (t W (pureWord (l.take p))) (t W (pureWord (l.drop p))) := by
    unfold shift
    rw [pureWord,extend_single]
  rw [h,h,push_cat,push_t,push_t,push_pure,push_pure,List.map_take,List.map_drop]

lemma rot_grade (k : ℕ) {x : Tensor X} (hx : x ∈ piece X p r) :
    (t X ^ k) x ∈ piece X p r := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [pow_succ',Module.End.mul_apply]; exact rotate_piece ih

lemma shift_pow (k : ℕ) {x : Tensor X} (hx : x ∈ piece X p r) (y : Tensor X) :
    (shift p X ^ k) (cat X x y) = cat X ((t X ^ k) x) ((t X ^ k) y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,shift_cat (rot_grade k hx),pow_succ']
    rfl

lemma shift_period {x : Tensor X} (hx : x ∈ piece X (p+p) r) :
    (shift p X ^ p) x = x := by
  refine split_induction hx (P := fun z => (shift p X ^ p) z = z) (map_zero _) ?_
    (fun a b ha hb => by rw [map_add,ha,hb]) (fun c a ha => by rw [map_zsmul,ha])
  intro l v hl hv
  rw [shift_pow _ (piece_pure _ hl rfl),period (piece_pure _ hl rfl),period (piece_pure _ hv rfl)]

lemma pair_dT (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) (ha : d a = 0) (hb : d b = 0)
    (z : Tensor X) : pair a b (dT X z) = 0 := by
  suffices e : pair a b ∘ₗ dT X = 0 from DFunLike.congr_fun e z
  apply split_ext p
  · intro l hl
    have h (v : Word X) (hv : v.length < p) : pair a b (pureWord v) = evaluate a (pureWord v) := by
      unfold pair
      rw [pureWord,extend_single,List.take_of_length_le hv.le,List.drop_eq_nil_of_le hv.le]
      have one : evaluate b (pureWord []) = 1 := by rw [← pair_const b 0,pair_pure,entry]
      rw [one,mul_one]
      rfl
    exact (short_eval _ _ h (boundary_grade (piece_pure l rfl rfl)) hl).trans (eval_d a ha _)
  intro r x hx y
  simp only [LinearMap.comp_apply,d_cat hx,map_add,map_zsmul,pair_cat a b (boundary_grade hx),
    pair_cat a b hx,eval_d a ha,eval_d b hb,zero_mul,mul_zero,smul_zero,add_zero,
    LinearMap.zero_apply]

lemma pair_rel (hp : 0 < p) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    (f : Y ⟶ X) (h : pull f a = 0 ∨ pull f b = 0)
    {z : Tensor Y} (hz : z ∈ piece Y (p+p) r) : pair a b (push f z) = 0 := by
  refine split_induction hz (P := fun z => pair a b (push f z) = 0) (by simp) ?_
    (fun _ _ ha hb => by simp [ha,hb]) (fun _ _ ha => by simp [ha])
  intro l v hl hv
  rw [push_cat,pair_cat a b (push_piece f (piece_pure _ hl rfl)),
    ← pair_const a 0,← pair_const b 0,pair_push,pair_push]
  rcases h with h|h
  · rw [pair_zero _ _ (fun _ => h) hp (piece_pure _ hl rfl),zero_mul]
  · rw [pair_zero (fun _ => pull f b) _ (fun _ => h) hp (piece_pure _ hv rfl),mul_zero]

lemma pair_shift (ho : Odd p) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    (k : ℕ) {z : Tensor X} (hz : z ∈ piece X (p+p) r) :
    pair a b ((shift p X ^ k) z) = pair a b z := by
  refine split_induction hz (P := fun z => pair a b ((shift p X ^ k) z) = pair a b z)
    (by simp) ?_ (fun _ _ ha hb => by simp [ha,hb]) (fun _ _ ha => by simp [ha])
  intro l v hl hv
  have h := piece_pure _ hl rfl
  rw [shift_pow k h,pair_cat a b (rot_grade _ h),pair_cat a b h,
    rotate_eval ho a k h,rotate_eval ho b k (piece_pure _ hv rfl)]

lemma pair_step (ho : Odd p) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    (j : ℕ) {z : Tensor X} (hz : z ∈ piece X (p+p) r) :
    pair a b (step p j (shift p X) z) = 0 := by
  unfold step
  split
  · have h := pair_shift ho a b 1 hz
    simp only [pow_one] at h
    simp [h]
  · simp [LinearMap.sum_apply,pair_shift ho a b _ hz,nsmul_eq_mul]

def simultaneous (p : ℕ) : Module.End ℤ Family.{w} where
  toFun x n := shift p _ (x n)
  map_add' := by intros; funext n; simp
  map_smul' := by intros; funext n; simp

def delta (r : ℕ) : Module.End ℤ Family.{w} where
  toFun x := diff r x
  map_add' := by intros; funext n; cases n <;> simp [diff,smul_add]; abel
  map_smul' := by
    intro z x
    funext n
    cases n <;> simp [diff,smul_sub]
    rw [smul_comm]

lemma sim_step (p j : ℕ) (x : Family.{w}) (n : ℕ) :
    step p j (simultaneous p) x n = step p j (shift p _) (x n) := by
  exact Cyclic.step_map p j (simultaneous p) (shift p (Model.{w} n)) (LinearMap.proj n) (fun _ => rfl) x

lemma delta_sim (p r : ℕ) (x : Family.{w}) :
    delta r (simultaneous p x) = simultaneous p (delta r x) := by
  funext n
  cases n with
  | zero => exact d_shift _ _
  | succ n =>
    change dT _ (shift p _ (x (n+1))) -
      (-1:ℤ)^r • cofaces n (shift p _ (x n)) = shift p _ (diff r x (n+1))
    simp only [diff,d_shift,cofaces,LinearMap.sum_apply,LinearMap.smul_apply,map_sub,
      map_zsmul,map_sum,push_shift]

lemma step_grade (p j : ℕ) {x : Family.{w}} (hx : homogeneous (p+p) r x) :
    homogeneous (p+p) r (step p j (simultaneous p) x) := by
  intro n
  rw [sim_step,step]
  split
  · exact sub_mem (shift_piece (hx n)) (hx n)
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  clear hi
  induction i with
  | zero => exact hx n
  | succ i ih => rw [pow_succ',Module.End.mul_apply]; exact shift_piece ih

lemma sim_square (p j : ℕ) {x : Family.{w}} (hx : homogeneous (p+p) r x) :
    step p (j+1) (simultaneous p) (step p j (simultaneous p) x) = 0 := by
  funext n
  rw [sim_step,sim_step]
  change (step p (j+1) (shift p (Model.{w} n)) * step p j (shift p (Model.{w} n))) (x n) = 0
  unfold step
  split_ifs with h k k
  · omega
  · rw [mul_geom_sum,LinearMap.sub_apply,shift_period (hx n)]; exact sub_self _
  · rw [geom_sum_mul,LinearMap.sub_apply,shift_period (hx n)]; exact sub_self _
  · omega

def resolution (p : ℕ) : Resolution.{w} (p+p) where
  op j := step p j (simultaneous p)
  grade j := step_grade p j
  commute j r := Cyclic.step_map p j _ _ (delta r) (delta_sim p r)
  square j := sim_square p j

structure System (p : ℕ) where
  terms : ℕ → Family.{w}
  grade : ∀ j, homogeneous (p+p) j (terms j)
  closed : diff 0 (terms 0) = 0
  higher : ∀ j, diff (j+1) (terms (j+1)) = step p j (simultaneous p) (terms j)

def readout (A : System.{w} p) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) (j l : ℕ) :=
  (pair a b).comp (realize (A.terms j) X l)

/-- Comparison relative to each of the two supports, including output degree zero. -/
lemma compare (hp : 0 < p) (ho : Odd p) (A B : System.{w} p)
    (vertex : A.terms 0 0 = B.terms 0 0)
    (U V : Set X) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    (ha : d a = 0) (hb : d b = 0)
    (ua : pull (Pair.mk X U).inclusion a = 0) (vb : pull (Pair.mk X V).inclusion b = 0)
    (j l : ℕ) :
    ExactOn {U,V} (readout A a b j l - readout B a b j l) := by
  let z := fun j => A.terms j - B.terms j
  have e : readout A a b j l - readout B a b j l = (pair a b).comp (realize (z j) X l) := by
    apply on_basis
    intro s
    simp only [readout,LinearMap.sub_apply,LinearMap.comp_apply,realize,extend_single,z,
      value,Pi.sub_apply,map_sub]
  rw [e]
  refine (resolution p).exact z (fun i => grade_sub (A.grade i) (B.grade i))
    (sub_eq_zero.mpr vertex) ?_ ?_ _ _ (pair_dT a b ha hb) ?_ ?_ j l
  · simp only [z,diff_sub,A.closed,B.closed,sub_zero]
  · intro i
    change diff _ (A.terms _ - B.terms _) = step p i (simultaneous p) (A.terms i - B.terms i)
    rw [diff_sub,A.higher,B.higher,map_sub]
  · intro r y hy k W hW
    apply on_basis
    intro s
    rw [RelativeLaws.pull_single,LinearMap.comp_apply,realize,extend_single,OddDiagonal.naturality]
    refine pair_rel hp _ _ _ ?_ (value_grade hy s)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hW
    rcases hW with rfl|rfl
    · exact Or.inl ua
    · exact Or.inr vb
  intro i r y hy k s
  let f : Model k ⟶ X := s.down
  change pair a b (push f (step p i (simultaneous p) y k)) = 0
  rw [sim_step,Cyclic.step_map p i _ _ (push f) (push_shift f p)]
  exact pair_step ho _ _ _ (push_piece _ (hy k))

end Blocks

namespace Blocks
open P202Specs.AlexanderWhitney (interval postSimplex)
open Coproduct
attribute [local instance 2000] P202Specs.AlexanderWhitney.instFintypeDiagonal
variable {r s l : ℕ}

def frontCell (z : Simplex X l) (u : Split l) : Simplex X u.val.1 :=
  interval z 0 u.val.1 (by have := u.property; omega)
def backCell (z : Simplex X l) (u : Split l) : Simplex X u.val.2 :=
  interval z u.val.1 u.val.2 u.property.le

/-- Apply the two rotated higher diagonals to an Alexander–Whitney summand.
The degree-s map on the right crosses the entire left input. -/
def component (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) (u : Split l) :=
  (-1 : ℤ)^(s*u.val.1) • cat X
    ((t X ^ i) (value (D.D r) (frontCell z u)))
    ((t X ^ j) (value (D.D s) (backCell z u)))

def grid (D : Diagonal.{w} p) (r s : ℕ) : Grid Family.{w} := fun i j l =>
  ∑ u : Split l, component D r s i j (X := Model l) (ULift.up (𝟙 _)) u

lemma push_pow {Y : TopCat.{w}} (f : X ⟶ Y) (k : ℕ) (x : Tensor X) :
    push f ((t X ^ k) x) = (t Y ^ k) (push f x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,push_t,ih]

lemma value_grid (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) :
    value (grid D r s i j) z = ∑ u, component D r s i j z u := by
  let f : Model l ⟶ X := z.down
  change push f (∑ u, component D r s i j (X := Model l) (ULift.up (𝟙 _)) u) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [component,map_zsmul,push_cat,push_pow,← OddDiagonal.naturality _ f _ _,frontCell,
    backCell,P202.AlexanderWhitney.post_interval]
  rfl

lemma grid_grade (D : Diagonal.{w} p) (r s i j : ℕ) :
    homogeneous (p+p) (r+s) (grid D r s i j) := by
  intro l
  apply Submodule.sum_mem
  intro u _
  unfold component
  apply Submodule.smul_mem
  rw [show l+(r+s) = (u.val.1+r)+(u.val.2+s) by have := u.property; omega]
  exact cat_grade (rot_grade _ (value_grade (D.graded _) _)) (rot_grade _ (value_grade (D.graded _) _))

lemma grid_period (D : Diagonal.{w} p) (r s i : ℕ) :
    grid D r s i p = grid D r s i 0 := by
  funext l
  unfold grid
  apply Finset.sum_congr rfl
  intro u _
  simp only [component,period (value_grade (D.graded s) _),pow_zero,Module.End.one_apply]

lemma grid_shift (D : Diagonal.{w} p) (r s i j : ℕ) :
    simultaneous p (grid D r s i j) = grid D r s (i+1) (j+1) := by
  funext l
  change shift p _ (∑ u : Split l, component D r s i j (X := Model l) (ULift.up (𝟙 _)) u) = _
  rw [map_sum]
  unfold grid
  apply Finset.sum_congr rfl
  intro u _
  simp only [component,map_zsmul,shift_cat (rot_grade i (value_grade (D.graded r) _)),
    pow_succ',Module.End.mul_apply]

lemma eval_wrong (a : Co X m (ZMod p)) {x : Tensor X} (hx : x ∈ piece X p r)
    (h : r ≠ p*m) : evaluate a x = 0 := by
  rw [← pair_const a 0]
  refine piece_induction hx (P := fun z => pairing (fun _ => a) 0 z = 0) (by simp) ?_
    (fun _ _ ha hb => by simp [ha,hb]) (fun _ _ ha => by simp [ha])
  intro l hl hd
  rw [pair_pure]
  by_contra hn
  exact h (by simpa only [hd,hl] using entry_degree _ _ _ hn)

lemma pair_component (ho : Odd p) (D : Diagonal.{w} p)
    (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) (r s i j : ℕ) (z : Simplex X l) (u : Split l) :
    pair a b (component D r s i j z u) =
      (-1 : ℤ)^(s*u.val.1) • (evaluate a (value (D.D r) (frontCell z u)) *
        evaluate b (value (D.D s) (backCell z u))) := by
  rw [component,map_zsmul,pair_cat _ _ (rot_grade i (value_grade (D.graded r) _)),
    rotate_eval ho _ i (value_grade (D.graded r) _),rotate_eval ho _ j (value_grade (D.graded s) _)]

lemma pair_grid (ho : Odd p) (D : Diagonal.{w} p)
    (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) (r s i j : ℕ) (z : Simplex X l) :
    pair a b (value (grid D r s i j) z) = pair a b (value (grid D r s 0 0) z) := by
  simp only [value_grid,map_sum,pair_component ho]

lemma grid_even (ho : Odd p) (D : Diagonal.{w} p)
    (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) (hr : Even r) (hs : Even s)
    (z : Simplex X l) :
    pair a b (value (grid D r s 0 0) z) = evenTerm D a b l (r,s) (gen z) := by
  rw [value_grid,map_sum]
  have vanish (u : Split l) (ne : u.val ≠ (p*m-r,p*n-s)) :
      pair a b (component D r s 0 0 z u) = 0 := by
    rw [pair_component ho]
    by_cases h : u.val.1+r = p*m
    · have k : u.val.2+s ≠ p*n := fun e => ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rw [eval_wrong _ (value_grade (D.graded s) _) k,mul_zero,smul_zero]
    rw [eval_wrong _ (value_grade (D.graded r) _) h,zero_mul,smul_zero]
  by_cases e : p*m-r + (p*n-s) = l
  · subst l
    rw [Finset.sum_eq_single_of_mem (⟨(p*m-r,p*n-s),rfl⟩ : Split _) (Finset.mem_univ _)]
    · rw [pair_component ho,(hs.mul_right _).neg_one_pow,one_smul,evenTerm,
        dite_eq_left ⟨hr,hs,rfl⟩]
      change _ = cup (mult p) rfl (raw D a r) (raw D b s) (Finsupp.single z 1)
      rw [RelativeLaws.cup_single]
      simp only [raw,LinearMap.comp_apply,realize,extend_single]
      rfl
    intro u _ h
    exact vanish u fun he => h (Subtype.ext he)
  rw [evenTerm,dite_eq_right (fun h => e h.2.2),LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro u _
  exact vanish u fun h => e (by have hu := u.property; rw [h] at hu; exact hu)

def probe (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) (z : Simplex X l) :
    Family.{w} →ₗ[ℤ] ZMod p :=
  (pair a b).comp ((push (show Model l ⟶ X from z.down)).comp (LinearMap.proj l))

lemma grid_weight (ho : Odd p) (D : Diagonal.{w} p)
    (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) (he : Even (r+s))
    (z : Simplex X l) :
    probe a b z (weight p r s (grid D r s)) = evenTerm D a b l (r,s) (gen z) := by
  rw [weight_map]
  rw [Nat.even_iff] at he
  by_cases hr : r%2 = 0
  · rw [weight,ite_eq_left hr]
    exact grid_even ho D a b (Nat.even_iff.mpr hr) (Nat.even_iff.mpr (by omega)) z
  have hs : s%2 ≠ 0 := by omega
  rw [weight,ite_eq_right hr,ite_eq_right hs,evenTerm,dite_eq_right (fun h => hr (Nat.even_iff.mp h.1)),
    LinearMap.zero_apply]
  have h : (∑ j ∈ Finset.range p, (j : ZMod p)) = 0 := by
    rw [← Nat.cast_sum,Finset.sum_range_id]
    obtain ⟨k,hk⟩ := ho
    have heq : p*(p-1)/2 = p*k := by
      rw [show p-1=2*k by omega,show p*(2*k) = p*k*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [heq,Nat.cast_mul,ZMod.natCast_self,zero_mul]
  change ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j,
    pair a b (value (grid D r s i j) z) = 0
  simp only [pair_grid ho D a b r s,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.sum_mul,h,zero_mul]

lemma eval_total (ho : Odd p) (D : Diagonal.{w} p)
    (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) (i : ℕ) :
    (pair a b).comp (realize (total p (grid D) ((m+n-2*i)*(p-1))) X (deg p i (m+n))) =
      fullTerms D i a b := by
  apply on_basis
  intro z
  rw [LinearMap.comp_apply,realize,extend_single]
  change probe a b z (total _ _ _) = _
  rw [total,map_sum,fullTerms,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro u hu
  apply grid_weight ho
  rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hu]
  exact Even.mul_left (Nat.even_iff.mpr (by rw [Nat.odd_iff] at ho; omega)) _

lemma total_grade (D : Diagonal.{w} p) (k : ℕ) :
    homogeneous (p+p) k (total p (grid D) k) := by
  intro l
  rw [total,Finset.sum_apply]
  apply Submodule.sum_mem
  intro u hu
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hu]
  unfold weight
  split_ifs
  · exact grid_grade D _ _ _ _ l
  · exact grid_grade D _ _ _ _ l
  simp only [Finset.sum_apply]
  exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => grid_grade D _ _ _ _ l

def out (D : Diagonal.{w} p) (r i : ℕ) (z : Simplex X l) :=
  (t X ^ i) (value (D.D r) z)

def incoming (D : Diagonal.{w} p) (r i : ℕ) : ∀ {l}, Simplex X l → Tensor X
  | 0, _ => 0
  | l+1, z => (t X ^ i) (realize (D.D r) X l (bd X l (gen z)))

def lower (D : Diagonal.{w} p) (r i : ℕ) (z : Simplex X l) :=
  (t X ^ i) (value (diff r (D.D r)) z)

lemma d_out (D : Diagonal.{w} p) (r i : ℕ) (z : Simplex X l) :
    dT X (out D r i z) = lower D r i z + (-1 : ℤ)^r • incoming D r i z := by
  have e (x : Tensor X) : dT X ((t X ^ i) x) = (t X ^ i) (dT X x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',Module.End.mul_apply,d_rotate,ih]; rfl
  rw [out,e,lower]
  cases l with
  | zero =>
    rw [incoming,smul_zero,add_zero]
    exact congrArg (t X ^ i) (push_d (show Model 0 ⟶ X from z.down) (D.D r 0)).symm
  | succ l =>
    rw [value_diff,map_sub,map_zsmul,incoming]
    exact (sub_add_cancel _ _).symm

def leftIn (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) (u : Split l) :=
  (-1 : ℤ)^(s*(u.val.1+1)) • cat X (incoming D r i (frontCell z u)) (out D s j (backCell z u))

def rightIn (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) (u : Split l) :=
  (-1 : ℤ)^(s*u.val.1+u.val.1) • cat X (out D r i (frontCell z u)) (incoming D s j (backCell z u))

def leftOut (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) (u : Split l) :=
  (-1 : ℤ)^(s*u.val.1) • cat X (lower D r i (frontCell z u)) (out D s j (backCell z u))

def rightOut (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) (u : Split l) :=
  (-1 : ℤ)^r • ((-1 : ℤ)^((s+1)*u.val.1) •
    cat X (out D r i (frontCell z u)) (lower D s j (backCell z u)))

lemma component_d (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) (u : Split l) :
    dT X (component D r s i j z u) =
      leftOut D r s i j z u + rightOut D r s i j z u +
      (-1 : ℤ)^(r+s) • (leftIn D r s i j z u + rightIn D r s i j z u) := by
  have hx : out D r i (frontCell z u) ∈ piece X p (u.val.1+r) :=
    rot_grade _ (value_grade (D.graded _) _)
  change dT X ((-1 : ℤ)^(s*u.val.1) • cat X (out D r i (frontCell z u))
    (out D s j (backCell z u))) = _
  rw [map_zsmul,d_cat hx,d_out,d_out]
  simp only [leftOut,rightOut,leftIn,rightIn,map_add,map_zsmul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_add,smul_smul,← pow_add]
  rw [show r+s+s*(u.val.1+1) = s*u.val.1+r+2*s by ring,
    pow_add _ _ (2*s),pow_mul _ 2 s,show (-1:ℤ)^2=1 by decide,one_pow,mul_one,
    show r+(s+1)*u.val.1=s*u.val.1+(u.val.1+r) by ring,
    show r+s+(s*u.val.1+u.val.1)=s*u.val.1+(u.val.1+r+s) by ring]
  abel

def leg (D : Diagonal.{w} p) (r i : ℕ) (X : TopCat.{w}) (l : ℕ) :=
  (t X ^ i).comp (realize (D.D r) X l)

def pieceCup (D : Diagonal.{w} p) (r s i j : ℕ) (X : TopCat.{w}) {l : ℕ} (u : Split l) :=
  (-1 : ℤ)^(s*u.val.1) • cup (cat X) u.property (leg D r i X u.val.1) (leg D s j X u.val.2)

lemma realize_grid (D : Diagonal.{w} p) (r s i j : ℕ) (X : TopCat.{w}) (l : ℕ) :
    realize (grid D r s i j) X l = ∑ u : Split l, pieceCup D r s i j X u := by
  apply on_basis
  intro z
  rw [realize,extend_single,value_grid,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [pieceCup,LinearMap.smul_apply,RelativeLaws.cup_single]
  simp only [leg,LinearMap.comp_apply,realize,extend_single]
  rfl

lemma incoming_pair (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X (l+1)) (u : Split l) :
    leftIn D r s i j z (leftSplit l (some u)) + rightIn D r s i j z (rightSplit l (some u)) =
      pieceCup D r s i j X u (bd X l (gen z)) := by
  obtain ⟨⟨a,b⟩,h⟩ := u
  change a+b=l at h
  subst l
  have e := DFunLike.congr_fun (OrdinaryProducts.cupLeibniz X _ _ _ (cat X)
    a b (leg D r i X a) (leg D s j X b)) (gen z)
  rw [pieceCup,LinearMap.smul_apply]
  change _ = (-1 : ℤ)^(s*a) • d (cup (cat X) rfl (leg D r i X a) (leg D s j X b)) (gen z)
  rw [e,LinearMap.add_apply,LinearMap.smul_apply,smul_add,smul_smul,← pow_add,gen,
    RelativeLaws.cup_single,RelativeLaws.cup_single]
  unfold leftIn rightIn
  change (-1 : ℤ)^(s*(a+1+1)) • _ + (-1 : ℤ)^(s*a+a) • _ = _
  rw [show s*(a+1+1)=s*a+2*s by ring,pow_add _ _ (2*s),pow_mul _ 2 s,
    show (-1:ℤ)^2=1 by decide,one_pow,mul_one]
  simp only [leg,d,LinearMap.comp_apply,realize,extend_single]
  rfl

lemma incoming_sum (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X (l+1)) :
    (∑ u, (leftIn D r s i j z u + rightIn D r s i j z u)) =
      realize (grid D r s i j) X l (bd X l (gen z)) := by
  have hl : leftIn D r s i j z (leftSplit l none) = 0 := by
    change (-1:ℤ)^_ • cat X 0 _ = 0
    simp
  have hr : rightIn D r s i j z (rightSplit l none) = 0 := by
    change (-1:ℤ)^_ • cat X _ 0 = 0
    simp
  rw [Finset.sum_add_distrib,← Equiv.sum_comp (leftSplit l),← Equiv.sum_comp (rightSplit l),
    Fintype.sum_option,Fintype.sum_option,hl,hr,zero_add,zero_add,← Finset.sum_add_distrib,
    realize_grid,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun u _ => incoming_pair D r s i j z u

lemma diff_grid (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) :
    value (diff (r+s) (grid D r s i j)) z =
      (∑ u, leftOut D r s i j z u) + ∑ u, rightOut D r s i j z u := by
  have e : dT X (value (grid D r s i j) z) =
      (∑ u, leftOut D r s i j z u) + (∑ u, rightOut D r s i j z u) +
        (-1 : ℤ)^(r+s) • ∑ u, (leftIn D r s i j z u + rightIn D r s i j z u) := by
    rw [value_grid,map_sum,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => component_d D r s i j z u
  cases l with
  | zero =>
    rw [split_zero (fun u => leftIn D r s i j z u + rightIn D r s i j z u)] at e
    have h : leftIn D r s i j z ⟨(0,0),rfl⟩ + rightIn D r s i j z ⟨(0,0),rfl⟩ = 0 := by
      simp [leftIn,rightIn,incoming]
    rw [h,smul_zero,add_zero] at e
    exact (push_d (show Model 0 ⟶ X from z.down) _).trans e
  | succ l =>
    rw [value_diff,e,incoming_sum]
    exact add_sub_cancel_right _ _

lemma lower_succ (D : Diagonal.{w} p) (r i : ℕ) (z : Simplex X l) :
    lower D (r+1) i z =
      if r%2 = 0 then out D r (i+1) z - out D r i z
      else ∑ k ∈ Finset.range p, out D r (i+k) z := by
  let f : Model l ⟶ X := z.down
  rw [lower,D.higher]
  change (t X ^ i) (push f (step p r (t _) (D.D r l))) = _
  rw [Cyclic.step_map p r _ _ (push f) (push_t f),step]
  split
  · rw [LinearMap.sub_apply,Module.End.one_apply,map_sub,out,out,pow_succ]
    rfl
  simp only [LinearMap.sum_apply,map_sum,out,pow_add,Module.End.mul_apply]
  rfl

lemma lower_zero (D : Diagonal.{w} p) (i : ℕ) (z : Simplex X l) :
    lower D 0 i z = 0 := by simp [lower,D.chain,value]

lemma left_out_sum (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) :
    (∑ u, leftOut D r s i j z u) = value (dl p (grid D) r s i j) z := by
  cases r with
  | zero => simp [leftOut,lower_zero,dl,value]
  | succ r =>
    let L : Family.{w} →ₗ[ℤ] Tensor X :=
      (push (show Model l ⟶ X from z.down)).comp (LinearMap.proj l)
    have h (i : ℕ) : L (grid D r s i j) = ∑ u, component D r s i j z u :=
      value_grid D r s i j z
    change _ = L (leftD p r (grid D r s) i j)
    unfold leftD
    split
    · rename_i hr
      rw [map_sub,h,h,← Finset.sum_sub_distrib]
      simp only [leftOut,lower_succ,hr,ite_true,map_sub,LinearMap.sub_apply,smul_sub]
      rfl
    rename_i hr
    rw [map_sum]
    simp only [leftOut,lower_succ,hr,ite_false,map_sum,LinearMap.sum_apply,Finset.smul_sum,h]
    rw [Finset.sum_comm]
    rfl

lemma right_out_sum (D : Diagonal.{w} p) (r s i j : ℕ) (z : Simplex X l) :
    (∑ u, rightOut D r s i j z u) = value (dr p (grid D) r s i j) z := by
  cases s with
  | zero => simp [rightOut,lower_zero,dr,value]
  | succ s =>
    let L : Family.{w} →ₗ[ℤ] Tensor X :=
      (push (show Model l ⟶ X from z.down)).comp (LinearMap.proj l)
    have h (j : ℕ) : L (grid D r s i j) = ∑ u, component D r s i j z u :=
      value_grid D r s i j z
    change _ = L (rightD p r s (grid D r s) i j)
    have sign (a : ℕ) : (-1:ℤ)^((s+1+1)*a) = (-1:ℤ)^(s*a) := by
      rw [show (s+1+1)*a=s*a+2*a by ring,pow_add,pow_mul _ 2 a,show (-1:ℤ)^2=1 by decide,one_pow,mul_one]
    unfold rightD
    rw [map_zsmul]
    split
    · rename_i hs
      rw [map_sub,h,h,← Finset.sum_sub_distrib]
      simp only [rightOut,sign,lower_succ,hs,ite_true,map_sub,smul_sub,Finset.smul_sum]
      rfl
    rename_i hs
    rw [map_sum]
    simp only [rightOut,sign,lower_succ,hs,ite_false,map_sum,Finset.smul_sum,h]
    rw [Finset.sum_comm]
    rfl

lemma grid_chain (D : Diagonal.{w} p) (r s i j : ℕ) :
    delta (r+s) (grid D r s i j) = dl p (grid D) r s i j + dr p (grid D) r s i j := by
  funext l
  let z : Simplex (Model.{w} l) l := ULift.up (𝟙 _)
  have e := diff_grid D r s i j z
  rw [left_out_sum,right_out_sum] at e
  change push (𝟙 (Model l)) _ = push (𝟙 (Model l)) _ + push (𝟙 (Model l)) _ at e
  simp only [push_id] at e
  exact e

def productSystem (D : Diagonal.{w} p) : System.{w} p where
  terms := total p (grid D)
  grade := total_grade D
  closed := by
    have e := grid_chain D 0 0 0 0
    simpa [total,weight,dl,dr,delta] using e
  higher := Coproduct.chain p (grid D) (simultaneous p) delta
    (grid_period D) (grid_shift D) (grid_chain D)

def vertex (p : ℕ) : Tensor (Model.{w} 0) :=
  pureWord (List.replicate p (⟨0,ULift.up (𝟙 _)⟩ : Cell (Model 0)))

lemma vertex_D (hp : 0 < p) (D : Diagonal.{w} p) :
    D.D 0 0 = vertex p := by
  rw [D.initial]
  change awIter _ (p-1) 0 (gen (ULift.up (𝟙 _))) = _
  rw [aw_zero,show p-1+1=p by omega]
  rfl

lemma product_vertex (hp : 0 < p) (D : Diagonal.{w} p) :
    (productSystem D).terms 0 0 = cat _ (vertex p) (vertex p) := by
  have e : (productSystem D).terms 0 = grid D 0 0 0 0 := by simp [productSystem,total,weight]
  rw [e,grid,split_zero]
  simp only [component,frontCell,backCell,P202.AlexanderWhitney.interval_self,
    pow_zero,zero_mul,one_smul,Module.End.one_apply,value,vertex_D hp D]
  change cat _ (push (𝟙 _) _) (push (𝟙 _) _) = _
  rw [push_id]
end Blocks

namespace Blocks
variable {a b c r s u v : ℕ} {Y : TopCat.{w}}

/-- Multiply pairs of blocks. The middle two blocks cross with their Koszul sign. -/
def weave (a b : ℕ) (X : TopCat.{w}) : Tensor X →ₗ[ℤ] Module.End ℤ (Tensor X) :=
  extend fun l => extend fun m =>
    (-1 : ℤ)^(degree (l.drop a)*degree (m.take b)) •
    pureWord (l.take a ++ m.take b ++ (l.drop a ++ m.drop b))

lemma weave_pure (l k m n : Word X) (hl : l.length = a) (hm : m.length = b) :
    weave a b X (pureWord (l++k)) (pureWord (m++n)) =
      (-1 : ℤ)^(degree k*degree m) • pureWord (l++m++(k++n)) := by
  subst a b
  simp only [weave,pureWord,extend_single,List.take_left,List.drop_left]

lemma blocks_ind {z : Tensor X} (hz : z ∈ piece X (a+a) r)
    {P : Tensor X → Prop} (zero : P 0)
    (basis : ∀ l k : Word X, l.length = a → k.length = a →
      degree l + degree k = r → P (pureWord (l++k)))
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ (i : ℤ) x, P x → P (i • x)) : P z := by
  refine piece_induction hz zero ?_ add mul
  intro l hl hd
  simpa only [List.take_append_drop] using basis (l.take a) (l.drop a)
    (by simp [hl]) (by simp [hl]) (by rw [← degree_append,List.take_append_drop,hd])

lemma weave_grade {x y : Tensor X} (hx : x ∈ piece X (a+a) r) (hy : y ∈ piece X (b+b) s) :
    weave a b X x y ∈ piece X ((a+b)+(a+b)) (r+s) := by
  refine blocks_ind hx (P := fun x => weave a b X x y ∈ piece X ((a+b)+(a+b)) (r+s))
    (by simp) ?_ (fun _ _ h k => by rw [map_add,LinearMap.add_apply]; exact add_mem h k)
    (fun i _ h => by rw [map_zsmul,LinearMap.smul_apply]; exact Submodule.smul_mem _ i h)
  intro l k hl hk hd
  refine blocks_ind hy (P := fun y => weave a b X (pureWord (l++k)) y ∈ piece X ((a+b)+(a+b)) (r+s))
    (by simp) ?_ (fun _ _ h k => by rw [map_add]; exact add_mem h k)
    (fun i _ h => by rw [map_zsmul]; exact Submodule.smul_mem _ i h)
  intro m n hm hn he
  rw [weave_pure _ _ _ _ hl hm]
  apply Submodule.smul_mem
  exact piece_pure _ (by simp [hl,hk,hm,hn,add_assoc]) (by simp only [degree_append]; omega)

lemma push_weave (f : X ⟶ Y) (a b : ℕ) (x y : Tensor X) :
    push f (weave a b X x y) = weave a b Y (push f x) (push f y) := by
  suffices e : push f ∘ₗ (weave a b X).flip y = (weave a b Y).flip (push f y) ∘ₗ push f from
    DFunLike.congr_fun e x
  apply on_basis
  intro l
  suffices e : push f ∘ₗ weave a b X (pureWord l) = weave a b Y (push f (pureWord l)) ∘ₗ push f from
    DFunLike.congr_fun e y
  apply on_basis
  intro v
  change push f (weave a b X (pureWord l) (pureWord v)) =
    weave a b Y (push f (pureWord l)) (push f (pureWord v))
  rw [push_pure,push_pure]
  have h {W : TopCat.{w}} (l m : Word W) :
      weave a b W (pureWord l) (pureWord m) =
      (-1 : ℤ)^(degree (l.drop a)*degree (m.take b)) •
        pureWord (l.take a ++ m.take b ++ (l.drop a ++ m.drop b)) := by
    simp only [weave,pureWord,extend_single]
  simp only [h,map_zsmul,push_pure,List.map_append,← List.map_take,← List.map_drop,degree_map]

lemma weave_assoc {x y z : Tensor X}
    (hx : x ∈ piece X (a+a) r) (hy : y ∈ piece X (b+b) s) (hz : z ∈ piece X (c+c) u) :
    weave (a+b) c X (weave a b X x y) z = weave a (b+c) X x (weave b c X y z) := by
  let P := fun x y z => weave (a+b) c X (weave a b X x y) z = weave a (b+c) X x (weave b c X y z)
  refine blocks_ind hx (P := fun x => P x y z) (by simp [P]) ?_
    (fun _ _ h k => by simp only [P,map_add,LinearMap.add_apply] at *; rw [h,k])
    (fun i _ h => by simp only [P,map_zsmul,LinearMap.smul_apply] at *; rw [h])
  intro l k hl hk _
  refine blocks_ind hy (P := fun y => P (pureWord (l++k)) y z) (by simp [P]) ?_
    (fun _ _ h k => by simp only [P,map_add,LinearMap.add_apply] at *; rw [h,k])
    (fun i _ h => by simp only [P,map_zsmul,LinearMap.smul_apply] at *; rw [h])
  intro m n hm hn _
  refine blocks_ind hz (P := fun z => P (pureWord (l++k)) (pureWord (m++n)) z) (by simp [P]) ?_
    (fun _ _ h k => by simp only [P,map_add] at *; rw [h,k])
    (fun i _ h => by simp only [P,map_zsmul] at *; rw [h])
  intro o t ho ht _
  unfold P
  rw [weave_pure _ _ _ _ hl hm,weave_pure _ _ _ _ hm ho,map_zsmul,LinearMap.smul_apply,
    map_zsmul,weave_pure _ _ _ _ (show (l++m).length=a+b by simp [hl,hm]) ho,
    weave_pure _ _ _ _ hl (show (m++o).length=b+c by simp [hm,ho])]
  simp only [List.append_assoc,smul_smul,← pow_add,degree_append]
  ring_nf

lemma weave_cat {x y z w : Tensor X} (hx : x ∈ piece X a r) (hy : y ∈ piece X a s)
    (hz : z ∈ piece X b u) (hw : w ∈ piece X b v) :
    weave a b X (cat X x y) (cat X z w) = (-1 : ℤ)^(s*u) • cat X (cat X x z) (cat X y w) := by
  let P := fun x y z w =>
    weave a b X (cat X x y) (cat X z w) = (-1 : ℤ)^(s*u) • cat X (cat X x z) (cat X y w)
  refine piece_induction hx (P := fun x => P x y z w) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x' y' h k'
    simp only [P,map_add,LinearMap.add_apply,smul_add] at h k' ⊢
    rw [h,k']
  · intro i x' h
    simp only [P,map_zsmul,LinearMap.smul_apply] at h ⊢
    rw [h,smul_comm i]
  intro l hl el
  refine piece_induction hy (P := fun y => P (pureWord l) y z w) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x' y' h k'
    simp only [P,map_add,LinearMap.add_apply,smul_add] at h k' ⊢
    rw [h,k']
  · intro i x' h
    simp only [P,map_zsmul,LinearMap.smul_apply] at h ⊢
    rw [h,smul_comm i]
  intro k hk ek
  refine piece_induction hz (P := fun z => P (pureWord l) (pureWord k) z w) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x' y' h k'
    simp only [P,map_add,LinearMap.add_apply,smul_add] at h k' ⊢
    rw [h,k']
  · intro i x' h
    simp only [P,map_zsmul,LinearMap.smul_apply] at h ⊢
    rw [h,smul_comm i]
  intro m hm em
  refine piece_induction hw (P := fun w => P (pureWord l) (pureWord k) (pureWord m) w) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x' y' h k'
    simp only [P,map_add,smul_add] at h k' ⊢
    rw [h,k']
  · intro i x' h
    simp only [P,map_zsmul] at h ⊢
    rw [h,smul_comm i]
  intro n hn en
  unfold P
  rw [cat_pure,cat_pure,cat_pure,cat_pure,cat_pure,weave_pure _ _ _ _ hl hm,ek,em]

lemma d_zero {x : Tensor X} (hx : x ∈ piece X a 0) : dT X x = 0 := by
  refine piece_induction hx (P := fun z => dT X z = 0) (by simp) ?_
    (fun _ _ h k => by simp [h,k]) (fun _ _ h => by simp [h])
  intro l _ hd
  rw [d_pure,boundary_zero _ hd]

lemma weave_d_cat {x y z w : Tensor X} (hx : x ∈ piece X a r) (hy : y ∈ piece X a s)
    (hz : z ∈ piece X b u) (hw : w ∈ piece X b v) :
    dT X (weave a b X (cat X x y) (cat X z w)) =
      weave a b X (dT X (cat X x y)) (cat X z w) +
        (-1 : ℤ)^(r+s) • weave a b X (cat X x y) (dT X (cat X z w)) := by
  have sy : (-1 : ℤ)^((s-1)*u) • cat X (cat X x z) (cat X (dT X y) w) =
      (-1 : ℤ)^(s*u+u) • cat X (cat X x z) (cat X (dT X y) w) := by
    cases s with
    | zero => simp [d_zero hy]
    | succ s =>
      rw [show (s+1)*u+u=s*u+2*u by ring,pow_add,pow_mul _ 2 u,
        show (-1:ℤ)^2=1 by decide,one_pow,mul_one]
      rfl
  have sz : (-1 : ℤ)^(s*(u-1)) • cat X (cat X x (dT X z)) (cat X y w) =
      (-1 : ℤ)^(s*u+s) • cat X (cat X x (dT X z)) (cat X y w) := by
    cases u with
    | zero => simp [d_zero hz]
    | succ u =>
      rw [show s*(u+1)+s=s*u+2*s by ring,pow_add,pow_mul _ 2 s,
        show (-1:ℤ)^2=1 by decide,one_pow,mul_one]
      rfl
  rw [weave_cat hx hy hz hw,map_zsmul,d_cat (cat_grade hx hz),d_cat hx z,d_cat hy w,
    d_cat hx y,d_cat hz w]
  simp only [map_add,map_zsmul,LinearMap.add_apply,LinearMap.smul_apply,
    weave_cat (boundary_grade hx) hy hz hw,weave_cat hx (boundary_grade hy) hz hw,
    weave_cat hx hy (boundary_grade hz) hw,weave_cat hx hy hz (boundary_grade hw),sy,sz]
  simp only [smul_add,smul_smul,← pow_add]
  rw [show r+s+(s*u+s)=s*u+r+2*s by ring,pow_add _ _ (2*s),pow_mul _ 2 s,
    show (-1:ℤ)^2=1 by decide,one_pow,mul_one]
  ring_nf
  abel

lemma weave_d {x y : Tensor X} (hx : x ∈ piece X (a+a) r) (hy : y ∈ piece X (b+b) s) :
    dT X (weave a b X x y) =
      weave a b X (dT X x) y + (-1 : ℤ)^r • weave a b X x (dT X y) := by
  let P := fun x y => dT X (weave a b X x y) =
      weave a b X (dT X x) y + (-1 : ℤ)^r • weave a b X x (dT X y)
  refine blocks_ind hx (P := fun x => P x y) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x y h k
    simp only [P,map_add,LinearMap.add_apply,smul_add] at h k ⊢
    rw [h,k]; abel
  · intro i x h
    simp only [P,map_zsmul,LinearMap.smul_apply] at h ⊢
    rw [h,smul_add,smul_comm i]
  intro l k hl hk hd
  refine blocks_ind hy (P := P (pureWord (l++k))) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x y h k
    simp only [P,map_add,smul_add] at h k ⊢
    rw [h,k]; abel
  · intro i x h
    simp only [P,map_zsmul] at h ⊢
    rw [h,smul_add,smul_comm i]
  intro m n hm hn he
  subst r
  simpa only [cat_pure] using weave_d_cat (piece_pure _ hl rfl) (piece_pure _ hk rfl)
    (piece_pure _ hm rfl) (piece_pure _ hn rfl)

lemma shift_weave {x y : Tensor X} (hx : x ∈ piece X (1+1) r) (hy : y ∈ piece X (b+b) s) :
    shift (b+1) X (weave 1 b X x y) = (-1 : ℤ)^(r*s) • weave b 1 X y x := by
  let P := fun x y => shift (b+1) X (weave 1 b X x y) = (-1 : ℤ)^(r*s) • weave b 1 X y x
  refine blocks_ind hx (P := fun x => P x y) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x y h k
    simp only [P,map_add,LinearMap.add_apply,smul_add] at h k ⊢
    rw [h,k]
  · intro i x h
    simp only [P,map_zsmul,LinearMap.smul_apply] at h ⊢
    rw [h,smul_comm i]
  intro l k hl hk hd
  refine blocks_ind hy (P := P (pureWord (l++k))) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x y h k
    simp only [P,map_add,LinearMap.add_apply,smul_add] at h k ⊢
    rw [h,k]
  · intro i x h
    simp only [P,map_zsmul,LinearMap.smul_apply] at h ⊢
    rw [h,smul_comm i]
  intro m n hm hn he
  subst r s
  unfold P
  have t1 (l m : Word X) (e : l.length = 1) : t X (pureWord (l++m)) =
      (-1 : ℤ)^(degree l*degree m) • pureWord (m++l) := by
    simpa only [e,pow_one] using t_block l m
  rw [weave_pure _ _ _ _ hl hm,weave_pure _ _ _ _ hm hl,map_zsmul,
    ← cat_pure,shift_cat (piece_pure _ (show (l++m).length=b+1 by simp [hl,hm,add_comm]) rfl),
    t1 l _ hl,t1 k _ hk,map_zsmul (cat X),LinearMap.smul_apply,map_zsmul,cat_pure]
  simp only [smul_smul,← pow_add]
  rw [show (degree l+degree k)*(degree m+degree n)+degree n*degree l =
    degree k*degree m+(degree l*degree m+degree k*degree n)+2*(degree n*degree l) by ring,
    pow_add _ _ (2*_ ),pow_mul _ 2,show (-1:ℤ)^2=1 by decide,one_pow,mul_one]

def atBlocks (q : ℕ) (f : Co X m (ZMod p)) (g : Co X n (ZMod p)) : Tensor X →ₗ[ℤ] ZMod p :=
  extend fun l => evaluate f (pureWord (l.take q)) * evaluate g (pureWord (l.drop q))

lemma at_pure (f : Co X m (ZMod p)) (g : Co X n (ZMod p)) (l k : Word X) (hl : l.length = a) :
    atBlocks a f g (pureWord (l++k)) = evaluate f (pureWord l) * evaluate g (pureWord k) := by
  subst a
  simp only [atBlocks,pureWord,extend_single,List.take_left,List.drop_left]

lemma at_weave (f : Co X m (ZMod p)) (g : Co X n (ZMod p))
    {x y : Tensor X} (hx : x ∈ piece X (a+a) r) (hy : y ∈ piece X (b+b) s) :
    atBlocks (a+b) f g (weave a b X x y) =
      (-1 : ZMod p)^(a*n*(b*m)) * (atBlocks a f g x * atBlocks b f g y) := by
  let P := fun x y => atBlocks (a+b) f g (weave a b X x y) =
      (-1 : ZMod p)^(a*n*(b*m)) * (atBlocks a f g x * atBlocks b f g y)
  refine blocks_ind hx (P := fun x => P x y) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x y h k
    simp only [P,map_add,LinearMap.add_apply,add_mul,mul_add] at h k ⊢
    rw [h,k]
  · intro i x h
    simp only [P,map_zsmul,LinearMap.smul_apply] at h ⊢
    simp only [zsmul_eq_mul]
    rw [h]; ring
  intro l k hl hk _
  refine blocks_ind hy (P := P (pureWord (l++k))) (by simp [P]) ?_ ?_ ?_
  rotate_left
  · intro x y h k
    simp only [P,map_add,mul_add] at h k ⊢
    rw [h,k]
  · intro i x h
    simp only [P,map_zsmul,zsmul_eq_mul] at h ⊢
    rw [h]; ring
  intro o t ho ht _
  unfold P
  rw [weave_pure _ _ _ _ hl ho,map_zsmul,at_pure _ _ _ _ (by simp [hl,ho]),
    at_pure _ _ _ _ hl,at_pure _ _ _ _ ho,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  have app {q : ℕ} (f : Co X q (ZMod p)) (l k : Word X) :
      evaluate f (pureWord (l++k)) = evaluate f (pureWord l)*evaluate f (pureWord k) := by
    simp [OddDiagonalSpec.evaluate,pureWord]
  rw [app,app]
  by_cases h : evaluate g (pureWord k) = 0
  · simp [h]
  by_cases j : evaluate f (pureWord o) = 0
  · simp [j]
  rw [← pair_const g 0,pair_pure] at h
  rw [← pair_const f 0,pair_pure] at j
  rw [entry_degree _ _ _ h,entry_degree _ _ _ j,hk,ho]
  ring

variable {Y : TopCat.{w}} {q r : ℕ}

def splitCell (c : Cell X) := awIter X 1 c.1 (gen c.2)

lemma split_grade (c : Cell X) : splitCell c ∈ piece X (1+1) c.1 := aw_piece 1 c.2

/-- Apply the binary Alexander–Whitney diagonal in every slot and gather the two blocks. -/
def expandWord : Word X → Tensor X
  | [] => pureWord []
  | c :: l => weave 1 l.length X (splitCell c) (expandWord l)

def expand (X : TopCat.{w}) : Module.End ℤ (Tensor X) := extend expandWord

@[simp] lemma expand_pure (l : Word X) : expand X (pureWord l) = expandWord l := extend_single _ _

lemma expand_grade (l : Word X) :
    expandWord l ∈ piece X (l.length+l.length) (degree l) := by
  induction l with
  | nil => exact piece_pure _ rfl rfl
  | cons c l ih =>
    rw [expandWord,List.length_cons,degree_cons,Nat.add_comm l.length 1]
    exact weave_grade (split_grade c) ih

lemma expand_piece {x : Tensor X} (h : x ∈ piece X q r) :
    expand X x ∈ piece X (q+q) r := by
  refine piece_induction h (P := fun x => expand X x ∈ piece X (q+q) r)
    (by simp) ?_ (fun _ _ u v => by rw [map_add]; exact add_mem u v)
    (fun i _ u => by rw [map_zsmul]; exact Submodule.smul_mem _ i u)
  intro l hl hd
  rw [expand_pure,← hl,← hd]
  exact expand_grade l

lemma push_expand (f : X ⟶ Y) (x : Tensor X) :
    push f (expand X x) = expand Y (push f x) := by
  suffices e : push f ∘ₗ expand X = expand Y ∘ₗ push f from DFunLike.congr_fun e x
  apply on_basis
  intro l
  change push f (expand X (pureWord l)) = expand Y (push f (pureWord l))
  rw [push_pure,expand_pure,expand_pure]
  induction l with
  | nil => simp [expandWord]
  | cons c l ih =>
    rw [List.map_cons,expandWord,expandWord,List.length_map,push_weave,ih,splitCell,gen,push_aw]
    rfl

lemma weave_empty_left (x : Tensor X) (h : x ∈ piece X (q+q) r) :
    weave 0 q X (pureWord []) x = x := by
  refine blocks_ind h (P := fun x => weave 0 q X (pureWord []) x = x) (by simp) ?_
    (fun _ _ u v => by rw [map_add,u,v]) (fun _ _ u => by rw [map_zsmul,u])
  intro l k hl _ _
  simpa using weave_pure [] [] l k rfl hl

lemma weave_empty_right (x : Tensor X) (h : x ∈ piece X (q+q) r) :
    weave q 0 X x (pureWord []) = x := by
  refine blocks_ind h (P := fun x => weave q 0 X x (pureWord []) = x) (by simp) ?_
    (fun _ _ u v => by rw [map_add,LinearMap.add_apply,u,v])
    (fun _ _ u => by rw [map_zsmul,LinearMap.smul_apply,u])
  intro l k hl _ _
  simpa using weave_pure l k [] [] hl rfl

lemma expand_snoc (l : Word X) (c : Cell X) :
    expandWord (l++[c]) = weave l.length 1 X (expandWord l) (splitCell c) := by
  induction l with
  | nil =>
    simp only [List.nil_append,expandWord,List.length_nil,weave_empty_left _ (split_grade c),
      weave_empty_right _ (split_grade c)]
  | cons a l ih =>
    rw [List.cons_append,expandWord,List.length_append,ih,List.length_singleton,List.length_cons,expandWord,
      Nat.add_comm l.length 1]
    simpa only [List.length_singleton,Nat.add_comm l.length 1] using
      (weave_assoc (split_grade a) (expand_grade l) (split_grade c)).symm

lemma expand_t {x : Tensor X} (hx : x ∈ piece X q r) :
    expand X (t X x) = shift q X (expand X x) := by
  refine piece_induction hx (P := fun z => expand X (t X z) = shift q X (expand X z))
    (by simp) ?_ (fun _ _ u v => by simp [u,v]) (fun _ _ u => by simp [u])
  intro l hl _
  subst q
  cases l with
  | nil =>
    have h : t X (pureWord []) = pureWord [] := by simp [t,pureWord,rotateWord]
    rw [h,expand_pure,expandWord]
    have e := shift_cat (piece_pure ([] : Word X) rfl rfl) (pureWord [])
    simpa only [h,cat_pure,List.nil_append] using e.symm
  | cons c l =>
    rw [t_cons,snoc_pure,map_zsmul,expand_pure,expand_snoc,expand_pure,expandWord,
      List.length_cons,shift_weave (split_grade c) (expand_grade l)]

lemma expand_prepend (c : Cell X) {x : Tensor X} (hx : x ∈ piece X q r) :
    expand X (prepend c x) = weave 1 q X (splitCell c) (expand X x) := by
  refine piece_induction hx (P := fun x =>
    expand X (prepend c x) = weave 1 q X (splitCell c) (expand X x))
    (by simp) ?_ (fun _ _ u v => by simp [u,v]) (fun _ _ u => by simp [u])
  intro l hl _
  rw [prepend_pure,expand_pure,expandWord,expand_pure,hl]

lemma expand_first (c : Cell X) (l : Word X) :
    expand X (firstD l c) = weave 1 l.length X (dT X (splitCell c)) (expandWord l) := by
  obtain ⟨_|k,z⟩ := c
  · change expand X 0 = weave 1 l.length X (dT X (awIter X 1 0 (gen z))) _
    rw [d_aw_zero,map_zero,map_zero,LinearMap.zero_apply]
  change _ = weave 1 l.length X (dT X (awIter X 1 (k+1) (gen z))) _
  rw [aw_chain OrdinaryProducts.cupLeibniz,first_sum]
  have e : bd X k (gen z) = ∑ i : Fin (k+2), (-1 : ℤ)^i.val • gen (face i z) :=
    P202.SingularChains.boundary_single ℤ ℤ X k z 1
  rw [e]
  simp only [map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,expand_pure,expandWord]
  rfl

lemma expand_d (x : Tensor X) : dT X (expand X x) = expand X (dT X x) := by
  suffices e : dT X ∘ₗ expand X = expand X ∘ₗ dT X from DFunLike.congr_fun e x
  apply on_basis
  intro l
  change dT X (expand X (pureWord l)) = expand X (dT X (pureWord l))
  induction l with
  | nil => simp [expandWord,boundaryWord]
  | cons c l ih =>
    rw [expand_pure,expandWord,weave_d (split_grade c) (expand_grade l),d_pure,boundaryWord,
      map_add,map_zsmul,expand_first,← d_pure,expand_prepend c (boundary_grade (piece_pure l rfl rfl)),
      ← ih,expand_pure]

attribute [local instance 2000] P202Specs.AlexanderWhitney.instFintypeDiagonal

lemma at_split (f : Co X m (ZMod p)) (g : Co X n (ZMod p)) (c : Cell X) :
    atBlocks 1 f g (splitCell c) = evalCell (cup (mult p) rfl f g) c := by
  obtain ⟨l,z⟩ := c
  have term (u : Split l) :
      atBlocks 1 f g (cup (appendCell u.val.2) u.property (awIter X 0 u.val.1)
        LinearMap.id (gen z)) =
      evalCell f ⟨u.val.1,frontCell z u⟩ * evalCell g ⟨u.val.2,backCell z u⟩ := by
    rw [gen,RelativeLaws.cup_single,LinearMap.id_apply,awIter,extend_single]
    simp only [appendCell,pureWord,extend_single]
    change atBlocks 1 f g (pureWord ([_]++[_])) = _
    rw [at_pure (a := 1) f g [_] [_] rfl]
    simp only [OddDiagonalSpec.evaluate,pureWord,extend_single,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    rfl
  change atBlocks 1 f g (awIter X (0+1) l (gen z)) = _
  rw [awIter,LinearMap.sum_apply,map_sum]
  by_cases hl : l = m+n
  · subst l
    rw [Finset.sum_eq_single_of_mem (⟨(m,n),rfl⟩ : Split (m+n)) (Finset.mem_univ _),term]
    · simp only [evalCell,dite_true]
      rw [RelativeLaws.cup_single]
      rfl
    rintro ⟨⟨a,b⟩,h⟩ _ ne
    have hn : b ≠ n := fun e => ne (Subtype.ext (Prod.ext (by dsimp at *; omega) e))
    rw [term]
    simp [evalCell,hn]
  rw [evalCell,dite_eq_right (show l ≠ m+n from hl)]
  apply Finset.sum_eq_zero
  rintro ⟨⟨a,b⟩,h⟩ _
  rw [term]
  by_cases e : a = m
  · have hn : b ≠ n := by dsimp at h; omega
    simp [evalCell,hn]
  simp [evalCell,e]

lemma at_expand (f : Co X m (ZMod p)) (g : Co X n (ZMod p)) (l : Word X) :
    atBlocks l.length f g (expandWord l) =
      (-1 : ZMod p)^(l.length.choose 2*m*n) *
        evaluate (cup (mult p) rfl f g) (pureWord l) := by
  induction l with
  | nil => simp [expandWord,atBlocks,pureWord,OddDiagonalSpec.evaluate]
  | cons c l ih =>
    rw [expandWord,List.length_cons,Nat.add_comm l.length 1,
      at_weave _ _ (split_grade c) (expand_grade l),at_split,ih,Nat.add_comm 1 l.length,
      Nat.choose_succ_succ' _ 1,Nat.choose_one_right]
    simp only [OddDiagonalSpec.evaluate,pureWord,extend_single,List.map_cons,List.prod_cons]
    rw [show (l.length+l.length.choose 2)*m*n = 1*n*(l.length*m)+l.length.choose 2*m*n by ring,
      pow_add]
    ring

lemma eval_expand (f : Co X m (ZMod p)) (g : Co X n (ZMod p))
    {z : Tensor X} (hz : z ∈ piece X p r) :
    pair f g (expand X z) = (-1 : ZMod p)^(p.choose 2*m*n) * evaluate (cup (mult p) rfl f g) z := by
  refine piece_induction hz (P := fun z => pair f g (expand X z) =
    (-1 : ZMod p)^(p.choose 2*m*n) * evaluate (cup (mult p) rfl f g) z)
    (by simp) ?_ (fun _ _ h k => by simp [h,k,mul_add])
    (fun _ _ h => by rw [map_zsmul,map_zsmul,h,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]; ring)
  intro l hl _
  rw [expand_pure]
  simpa only [hl,atBlocks,pair] using at_expand f g l

def applySplit : Module.End ℤ Family.{w} where
  toFun x n := expand _ (x n)
  map_add' := by intros; funext n; simp
  map_smul' := by intros; funext n; simp

lemma expand_diff (r : ℕ) (x : Family.{w}) :
    diff r (applySplit x) = applySplit (diff r x) := by
  funext k
  cases k with
  | zero => exact expand_d _
  | succ k =>
    change dT _ (expand _ (x (k+1))) -
      (-1:ℤ)^r • cofaces k (expand _ (x k)) = expand _ (diff r x (k+1))
    simp only [diff,expand_d,cofaces,LinearMap.sum_apply,LinearMap.smul_apply,map_sub,
      map_zsmul,map_sum,push_expand]

lemma expand_step (j : ℕ) {x : Tensor X} (hx : x ∈ piece X p r) :
    expand X (step p j (t X) x) = step p j (shift p X) (expand X x) := by
  unfold step
  split
  · simp [expand_t hx]
  simp only [LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  clear hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,expand_t (rot_grade i hx),ih]

def splitSystem (D : Diagonal.{w} p) : System.{w} p where
  terms j := applySplit (D.D j)
  grade j l := expand_piece (D.graded j l)
  closed := by rw [expand_diff,D.chain,map_zero]
  higher j := by
    rw [expand_diff,D.higher]
    funext l
    rw [sim_step]
    exact expand_step _ (D.graded j l)

lemma expand_vertex (q : ℕ) : expand _ (vertex.{w} q) = cat _ (vertex q) (vertex q) := by
  let c : Cell (Model.{w} 0) := ⟨0,ULift.up (𝟙 _)⟩
  let L := fun q => List.replicate q c
  change expand _ (pureWord (L q)) = cat _ (pureWord (L q)) (pureWord (L q))
  rw [expand_pure,cat_pure]
  induction q with
  | zero => rfl
  | succ q ih =>
    have hc : splitCell c = pureWord ([c]++[c]) := aw_zero 1 c.2
    have hq : (L q).length = q := List.length_replicate
    rw [show L (q+1) = c :: L q from List.replicate_succ,expandWord,hc,ih,hq,
      weave_pure [c] [c] (L q) (L q) (show [c].length = 1 by rfl) hq]
    simp [c]

lemma split_readout (D : Diagonal.{w} p) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    (i : ℕ) (hi : 2*i ≤ m+n) :
    readout (splitSystem D) a b ((m+n-2*i)*(p-1)) (deg p i (m+n)) =
      (-1 : ZMod p)^(p.choose 2*m*n) • unscaled D i (cup (mult p) rfl a b) := by
  apply on_basis
  intro z
  rw [readout,unscaled,ite_eq_left hi,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,realize,realize,extend_single,extend_single]
  let f : Model (deg p i (m+n)) ⟶ X := z.down
  change pair a b (push f (expand _ (D.D _ _))) = _
  rw [push_expand]
  exact eval_expand _ _ (push_piece _ (D.graded _ _))

lemma scale_difference {S : Set (Set X)} {x y : Co X n (ZMod p)} (k : ℕ)
    (h : ExactOn S ((-1 : ZMod p)^k • x - y)) :
    ExactOn S (x - (-1 : ZMod p)^k • y) := by
  let u := (-1 : ZMod p)^k
  have e : u*u = 1 := by unfold u; rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  have scale (z : Co X n (ZMod p)) (hz : ExactOn S z) : ExactOn S (u • z) := by
    refine ⟨fun h0 => by rw [hz.1 h0,smul_zero],fun j hj => ?_⟩
    subst n
    obtain ⟨b,hb,he⟩ := hz.2 j rfl
    refine ⟨u • b,fun U hU => ?_,?_⟩
    · have hh := hb U hU
      unfold pull at *
      rw [LinearMap.smul_comp,hh,smul_zero]
    change d b = z at he
    change d (u • b) = u • z
    rw [← he]
    exact LinearMap.smul_comp _ _ _
  have hh := scale _ h
  change ExactOn S (u • (u • x - y)) at hh
  rw [smul_sub,smul_smul,e,one_smul] at hh
  exact hh

end Blocks

theorem fullProduct (p : ℕ) (hp : p.Prime) (ho : Odd p) (D : Diagonal.{w} p) : FullLaw D := by
  intro X U V i m n a b hi ha hb ua vb
  have h0 : (Blocks.splitSystem D).terms 0 0 = (Blocks.productSystem D).terms 0 0 := by
    rw [Blocks.product_vertex hp.pos D]
    change Blocks.expand _ (D.D 0 0) = _
    rw [Blocks.vertex_D hp.pos D,Blocks.expand_vertex]
  have e := Blocks.compare hp.pos ho _ _ h0 U V a b ha hb ua vb
    ((m+n-2*i)*(p-1)) (deg p i (m+n))
  rw [Blocks.split_readout D a b i hi] at e
  have h : Blocks.readout (Blocks.productSystem D) a b ((m+n-2*i)*(p-1)) (deg p i (m+n)) =
      fullTerms D i a b := Blocks.eval_total ho D a b i
  rw [h] at e
  exact Blocks.scale_difference _ e
end IndexGeometry.TOP05.OddCartan
