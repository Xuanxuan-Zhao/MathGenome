import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerDiagonal
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Bockstein

noncomputable section
open CategoryTheory
open P202Specs.RelativeSingularChains (Pair inclusion projection relativeMap)
open P202Specs.SingularChains
universe w
namespace IndexGeometry.TOP05.OddEvaluation
open ProductSpec OddPowerSpec OddEvaluationSpec OddDiagonalSpec OddDiagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
lemma nu_add (p n r : ℕ) :
    nu p (n+r) = (-1 : ZMod p)^(n*r*((p-1)/2)) * nu p n * nu p r := by
  have h : (n+r).choose 2 = n.choose 2 + r.choose 2 + n*r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ' _ 1, Nat.choose_succ_succ' r 1,
        Nat.choose_one_right, Nat.choose_one_right, ih]
      ring
  unfold nu
  rw [h, add_mul, add_mul, pow_add, pow_add, pow_add]
  ring

lemma nu_two (p : ℕ) [Fact p.Prime] (hp : Odd p) : nu p 2 = -1 := by
  unfold nu
  rw [Nat.choose_self, one_mul, ← ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq hp,
    ZMod.wilsons_lemma]

lemma nu_even (p : ℕ) [Fact p.Prime] (hp : Odd p) (i : ℕ) :
    nu p (2*i) = (-1 : ZMod p)^i := by
  induction i with
  | zero => simp [nu]
  | succ i ih =>
    rw [Nat.mul_succ, nu_add, ih, nu_two p hp, pow_succ,
      show 2*i*2*((p-1)/2) = 2*(i*2*((p-1)/2)) by ring, pow_mul, neg_one_sq, one_pow, one_mul]

lemma top_scalar (p : ℕ) [Fact p.Prime] (hp : Odd p) (i : ℕ) :
    (-1 : ZMod p)^i * nu p (2*i) = 1 := by
  rw [nu_even p hp, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- The Koszul sign for regrouping p copies of a product cancels the
cross term in the normalization, also when both degrees are odd. -/
lemma cartan_scalar (p : ℕ) (hp : Odd p) (n r i j : ℕ) :
    (-1 : ZMod p)^(i+j) * nu p (n+r) * (-1)^(p.choose 2*n*r) =
      ((-1 : ZMod p)^i * nu p n) * ((-1)^j * nu p r) := by
  have e : p.choose 2*n*r = ((p-1)/2*n*r) + 2*(((p-1)/2)^2*n*r) := by
    obtain ⟨a,rfl⟩ := hp
    rw [Nat.choose_two_right, Nat.add_sub_cancel, show 2*a/2=a by omega,
      show (2*a+1)*(2*a)/2 = (2*a+1)*a by rw [← mul_assoc, mul_comm _ 2,
        mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]]
    ring
  rw [e, pow_add _ (_*n*r), pow_mul _ 2, neg_one_sq, one_pow, mul_one,
    nu_add, pow_add, show (p-1)/2*n*r = n*r*((p-1)/2) by ring]
  have hs : ((-1 : ZMod p)^(n*r*((p-1)/2)))^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination ((-1 : ZMod p)^i * (-1)^j * nu p n * nu p r) * hs
namespace Binary
variable {p : ℕ} [Fact p.Prime]
abbrev Word (p : ℕ) := ZMod p → Bool

def rotate (p : ℕ) : Word p ≃ Word p where
  toFun w i := w (i+1)
  invFun w i := w (i-1)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

def count (w : Word p) : ZMod p := ∑ i, if w i then 1 else 0
def moment (w : Word p) : ZMod p := ∑ i, if w i then i else 0
def weight (w : Word p) : ZMod p := moment w / count w

lemma count_ne_zero (w : Word p) (h₀ : w ≠ fun _ => false) (h₁ : w ≠ fun _ => true) :
    count w ≠ 0 := by
  let S := Finset.univ.filter fun i => w i = true
  have pos : 0 < S.card := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h₀
    exact Finset.card_pos.mpr ⟨i, by simpa [S] using hi⟩
  have lt : S.card < p := by
    apply lt_of_lt_of_eq _ (ZMod.card p)
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _,fun h => h₁ ?_⟩
    funext i
    exact (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
  have hc : count w = ↑S.card := by
    simp [count,S]
  rw [hc, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt pos lt

lemma weight_rot (w : Word p) (h₀ : w ≠ fun _ => false) (h₁ : w ≠ fun _ => true) :
    weight ((rotate p) w) = weight w - 1 := by
  have hc : count ((rotate p) w) = count w :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => if w i then (1 : ZMod p) else 0)
  have hm : moment ((rotate p) w) = moment w - count w := by
    unfold moment count
    rw [← Finset.sum_sub_distrib, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
      (fun i => (if w i then i else 0) - (if w i then 1 else 0))]
    apply Finset.sum_congr rfl
    intro i _
    simp only [rotate,Equiv.coe_fn_mk,Equiv.coe_addRight]
    by_cases e : w (i+1) = true <;> simp [e]
  unfold weight
  rw [hc,hm,sub_div,div_self (count_ne_zero w h₀ h₁)]

variable {V : Type*} [AddCommGroup V]

/-- A weighted sum makes the mixed part of the expansion a cyclic
difference. The weight is the mean position of the true entries mod p. -/
lemma mixed (t : Module.End ℤ V) (f : Word p → V →ₗ[ℤ] ZMod p)
    (x : V) (hf : ∀ w, f w (t x) = f (rotate p w) x) :
    (∑ w, weight w * f w (t x - x)) =
      (∑ w, f w x) - f (fun _ => false) x - f (fun _ => true) x := by
  simp only [map_sub,hf,mul_sub,Finset.sum_sub_distrib]
  rw [← (rotate p).sum_comp (fun w => weight w * f w x),
    ← (rotate p).sum_comp (fun w => f w x)]
  have he (b : Bool) : f (fun _ => b) x =
      ∑ w : Word p, if w = (fun _ => b) then f (rotate p w) x else 0 := by simp; rfl
  rw [he false,he true,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have hn : (fun _ : ZMod p => false) ≠ (fun _ => true) := by
    intro h
    exact Bool.false_ne_true (congrFun h 0)
  by_cases ha : w = fun _ => false
  · subst w
    simp [hn,show rotate p (fun _ => false) = (fun _ => false) from rfl]
  by_cases hb : w = fun _ => true
  · subst w
    simp [hn.symm,show rotate p (fun _ => true) = (fun _ => true) from rfl]
  rw [ite_eq_right ha,ite_eq_right hb,weight_rot _ ha hb]
  ring
end Binary

theorem scalars : OddEvaluationSpec.scalars := by
  intro p hp ho
  let _ := Fact.mk hp
  constructor
  · intro i
    rw [scalar, pow_add, pow_mul _ 2, neg_one_sq, one_pow, mul_one, top_scalar p ho]
  intro i j n r
  unfold scalar
  rw [show i+j+(n+r) = (i+n)+(j+r) by omega]
  exact cartan_scalar p ho _ _ _ _

variable {X Y : TopCat.{w}} {p n m r : ℕ}
abbrev Inputs (X : TopCat.{w}) (p n : ℕ) := ℕ → Co X n (ZMod p)
def entry (u : Inputs X p n) (j : ℕ) : Word X → ZMod p
  | [] => 1
  | a::l => evalCell (u j) a * entry u (j+1) l

def pairing (u : Inputs X p n) (j : ℕ) : Tensor X →ₗ[ℤ] ZMod p := extend (entry u j)

@[simp] lemma pair_pure (u : Inputs X p n) (j : ℕ) (l : Word X) :
    pairing u j (pureWord l) = entry u j l := extend_single _ _

lemma pair_const (a : Co X n (ZMod p)) (j : ℕ) :
    pairing (fun _ => a) j = evaluate a := by
  apply on_basis
  intro l
  simp only [pairing,evaluate,extend_single]
  induction l generalizing j with
  | nil => rfl
  | cons c l ih => simp [entry,ih]

lemma pair_prepend (u : Inputs X p n) (j : ℕ) (a : Cell X) (v : Tensor X) :
    pairing u j (prepend a v) = evalCell (u j) a * pairing u (j+1) v := by
  suffices h : (pairing u j).comp (prepend a) =
      evalCell (u j) a • pairing u (j+1) from DFunLike.congr_fun h v
  apply on_basis
  intro l
  simp [prepend,pairing,entry]

lemma pair_d (u : Inputs X p n) (hu : ∀ j, d (u j) = 0) (j : ℕ) (v : Tensor X) :
    pairing u j (dT X v) = 0 := by
  suffices h : (pairing u j).comp (dT X) = 0 from DFunLike.congr_fun h v
  apply on_basis
  intro l
  simp only [LinearMap.comp_apply,dT,extend_single,LinearMap.zero_apply]
  induction l generalizing j with
  | nil => simp [boundaryWord]
  | cons a l ih =>
    rw [boundaryWord,map_add,map_zsmul,pair_prepend,ih,mul_zero,smul_zero,add_zero]
    obtain ⟨_|k,s⟩ := a
    · simp [firstD]
    rw [firstD]
    let f := extend (fun z : Simplex X k => pureWord (⟨k,z⟩::l))
    by_cases e : k = n
    · subst k
      have h : (pairing u j).comp f = entry u (j+1) l • u j := by
        apply on_basis
        intro z
        simp [f,entry,evalCell,mul_comm]
      change ((pairing u j).comp f) _ = _
      rw [h,LinearMap.smul_apply,show u j (boundary ℤ ℤ X n (Finsupp.single s 1)) = 0 from
        DFunLike.congr_fun (hu j) _,smul_zero]
    · have h : (pairing u j).comp f = 0 := by
        apply on_basis
        intro z
        simp [f,entry,evalCell,e]
      exact DFunLike.congr_fun h _

lemma entry_degree (u : Inputs X p n) (j : ℕ) (l : Word X)
    (h : entry u j l ≠ 0) : degree l = l.length*n := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    rw [entry] at h
    have e : a.1 = n := by
      by_contra hn
      simp [evalCell,hn] at h
    rw [degree_cons,e,ih (j+1) (right_ne_zero_of_mul h),List.length_cons,Nat.succ_mul,add_comm]

lemma entry_append (u : Inputs X p n) (j : ℕ) (l : Word X) (c : Cell X) :
    entry u j (l++[c]) = entry u j l * evalCell (u (j+l.length)) c := by
  induction l generalizing j with
  | nil => simp [entry]
  | cons a l ih =>
    simp only [List.cons_append,entry,ih,List.length_cons,mul_assoc]
    rw [show j+1+l.length = j+(l.length+1) by omega]

lemma pair_rotate (ho : Odd p) (u v : Inputs X p n)
    (h : ∀ j, v (j+1) = u j) (e : v 0 = u (p-1))
    {z : Tensor X} (hz : z ∈ piece X p m) : pairing u 0 (t X z) = pairing v 0 z := by
  refine piece_induction hz (P := fun x => pairing u 0 (t X x) = pairing v 0 x)
    (by simp) ?_ (fun a b ha hb => by simp [ha,hb]) (fun r a ha => by simp [ha])
  intro l hl hd
  cases l with
  | nil => simp at hl; obtain ⟨k,hk⟩ := ho; omega
  | cons a l =>
    have hv (s : Word X) (j : ℕ) : entry v (j+1) s = entry u j s := by
      induction s generalizing j with
      | nil => rfl
      | cons c s ih => rw [entry,entry,h,ih]
    rw [t_cons,snoc_pure,map_zsmul,pair_pure,pair_pure,entry,entry_append,hv,e,zero_add,
      show p-1 = l.length by simp at hl; omega]
    by_cases he : entry u 0 l = 0
    · simp [he]
    obtain ⟨k,hk⟩ := ho
    rw [entry_degree u 0 l he,show l.length = 2*k by simp at hl; omega,
      show a.1*(2*k*n) = 2*(a.1*k*n) by ring,pow_mul,neg_one_sq,one_pow,one_smul,mul_comm]

lemma eval_step (ho : Odd p) (a : Co X n (ZMod p)) (j : ℕ)
    {z : Tensor X} (hz : z ∈ piece X p m) : evaluate a (step p j (t X) z) = 0 := by
  have h {x : Tensor X} (hx : x ∈ piece X p m) : evaluate a (t X x) = evaluate a x := by
    rw [← pair_const a 0]
    exact pair_rotate ho (fun _ => a) (fun _ => a) (fun _ => rfl) rfl hx
  unfold step
  split
  · simp [h hz]
  have e (k : ℕ) : evaluate a ((t X ^ k) z) = evaluate a z ∧
      (t X ^ k) z ∈ piece X p m := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,h ih.2]
      exact ⟨ih.1,rotate_piece ih.2⟩
  simp [LinearMap.sum_apply,fun k => (e k).1,nsmul_eq_mul]

lemma eval_d (a : Co X n (ZMod p)) (ha : d a = 0) (z : Tensor X) :
    evaluate a (dT X z) = 0 := by
  rw [← pair_const a 0]
  exact pair_d _ (fun _ => ha) _ _

lemma pair_push (u : Inputs Y p n) (j : ℕ) (f : X ⟶ Y) (v : Tensor X) :
    pairing u j (push f v) = pairing (fun i => pull f (u i)) j v := by
  suffices h : (pairing u j).comp (push f) = pairing (fun i => pull f (u i)) j from
    DFunLike.congr_fun h v
  apply on_basis
  intro l
  change pairing _ _ (push f (pureWord l)) = pairing _ _ (pureWord l)
  rw [push_pure,pair_pure,pair_pure]
  induction l generalizing j with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨k,s⟩ := c
    rw [List.map_cons,entry,entry,ih]
    by_cases e : k = n
    · subst k
      simp [evalCell,transport,RelativeLaws.pull_single]
    · simp [evalCell,transport,e]

lemma pair_zero (u : Inputs X p n) (j : ℕ) (hu : ∀ k, u k = 0)
    (hp : 0 < p) {v : Tensor X} (hv : v ∈ piece X p m) : pairing u j v = 0 := by
  refine piece_induction hv (P := fun x => pairing u j x = 0) (by simp) ?_
    (fun a b ha hb => by simp [ha,hb]) (fun r a ha => by simp [ha])
  intro l hl _
  cases l with
  | nil => simp at hl; omega
  | cons a l => simp [entry,hu,evalCell]

lemma pair_rel {Q : Pair.{w}} (u : Inputs Q.space p n)
    (hu : ∀ k, pull Q.inclusion (u k) = 0) (hp : 0 < p)
    {x : Family.{w}} (hx : homogeneous p r x) (m : ℕ) :
    pull Q.inclusion ((pairing u 0).comp (realize x Q.space m)) = 0 := by
  apply on_basis
  intro s
  rw [RelativeLaws.pull_single,LinearMap.comp_apply,realize,extend_single,
    OddDiagonal.naturality,pair_push]
  exact pair_zero _ _ hu hp (value_grade hx s)

lemma eval_diff (a : Co X n (ZMod p)) (ha : d a = 0) (x : Family.{w}) (r : ℕ)
    (s : Simplex X (m+1)) :
    evaluate a (value (diff r x) s) =
      -((-1 : ℤ)^r • evaluate a (realize x X m (boundary ℤ ℤ X m (gen s)))) := by
  rw [value_diff,map_sub,eval_d a ha,map_zsmul,zero_sub]; rfl

lemma eval_coeff (ho : Odd p) (a : Co X n (ZMod p)) {x : Family.{w}}
    (hx : homogeneous p r x) (j : ℕ) (s : Simplex X m) :
    evaluate a (value (coeff p j x) s) = 0 := by
  let f : Model m ⟶ X := s.down
  change evaluate a (push f (step p j (t _) (x m))) = 0
  rw [OddDiagonal.Cyclic.step_map _ _ _ (t X) _ (push_t f)]
  exact eval_step ho a j (value_grade hx s)

lemma eval_closed (ho : Odd p) (A : Diagonal.{w} p) (a : Co X n (ZMod p))
    (ha : d a = 0) (r m : ℕ) : d ((evaluate a).comp (realize (A.D r) X m)) = 0 := by
  apply on_basis
  intro s
  have h := eval_diff a ha (A.D r) r s
  have hz : evaluate a (value (diff r (A.D r)) s) = 0 := by
    cases r with
    | zero => rw [A.chain]; simp [value]
    | succ r => rw [A.higher]; exact eval_coeff ho a (A.graded _) _ _
  rw [hz,eq_comm,neg_eq_zero] at h
  have e := congrArg (fun z : ZMod p => (-1 : ℤ)^r • z) h
  simp only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_zero] at e
  exact e

theorem comparison : OddEvaluationSpec.comparison.{w} := by
  intro p hp ho A B Q n r m b
  let a := rVal Q (ZMod p) n b
  obtain ⟨H,hg,h₀,hs⟩ := OddDiagonal.comparison p hp ho A B
  refine ⟨(-1 : ℤ)^r • (evaluate a).comp (realize (H r) Q.space m),?_,?_⟩
  · have h := pair_rel (Q := Q) (fun _ => a) (fun _ => RelativeLaws.vanishing Q b)
      hp.pos (hg r) m
    rw [pair_const] at h
    unfold pull at *
    rw [LinearMap.smul_comp,h,smul_zero]
  apply on_basis
  intro s
  have h := eval_diff a (RelativeLaws.closed Q b) (H r) (r+1) s
  rw [pow_succ',neg_mul,one_mul,neg_smul,neg_neg] at h
  change (-1 : ℤ)^r • evaluate a (realize (H r) Q.space m (boundary ℤ ℤ Q.space m (gen s))) = _
  rw [← h]
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,realize,extend_single]
  cases r with
  | zero => rw [h₀]; simp [value,a]
  | succ r =>
    rw [hs]
    have e := eval_coeff ho a (hg r) r s
    simp only [value,Pi.sub_apply,map_sub] at e ⊢
    rw [e,sub_zero]

/-- At vertices the comparison is equality, since the source has no negative chains. -/
lemma comparison_zero (hp : p.Prime) (ho : Odd p) (A B : Diagonal.{w} p)
    (a : Co X n (ZMod p)) (ha : d a = 0) (r : ℕ) :
    (evaluate a).comp (realize (A.D r) X 0) = (evaluate a).comp (realize (B.D r) X 0) := by
  cases r with
  | zero => rw [A.initial,B.initial]
  | succ r =>
    obtain ⟨H,hg,_,hs⟩ := OddDiagonal.comparison p hp ho A B
    apply on_basis
    intro s
    let f : Model 0 ⟶ X := s.down
    have h : evaluate a (value (diff (r+2) (H (r+1))) s) = 0 :=
      (congrArg (evaluate a) (push_d f (H (r+1) 0))).trans (eval_d a ha _)
    rw [hs] at h
    have e := eval_coeff ho a (hg r) r s
    simp only [value,Pi.sub_apply,map_sub] at h e
    rw [e,sub_zero,sub_eq_zero] at h
    simp only [LinearMap.comp_apply,realize,extend_single]
    exact h

lemma entry_prod (u : Inputs X p n) (j : ℕ) (l : Word X) :
    entry u j l = ∏ i : Fin l.length, evalCell (u (j+i.val)) (l.get i) := by
  induction l generalizing j with
  | nil => simp [entry]
  | cons a l ih =>
    rw [entry,ih]
    erw [Fin.prod_univ_succ (n := l.length)]
    simp only [Fin.val_zero,add_zero,List.get_cons_zero,Fin.val_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show j+1+i.val = j+(i.val+1) by omega]
    rfl

section
variable [Fact p.Prime]
/-- Negated indices turn the left rotation of cells into the shift used by Binary.mixed. -/
def slots (a b : Co X n (ZMod p)) (w : Binary.Word p) : Inputs X p n :=
  fun j => if w (-↑j) then b else a

def indices (l : Word X) (hl : l.length = p) : Fin l.length ≃ ZMod p where
  toFun i := -↑i.val
  invFun i := ⟨(-i).val,by rw [hl]; exact ZMod.val_lt _⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast_of_lt (show i.val < p by rw [← hl]; exact i.isLt)])
  right_inv i := by simp

lemma expansion (a b : Co X n (ZMod p)) {z : Tensor X} (hz : z ∈ piece X p m) :
    (∑ w, pairing (slots a b w) 0 z) = evaluate (a+b) z := by
  rw [← pair_const (a+b) 0]
  refine piece_induction hz (P := fun v =>
    (∑ w, pairing (slots a b w) 0 v) = pairing (fun _ => a+b) 0 v)
    (by simp) ?_ (fun v w hv hw => by simp [Finset.sum_add_distrib,hv,hw])
    (fun r v hv => by simp only [map_zsmul,← Finset.smul_sum,hv])
  intro l hl _
  simp only [pair_pure,entry_prod,zero_add]
  let e := indices l hl
  let g (i : ZMod p) (c : Bool) := evalCell (if c then b else a) (l.get (e.symm i))
  have h (w : Binary.Word p) :
      (∏ i : Fin l.length, evalCell (slots a b w i.val) (l.get i)) =
        ∏ i : ZMod p, g i (w i) := by
    rw [← e.prod_comp (fun i => g i (w i))]
    simp only [g,Equiv.symm_apply_apply]
    rfl
  simp only [h]
  rw [← Fintype.prod_sum g,← e.prod_comp (fun i => ∑ c, g i c)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [g,Equiv.symm_apply_apply,Fintype.sum_bool]
  simp [evalCell,add_comm]; split <;> simp

def mixedPair (a b : Co X n (ZMod p)) : Tensor X →ₗ[ℤ] ZMod p :=
  ∑ w, Binary.weight w • pairing (slots a b w) 0

lemma mixed_step (ho : Odd p) (a b : Co X n (ZMod p)) (hr : r % 2 = 0)
    {z : Tensor X} (hz : z ∈ piece X p m) :
    mixedPair a b (step p r (t X) z) =
      evaluate (a+b) z - evaluate a z - evaluate b z := by
  have rot (w : Binary.Word p) :
      pairing (slots a b w) 0 (t X z) = pairing (slots a b (Binary.rotate p w)) 0 z := by
    apply pair_rotate ho _ _ _ _ hz
    · intro j
      simp [slots,Binary.rotate]
    · have hp : 1 ≤ p := (Fact.out : p.Prime).pos
      simp [slots,Binary.rotate,Nat.cast_sub hp]
  have h := Binary.mixed (t X) (fun w => pairing (slots a b w) 0) z rot
  rw [expansion a b hz,show slots a b (fun _ => false) = (fun _ => a) by funext; simp [slots],
    show slots a b (fun _ => true) = (fun _ => b) by funext; simp [slots],
    pair_const,pair_const] at h
  simpa only [mixedPair,step,ite_eq_left hr,LinearMap.sub_apply,Module.End.one_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using h

lemma mixed_d (a b : Co X n (ZMod p)) (ha : d a = 0) (hb : d b = 0) (v : Tensor X) :
    mixedPair a b (dT X v) = 0 := by
  simp only [mixedPair,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro w _
  rw [pair_d _ (fun j => by unfold slots; split <;> assumption),smul_zero]
end

variable {Q R : Pair.{w}}
abbrev Z (Q : Pair.{w}) (p n : ℕ) := (RC Q (ZMod p)).cycles (n : ℤ)

lemma make_cycle (a : Co Q.space n (ZMod p)) (h : pull Q.inclusion a = 0) (ha : d a = 0) :
    ∃ b : Z Q p n, rVal Q _ n b = a := by
  obtain ⟨hs,hx⟩ := RelativeLaws.coordinates Q n
  have hk : (relCoord Q n).ker ≤ a.ker := by
    intro x he
    obtain ⟨y,rfl⟩ := (hx x).mp he
    exact DFunLike.congr_fun h y
  let c := (relCoord Q n).liftOfSurjective hs ⟨a,hk⟩
  have hc : c.comp (relCoord Q n) = a :=
    LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hs hk
  have hd : c.comp ((Chains.integralChains Q).d ((n+1 : ℕ) : ℤ) (n : ℤ)).hom = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (RelativeLaws.coordinates Q (n+1)).1 x
    change c ((Chains.integralChains Q).d _ _ (relCoord Q (n+1) y)) = 0
    rw [RelativeLaws.coordinate_d]
    rw [← hc] at ha
    exact DFunLike.congr_fun ha y
  rw [Nat.cast_add,Nat.cast_one] at hd
  obtain ⟨b,hb⟩ := Bockstein.makeZ (K := Chains.integralChains Q) (j := (n : ℤ)) c hd
  exact ⟨b,(congrArg (fun f => LinearMap.comp f (relCoord Q n)) hb).trans hc⟩

lemma val_inj : Function.Injective (rVal Q (ZMod p) n) := by
  intro a b h
  apply (ModuleCat.mono_iff_injective ((RC Q (ZMod p)).iCycles (n : ℤ))).mp inferInstance
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (RelativeLaws.coordinates Q n).1 x
  exact DFunLike.congr_fun h y

lemma formula_pull (D : Diagonal.{w} p) (i : ℕ) (f : X ⟶ Y) (a : Co Y n (ZMod p)) :
    pull f (formula D i a) = formula D i (pull f a) := by
  apply on_basis
  intro s
  rw [RelativeLaws.pull_single]
  unfold formula
  split
  · simp only [LinearMap.smul_apply,LinearMap.comp_apply,realize,extend_single]
    rw [OddDiagonal.naturality,← pair_const a 0,pair_push,pair_const]
  · rfl

section
variable (hp : Nat.Prime p) (ho : Odd p) (D : Diagonal.{w} p)
include hp ho in
lemma formula_rep (i : ℕ) (a : Z Q p n) :
    ∃ b : Z Q p (deg p i n), rVal Q _ _ b = formula D i (rVal Q _ n a) := by
  apply make_cycle
  · unfold formula
    split
    · have h := pair_rel (Q := Q) (fun _ => rVal Q _ n a)
        (fun _ => RelativeLaws.vanishing Q a) hp.pos (D.graded ((n-2*i)*(p-1))) (deg p i n)
      rw [pair_const] at h
      unfold pull at *
      rw [LinearMap.smul_comp,h,smul_zero]
    · rfl
  · unfold formula
    split
    · have h := eval_closed ho D _ (RelativeLaws.closed Q a) ((n-2*i)*(p-1)) (deg p i n)
      unfold d at *
      rw [LinearMap.smul_comp,h,smul_zero]
    · rfl

def op (i : ℕ) (a : Z Q p n) := rClass Q (ZMod p) (deg p i n)
  (formula_rep hp ho D i a).choose

include hp ho in
lemma op_eq (i : ℕ) (a : Z Q p n) (b : Z Q p (deg p i n))
    (hb : rVal Q _ _ b = formula D i (rVal Q _ n a)) :
    op hp ho D i a = rClass Q _ _ b := by
  unfold op
  rw [val_inj ((formula_rep hp ho D i a).choose_spec.trans hb.symm)]

include hp ho in
lemma op_pull (f : Q ⟶ R) (i : ℕ) (a : Z R p n) (b : Z Q p n)
    (h : pull f.map (rVal R _ n a) = rVal Q _ n b) :
    hPull f (ZMod p) _ (op hp ho D i a) = op hp ho D i b := by
  unfold op
  rw [RelativeLaws.rClass_pull]
  apply congrArg
  apply val_inj
  rw [RelativeLaws.rVal_pull,(formula_rep hp ho D i a).choose_spec,formula_pull,h,
    (formula_rep hp ho D i b).choose_spec]
end

def cyl (Q : Pair.{w}) : Pair.{w} :=
  ⟨TopCat.of (unitInterval × Q.space),Prod.snd ⁻¹' Q.subspace⟩

def pr (Q : Pair.{w}) : (cyl Q).space ⟶ Q.space :=
  TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

def edge (Q : Pair.{w}) (t : unitInterval) : Q ⟶ cyl Q :=
  ⟨TopCat.ofHom ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩,fun _ h => h⟩

/-- Extend a primitive to the cylinder by testing the time coordinate at one fixed
point of the model simplex. Only the two restrictions of this cochain are prescribed. -/
lemma extend_end (a : Co Q.space n (ZMod p)) (ha : pull Q.inclusion a = 0) :
    ∃ c : Co (cyl Q).space n (ZMod p), pull (cyl Q).inclusion c = 0 ∧
      pull (edge Q 0).map c = 0 ∧ pull (edge Q 1).map c = a := by
  classical
  let _ : ContractibleSpace (Model.{w} n) := P202.CupProduct.DiagonalModels.model_contractible n
  let x : Model.{w} n := Classical.choice inferInstance
  let test (s : Simplex (cyl Q).space n) := (show unitInterval × Q.space from (show Model n ⟶ (cyl Q).space from s.down) x).1
  have hr : pull (cyl Q).inclusion (pull (pr Q) a) = 0 :=
    RelativeLaws.restrict_pull (pr Q) Q.subspace a ha
  refine ⟨extend (fun s => if test s = 1 then pull (pr Q) a (gen s) else 0),?_,?_,?_⟩
  · apply on_basis
    intro s
    rw [RelativeLaws.pull_single,extend_single]
    split
    · exact (RelativeLaws.pull_single _ _ s).symm.trans (DFunLike.congr_fun hr _)
    · rfl
  · apply on_basis
    intro s
    rw [RelativeLaws.pull_single,extend_single,ite_eq_right (by exact zero_ne_one)]
    rfl
  · apply on_basis
    intro s
    rw [RelativeLaws.pull_single,extend_single,ite_eq_left (by rfl)]
    unfold gen
    rw [RelativeLaws.pull_single]
    rfl

lemma cylinder (a b : Z Q p (n+1)) (h : rClass Q _ _ a = rClass Q _ _ b) :
    ∃ c : Z (cyl Q) p (n+1),
      pull (edge Q 0).map (rVal _ _ _ c) = rVal Q _ _ a ∧
      pull (edge Q 1).map (rVal _ _ _ c) = rVal Q _ _ b := by
  obtain ⟨u,hu,hd⟩ := OrdinaryProducts.zero_primitive Q (n := n) (b-a)
    (by rw [map_sub,h,sub_self])
  obtain ⟨v,hv,h₀,h₁⟩ := extend_end (Q := Q) u hu
  have dv : d (d v) = 0 := by
    apply LinearMap.ext
    intro z
    exact (congrArg v (RelativeLaws.der_der _ n z)).trans (map_zero v)
  have dr := OrdinaryProducts.pull_closed (pr Q) _ (RelativeLaws.closed Q a)
  have hr : pull (cyl Q).inclusion (pull (pr Q) (rVal Q _ _ a)) = 0 :=
    RelativeLaws.restrict_pull (pr Q) Q.subspace _ (RelativeLaws.vanishing Q a)
  obtain ⟨c,hc⟩ := make_cycle (Q := cyl Q) (pull (pr Q) (rVal Q _ _ a) + d v)
    (by rw [show pull (cyl Q).inclusion (_ + d v) =
          pull (cyl Q).inclusion (pull (pr Q) (rVal Q _ _ a)) + pull (cyl Q).inclusion (d v) from
          LinearMap.add_comp _ _ _,hr,← RelativeLaws.d_pull,hv,zero_add]; rfl)
    (by unfold d at *; rw [LinearMap.add_comp,dr,dv,add_zero])
  have he (t : unitInterval) :
      pull (edge Q t).map (rVal _ _ _ c) = rVal Q _ _ a + d (pull (edge Q t).map v) := by
    rw [hc,RelativeLaws.d_pull]
    change pull _ (pull (pr Q) (rVal Q _ _ a)) + pull _ (d v) = _
    rw [RelativeLaws.pull_comp]
    exact congrArg (fun z => z + pull (edge Q t).map (d v)) (OrdinaryProducts.pull_id _)
  refine ⟨c,?_,?_⟩
  · rw [he,h₀,show d (0 : Co Q.space n (ZMod p)) = 0 from rfl,add_zero]
  · rw [he,h₁,← hd,map_sub,add_sub_cancel]

lemma independent (hp : Nat.Prime p) (ho : Odd p) (D : Diagonal.{w} p) (i : ℕ)
    (a b : Z Q p n) (h : rClass Q _ _ a = rClass Q _ _ b) :
    op hp ho D i a = op hp ho D i b := by
  cases n with
  | zero =>
    have e := OrdinaryProducts.zero_rep Q (a-b) (by rw [map_sub,h,sub_self])
    rw [sub_eq_zero.mp e]
  | succ n =>
    obtain ⟨c,h₀,h₁⟩ := cylinder a b h
    have hh : P202Specs.PrismHomotopy.PairHomotopy (edge Q 0) (edge Q 1) :=
      ⟨⟨⟨id,continuous_id⟩,fun _ => rfl,fun _ => rfl⟩,fun _ x => x.property⟩
    rw [← op_pull hp ho D _ i c a h₀,← op_pull hp ho D _ i c b h₁]
    have he :=
      (((Ordinary.homotopy (ZMod p)).2 hh (deg p i (n+1))).2)
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) _

lemma eval_snoc (a : Co X n (ZMod p)) (c : Cell X) (z : Tensor X) :
    evaluate a (snoc c z) = evaluate a z * evalCell a c := by
  suffices h : (evaluate a).comp (snoc c) = evalCell a c • evaluate a by
    rw [mul_comm]; exact DFunLike.congr_fun h z
  apply on_basis
  intro l
  change evaluate a (snoc c (pureWord l)) = evalCell a c * evaluate a (pureWord l)
  rw [snoc_pure]
  simp [evaluate,pureWord,mul_comm]

def awCo (a : Co X n (ZMod p)) (k m : ℕ) := (evaluate a).comp (awIter X k m)

attribute [local instance 2000] P202Specs.AlexanderWhitney.instFintypeDiagonal

lemma awCo_succ (a : Co X n (ZMod p)) (k m : ℕ) :
    awCo a (k+1) (m+n) = cup (LinearMap.mul ℤ (ZMod p)) rfl (awCo a k m) a := by
  apply on_basis
  intro s
  unfold awCo
  rw [LinearMap.comp_apply,awIter,LinearMap.sum_apply,map_sum]
  rw [Finset.sum_eq_single_of_mem (⟨(m,n),rfl⟩ : Split (m+n)) (Finset.mem_univ _)]
  · rw [RelativeLaws.cup_single,RelativeLaws.cup_single,LinearMap.id_apply]
    change evaluate a (snoc ⟨n,_⟩ _) = _
    rw [eval_snoc]
    simp [evalCell]
    rfl
  · rintro ⟨⟨i,j⟩,h⟩ _ ne
    have e : j ≠ n := by
      intro hj
      apply ne
      exact Subtype.ext (Prod.ext (by dsimp at *; omega) hj)
    rw [RelativeLaws.cup_single,LinearMap.id_apply]
    change evaluate a (snoc ⟨j,_⟩ _) = 0
    rw [eval_snoc]
    simp [evalCell,e]

lemma regrade_cancel {i j : ℕ} (g : i=j) (f : j=i) (x : Coh p Q i) :
    regrade f (regrade g x) = x := by subst j; rfl

lemma awClass {c : Cups p Q} (h : IsCup c) (a : Z Q p n) (k : ℕ) :
    ∀ m (e : (k+1)*n=m), ∃ b : Z Q p m,
      rVal Q _ m b = awCo (rVal Q _ n a) k m ∧
      rClass Q _ m b = regrade e (iterateCup c (rClass Q _ n a) k) := by
  induction k with
  | zero =>
    intro m e
    have em : m = n := by simpa using e.symm
    subst em
    refine ⟨a,?_,?_⟩
    · apply on_basis
      intro s
      simp [awCo,awIter,evaluate,pureWord,evalCell]
    · rw [iterateCup]
      rw [regrade_cancel]
  | succ k ih =>
    intro m e
    have em : m = (k+1)*n+n := e.symm.trans (Nat.succ_mul (k+1) n)
    subst em
    obtain ⟨b,hb,eb⟩ := ih _ rfl
    obtain ⟨z,hz,ez⟩ := h _ n b a
    refine ⟨z,by rw [hz,hb,awCo_succ],?_⟩
    rw [ez,eb,iterateCup]
    have cancel {i j : ℕ} (g : i=j) (f : j=i) (x : Coh p Q i) :
        regrade f (regrade g x) = x := by subst j; rfl
    rw [cancel]; rfl

lemma top (hp : Nat.Prime p) (ho : Odd p) (D : Diagonal.{w} p)
    {c : Cups p Q} (h : IsCup c) (i : ℕ) (a : Z Q p (2*i)) :
    op hp ho D i a = regrade (by unfold deg; rw [Nat.succ_mul,Nat.mul_comm (p-1)]; ring)
      (iterateCup c (rClass Q _ _ a) (p-1)) := by
  obtain ⟨b,hb,eb⟩ := awClass h a (p-1) (deg p i (2*i))
    (by unfold deg; rw [Nat.succ_mul,Nat.mul_comm (p-1)]; ring)
  rw [← eb]
  apply op_eq
  rw [formula,ite_eq_left le_rfl,(scalars p hp ho).1 i,one_smul,Nat.sub_self,zero_mul,
    D.initial,realize_start]
  exact hb

section
variable [Fact p.Prime]
lemma mixed_rel (a b : Z Q p n) (D : Diagonal.{w} p) (r m : ℕ) :
    pull Q.inclusion ((mixedPair (rVal Q _ n a) (rVal Q _ n b)).comp
      (realize (D.D r) Q.space m)) = 0 := by
  unfold mixedPair pull
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.zero_apply,LinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro w _
  have h := pair_rel (Q := Q) (slots (rVal Q _ n a) (rVal Q _ n b) w)
    (fun j => by unfold slots; split <;> apply RelativeLaws.vanishing)
    (Fact.out : p.Prime).pos (D.graded r) m
  unfold pull at h
  rw [show pairing (slots _ _ w) 0 _ = 0 from DFunLike.congr_fun h z,smul_zero]

/-- The weighted mixed terms on the next diagonal give a relative primitive.
At degree zero the diagonal relation instead forces the difference to vanish strictly. -/
lemma add_aux (ho : Odd p) (D : Diagonal.{w} p) (hr : r % 2 = 0)
    (a b : Z Q p n) (u : ZMod p) (c : Z Q p m)
    (hc : rVal Q _ m c = u •
      ((evaluate (rVal Q _ n a + rVal Q _ n b) - evaluate (rVal Q _ n a) -
      evaluate (rVal Q _ n b)).comp (realize (D.D r) Q.space m))) :
    rClass Q _ m c = 0 := by
  let f := mixedPair (rVal Q _ n a) (rVal Q _ n b)
  have hf := mixed_d _ _ (RelativeLaws.closed Q a) (RelativeLaws.closed Q b)
  have e (s : Simplex Q.space m) : rVal Q _ m c (gen s) =
      u * f (step p r (t Q.space) (value (D.D r) s)) := by
    unfold f
    rw [mixed_step ho _ _ hr (value_grade (D.graded r) s),hc]
    simp only [gen,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,realize,extend_single,
      LinearMap.sub_apply]
  cases m with
  | zero =>
    have h : c = 0 := by
      apply val_inj
      rw [map_zero]
      apply on_basis
      intro s
      exact (e s).trans (by rw [← value_higher_zero]; unfold f; rw [hf,mul_zero]; rfl)
    rw [h,map_zero]
  | succ m =>
    refine RelativeLaws.relative_primitive Q c (u • f.comp (realize (D.D (r+1)) Q.space m)) ?_ ?_
    · unfold pull f
      rw [LinearMap.smul_comp]
      exact (congrArg (fun z => u • z) (mixed_rel a b D (r+1) m)).trans (smul_zero _)
    apply on_basis
    intro s
    refine Eq.trans ?_ (e s).symm
    have h := (OddDiagonal.evaluation p Fact.out ho D Q.space m).2 r (gen s)
    have hs : (-1 : ℤ)^(r+1) = -1 := by
      obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hr
      rw [hk,pow_add,pow_mul,neg_one_sq,one_pow,one_mul,pow_one]
    rw [hs,neg_smul,one_smul,sub_neg_eq_add] at h
    have he := congrArg f h
    rw [map_add,show ∀ z, f (dT Q.space z) = 0 from hf,zero_add] at he
    simp only [gen,realize,extend_single] at he
    exact congrArg (u * ·) he
end

lemma op_add (hp : Nat.Prime p) (ho : Odd p) (D : Diagonal.{w} p) (i : ℕ)
    (a b : Z Q p n) : op hp ho D i (a+b) = op hp ho D i a + op hp ho D i b := by
  let _ := Fact.mk hp
  unfold op
  rw [← sub_eq_zero,sub_add_eq_sub_sub,← map_sub,← map_sub]
  have hr : ((n-2*i)*(p-1)) % 2 = 0 := by
    obtain ⟨k,hk⟩ := ho
    rw [Nat.mul_mod,show (p-1)%2 = 0 by omega,mul_zero,Nat.zero_mod]
  refine add_aux ho D hr a b (if 2*i ≤ n then scalar p i n else 0) _ ?_
  rw [map_sub,map_sub,(formula_rep hp ho D i (a+b)).choose_spec,
    (formula_rep hp ho D i a).choose_spec,(formula_rep hp ho D i b).choose_spec,map_add]
  simp only [formula,LinearMap.sub_comp,smul_sub]
  split <;> simp

section
variable (hp : Nat.Prime p) (ho : Odd p) (D : Diagonal.{w} p)

def act (i : ℕ) (x : Coh p Q n) : Coh p Q (deg p i n) :=
  op hp ho D i ((RelativeLaws.reps Q (ZMod p) n x).choose)

lemma act_rep (i : ℕ) (a : Z Q p n) :
    act hp ho D i (rClass Q _ n a) = op hp ho D i a :=
  independent hp ho D i _ a (RelativeLaws.reps Q (ZMod p) n _).choose_spec

lemma act_add (i : ℕ) (x y : Coh p Q n) :
    act hp ho D i (x+y) = act hp ho D i x + act hp ho D i y := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps Q (ZMod p) n x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps Q (ZMod p) n y
  rw [← map_add,act_rep,act_rep,act_rep,op_add]

def powers : Powers.{w} p := fun Q i n =>
  let g : Coh p Q n →+ Coh p Q (deg p i n) := AddMonoidHom.mk' _ (act_add hp ho D i)
  { toFun := g
    map_add' := g.map_add
    map_smul' := fun r x => by
      simpa only [Int.cast_id,RingHom.id_apply] using map_intCast_smul g ℤ ℤ r x }

lemma powers_rep (i : ℕ) (a : Z Q p n) :
    powers hp ho D Q i n (rClass Q _ n a) = op hp ho D i a := act_rep hp ho D i a
end

theorem construction : OddEvaluationSpec.construction.{w} := by
  intro p hp ho D
  refine ⟨powers hp ho D,?_,?_,?_,?_⟩
  · intro Q i n a
    exact ⟨_,(formula_rep hp ho D i a).choose_spec,(powers_rep hp ho D i a).symm⟩
  · intro Q R f i n x
    obtain ⟨a,rfl⟩ := RelativeLaws.reps R (ZMod p) n x
    rw [RelativeLaws.rClass_pull,powers_rep,powers_rep]
    exact (op_pull hp ho D f i a _ (RelativeLaws.rVal_pull f a).symm).symm
  · intro Q i n h
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := RelativeLaws.reps Q (ZMod p) n x
    rw [powers_rep,op_eq hp ho D i a 0 (by rw [map_zero,formula,ite_eq_right (not_le.mpr h)]),map_zero]
    rfl
  · intro Q c h i x
    obtain ⟨a,rfl⟩ := RelativeLaws.reps Q (ZMod p) (2*i) x
    rw [powers_rep]
    exact top hp ho D h i a

end IndexGeometry.TOP05.OddEvaluation
