import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KahlerLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.KahlerLift
open Spin SpinAction Matrix
open scoped Matrix
open private flipAt signAt signFlip signSquare coeff twice memFlip productEntry
  vol block volSucc from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction

variable {n : ℕ}

lemma blockDiagonal (k : Fin (n/2)) :
    block n k.val = diagonal (fun J : Word n => if k ∈ J then (-1 : ℂ) else 1) := by
  ext I J
  rw [block, Matrix.smul_apply, productEntry _ _ k k (by omega) (by omega),
    twice, diagonal_apply]
  by_cases e : I = J
  · subst I
    simp only [ite_true, coeff, show 2*k.val % 2 = 0 by omega,
      show (2*k.val+1)%2 ≠ 0 by omega, ite_false, signFlip, lt_irrefl,
      memFlip, smul_eq_mul]
    by_cases a : k ∈ J <;> simp [a] <;>
      ring_nf <;> simp [pow_two,signSquare]
  · simp [e]

lemma partialVolume (r : ℕ) (hr : r ≤ n/2) :
    vol n r = diagonal (fun J : Word n => (-1 : ℂ) ^ (J.filter (fun k => k.val < r)).card) := by
  induction r with
  | zero => simp [vol]
  | succ r ih =>
    let k : Fin (n/2) := ⟨r,by omega⟩
    rw [volSucc, ih (by omega), show block n r = _ from blockDiagonal (n := n) k,
      diagonal_mul_diagonal]
    congr 1
    funext J
    have hf : J.filter (fun l => l.val < r+1) =
        if k ∈ J then insert k (J.filter (fun l => l.val < r)) else
          J.filter (fun l => l.val < r) := by
      ext l
      by_cases b : l = k
      · subst l
        by_cases a : k ∈ J <;> simp [a,show k.val = r from rfl]
      · have d : l.val ≠ r := fun he => b (Fin.ext he)
        have t : l.val ≤ r ↔ l.val < r := by omega
        by_cases a : k ∈ J <;> simp [a,b,t]
    rw [hf]
    have hk : k ∉ J.filter (fun l => l.val < r) := by simp [k]
    by_cases a : k ∈ J <;> simp [a,Finset.card_insert_of_notMem hk,pow_succ]

theorem parity : Specs.IndexGeometry.GEO12.KahlerLift.parity := by
  intro n _
  change vol n (n/2) = _
  rw [partialVolume _ le_rfl]
  simp

def e (j : Fin (n/2)) : Fin n := ⟨2*j.val,by omega⟩
def f (j : Fin (n/2)) : Fin n := ⟨2*j.val+1,by omega⟩

lemma pairs (h : Even n) {D : Type} [AddCommMonoid D] (g : Fin n → D) :
    ∑ i, g i = ∑ j : Fin (n/2), (g (e j) + g (f j)) := by
  obtain ⟨m,hm⟩ := h
  let E : Fin (n/2) × Bool ≃ Fin n :=
    { toFun := fun (j,b) => if b then f j else e j
      invFun := fun i => (⟨i.val / 2,by omega⟩,decide (i.val % 2 = 1))
      left_inv := by
        rintro ⟨j,_|_⟩ <;> simp [e,f,Fin.ext_iff]; omega
      right_inv := by
        intro i
        simp [e,f]
        split <;> apply Fin.ext <;> simp <;> omega }
  rw [← E.sum_comp g,Fintype.sum_prod_type]
  simp [E,add_comm]

variable (h : Even n) (B : CM n)
@[simp] lemma ree (i j : Fin (n/2)) : realify h B (e i) (e j) = (B i j).re := by
  simp [realify,e]
@[simp] lemma rff (i j : Fin (n/2)) : realify h B (f i) (f j) = (B i j).re := by
  simp [realify,f,show ∀ a : ℕ, (2*a+1)/2 = a from fun a => by omega]
@[simp] lemma ref' (i j : Fin (n/2)) : realify h B (e i) (f j) = -(B i j).im := by
  simp [realify,e,f,show ∀ a : ℕ, (2*a+1)/2 = a from fun a => by omega]
@[simp] lemma rfe (i j : Fin (n/2)) : realify h B (f i) (e j) = (B i j).im := by
  simp [realify,e,f,show ∀ a : ℕ, (2*a+1)/2 = a from fun a => by omega]

lemma ge (i : Fin (n/2)) : generator n (e i) = paired n (2*i.val) := by
  simp [generator,e,show 2*i.val < 2*(n/2) by omega]
lemma gf (i : Fin (n/2)) : generator n (f i) = paired n (2*i.val+1) := by
  simp [generator,f,show 2*i.val+1 < 2*(n/2) by omega]

lemma col (j : Fin (n/2)) :
    vectorMatrix (fun i => realify h B i (e j)) -
      Complex.I • vectorMatrix (fun i => realify h B i (f j)) =
      (2 : ℂ) • wedgeColumn B j := by
  unfold vectorMatrix wedgeColumn
  rw [pairs h,pairs h (fun i => (↑(realify h B i (f j)) : ℂ) • generator n i)]
  simp only [Finset.smul_sum,← Finset.sum_sub_distrib,ree,rff,ref',rfe,ge,gf]
  apply Finset.sum_congr rfl
  intro i _
  simp only [paired,show 2*i.val/2 = i.val by omega,show (2*i.val+1)/2=i.val by omega,
    show 2*i.val%2=0 by omega,show (2*i.val+1)%2≠0 by omega,ite_true,ite_false]
  ext I J
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul,Complex.ofReal_neg]
  conv_rhs => rw [← Complex.re_add_im (B i j)]
  ring_nf
  simp [Complex.I_sq]; ring

lemma wedgeEq (j : Fin (n/2)) :
    (2 : ℂ) • creation n j = generator n (e j) - Complex.I • generator n (f j) := by
  simp only [ge,gf,paired,show 2*j.val/2=j.val by omega,show (2*j.val+1)/2=j.val by omega,
    show 2*j.val%2=0 by omega,show (2*j.val+1)%2≠0 by omega,ite_true,ite_false,
    smul_smul,Complex.I_mul_I,neg_one_smul,two_smul]
  abel

lemma realSkew (hb : Bᴴ = -B) (i j : Fin n) :
    realify h B i j = -realify h B j i := by
  obtain ⟨m,hm⟩ := h
  let a : Fin (n/2) := ⟨i.val/2,by omega⟩
  let b : Fin (n/2) := ⟨j.val/2,by omega⟩
  have t : star (B b a) = -B a b := congrArg (fun M : CM n => M a b) hb
  have x := congrArg Complex.re t
  have y := congrArg Complex.im t
  simp at x y
  change (if i.val%2 = j.val%2 then (B a b).re else if j.val%2=0 then (B a b).im
    else -(B a b).im) = -(if j.val%2 = i.val%2 then (B b a).re else
      if i.val%2=0 then (B b a).im else -(B b a).im)
  split_ifs <;> first | omega | linarith

lemma infinitesimal (hb : Bᴴ = -B) (k : Fin n) :
    liftedForm h B * generator n k - generator n k * liftedForm h B =
      vectorMatrix (fun i => realify h B i k) := by
  rw [liftedForm,add_mul,mul_add,smul_mul_assoc _ (1 : Mat n),one_mul,
    mul_smul_comm _ _ (1 : Mat n),mul_one,add_sub_add_right_eq_sub]
  simp only [smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← smul_sub]
  have c (i j : Fin n) := SpinAction.commutator i j k
  simp only [c,smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,vectorMatrix]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [realSkew h B hb k i,Complex.ofReal_neg,neg_smul]
  simp only [smul_neg,sub_neg_eq_add,← two_smul ℂ,smul_smul]
  congr 1
  ring

lemma wedgeComm (hb : Bᴴ = -B) (j : Fin (n/2)) :
    liftedForm h B * creation n j - creation n j * liftedForm h B = wedgeColumn B j := by
  apply smul_right_injective (Mat n) (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [smul_sub,← mul_smul_comm,← smul_mul_assoc,wedgeEq,← col h B j,
    ← infinitesimal h B hb,← infinitesimal h B hb,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,smul_sub]
  abel

def term (i j : Fin n) : Mat n :=
  (realify h B j i : ℂ) • (generator n i * generator n j)

set_option maxHeartbeats 800000 in
lemma vacuumPair (i j : Fin (n/2)) (I : Word n) :
    ((term h B (e i) (e j) + term h B (e i) (f j)) +
      (term h B (f i) (e j) + term h B (f i) (f j))) I ∅ =
    if j = i then -2 * B i i * (1 : Mat n) I ∅ else 0 := by
  simp only [term, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,ree,rff,rfe,ref',
    Complex.ofReal_neg,ge,gf,
    productEntry (2*i.val) (2*j.val) i j (by omega) (by omega),
    productEntry (2*i.val) (2*j.val+1) i j (by omega) (by omega),
    productEntry (2*i.val+1) (2*j.val) i j (by omega) (by omega),
    productEntry (2*i.val+1) (2*j.val+1) i j (by omega) (by omega),
    coeff,show 2*i.val%2=0 by omega,show (2*i.val+1)%2≠0 by omega,
    show 2*j.val%2=0 by omega,show (2*j.val+1)%2≠0 by omega,
    ite_true,ite_false,Finset.notMem_empty,memFlip,signFlip]
  by_cases d : j = i
  · subst j
    by_cases a : I = ∅ <;> simp [a,twice,signAt,Matrix.one_apply,Complex.I_mul_I]
    conv_rhs => rw [← Complex.re_add_im (B i i)]
    ring
  · simp only [d,Ne.symm d,ite_false]
    split_ifs <;> ring_nf <;> simp [Complex.I_sq]

lemma vacuum (I : Word n) : liftedForm h B I ∅ = 0 := by
  change ((1/4 : ℂ) • (∑ i, ∑ j, term h B i j) + (B.trace/2) • (1 : Mat n)) I ∅ = 0
  rw [pairs h]
  simp only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul, Matrix.sum_apply]
  have q (i : Fin (n/2)) :
      (∑ j, term h B (e i) j I ∅) + (∑ j, term h B (f i) j I ∅) =
        -2 * B i i * (1 : Mat n) I ∅ := by
    rw [pairs h,pairs h (fun j => term h B (f i) j I ∅),← Finset.sum_add_distrib]
    have t (j : Fin (n/2)) := vacuumPair h B i j I
    simp only [Matrix.add_apply] at t
    simp [t]
  simp only [q,← Finset.sum_mul,← Finset.mul_sum,Matrix.trace,Matrix.diag_apply]
  ring

theorem connection : Specs.IndexGeometry.GEO12.KahlerLift.connection :=
  fun _ h B hb => ⟨vacuum h B,wedgeComm h B hb⟩

open scoped ContDiff Matrix.Norms.Elementwise

def Exterior (U : CM n) (A : Mat n) : Prop :=
  (∀ I, A I ∅ = if I = ∅ then 1 else 0) ∧
  ∀ j : Fin (n/2), A * creation n j = wedgeColumn U j * A

lemma spinWedge {A : Mat n} (ha : SpinPair n (realify h B) A) (j : Fin (n/2)) :
    A * creation n j = wedgeColumn B j * A := by
  have t (k : Fin n) : A * generator n k =
      vectorMatrix (fun i => realify h B i k) * A := by
    have w := (SpinAction.representation ha).2.2.1 (Pi.single k 1)
    rw [Matrix.mulVec_single_one] at w
    have v : vectorMatrix (Pi.single k 1) = generator n k := by
      simp [vectorMatrix,Pi.single_apply,ite_smul]
    rw [v] at w
    exact w
  apply smul_right_injective (Mat n) (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [← mul_smul_comm,← smul_mul_assoc,wedgeEq,← col h B j,
    mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,t,t]

lemma entrySmooth (i j : Fin (n/2)) : ContDiff ℝ ∞ (fun U : CM n => U i j) := by
  let L : CM n →L[ℝ] (Fin (n/2) → Fin (n/2) → ℂ) :=
    (Matrix.ofLinearEquiv ℝ).symm.toLinearMap.toContinuousLinearMap
  exact contDiff_pi.mp (contDiff_pi.mp L.contDiff i) j

lemma smoothColumn (J : Word n) :
    ∃ g : CM n → Spinor n, (∀ I, ContDiff ℝ ∞ (fun U => g U I)) ∧
      ∀ U A, Exterior U A → ∀ I, g U I = A I J := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨fun _ I => if I = ∅ then 1 else 0,fun _ => contDiff_const,
      fun _ _ ha I => (ha.1 I).symm⟩
  | @insert j J hj ih =>
    obtain ⟨g,hg,eg⟩ := ih
    let z := (-1 : ℂ) ^ (J.filter (· < j)).card
    refine ⟨fun U I => (∑ K, wedgeColumn U j I K * g U K) / z,?_,?_⟩
    · intro I
      apply ContDiff.div_const
      apply ContDiff.sum
      intro K _
      apply ContDiff.mul _ (hg K)
      simp only [wedgeColumn,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact ContDiff.sum fun i _ => (entrySmooth i j).mul contDiff_const
    · intro U A ha I
      dsimp only
      simp_rw [eg U A ha]
      rw [← Matrix.mul_apply,← ha.2,div_eq_iff (show z ≠ 0 by simp [z])]
      simp [Matrix.mul_apply,creation,j.isLt,hj,z]

lemma smoothExterior (n : ℕ) :
    ∃ F : CM n → Mat n, ContDiff ℝ ∞ F ∧ ∀ U A, Exterior U A → F U = A := by
  choose g hg eg using fun J : Word n => smoothColumn J
  let L : (Word n → Word n → ℂ) →L[ℝ] Mat n :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  refine ⟨fun U => L (fun I J => g J U I),L.contDiff.comp ?_,?_⟩
  · exact contDiff_pi.mpr fun I => contDiff_pi.mpr fun J => hg J I
  · intro U A ha
    ext I J
    exact eg J U A ha I

abbrev Vec (n : ℕ) := Fin (n/2) → ℂ

def coords (x : Fin n → ℝ) : Vec n :=
  fun i => x (e i) + (x (f i) : ℂ) * Complex.I

def splitVec (h : Even n) (x : Vec n) : Fin n → ℝ :=
  fun i =>
    let z := x ⟨i.val/2,by obtain ⟨m,hm⟩ := h; omega⟩
    if i.val%2=0 then z.re else z.im

@[simp] lemma coords_split (x : Vec n) : coords (splitVec h x) = x := by
  funext i
  simp [coords,splitVec,e,f,show ∀ a : ℕ, (2*a+1)/2 = a from fun a => by omega]

lemma coords_inj (h : Even n) : Function.Injective (@coords n) := by
  intro x y he
  funext i
  obtain ⟨m,hm⟩ := h
  let j : Fin (n/2) := ⟨i.val/2,by omega⟩
  have t := congrFun he j
  by_cases a : i.val % 2 = 0
  · rw [show i = e j by ext; simp [e,j]; omega]
    simpa [coords] using congrArg Complex.re t
  · rw [show i = f j by ext; simp [f,j]; omega]
    simpa [coords] using congrArg Complex.im t

lemma coords_mul (x : Fin n → ℝ) :
    coords ((realify h B).mulVec x) = B.mulVec (coords x) := by
  funext i
  simp only [coords,Matrix.mulVec,dotProduct]
  rw [pairs h,pairs h (fun j => realify h B (f i) j * x j)]
  simp only [ree,rff,ref',rfe,Complex.ofReal_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [← Complex.re_add_im (B i j)]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma realify_mul (V : CM n) :
    realify h (B * V) = realify h B * realify h V := by
  apply Matrix.mulVec_injective
  funext x
  apply coords_inj h
  rw [← Matrix.mulVec_mulVec,coords_mul,coords_mul,coords_mul,Matrix.mulVec_mulVec]

lemma realify_one : realify h 1 = 1 := by
  apply Matrix.mulVec_injective
  funext x
  apply coords_inj h
  rw [coords_mul,one_mulVec,one_mulVec]

include h in
lemma coords_dot (v x : Fin n → ℝ) :
    (star (coords v) ⬝ᵥ coords x).re = ∑ i, v i * x i := by
  rw [pairs h]
  simp [dotProduct,Complex.re_sum,coords]

include h in
lemma coords_reflect (v x : Fin n → ℝ) :
    coords ((reflection v).mulVec x) =
      coords x - ((2 : ℂ) * (star (coords v) ⬝ᵥ coords x).re) • coords v := by
  rw [coords_dot h,reflection,Matrix.sub_mulVec,one_mulVec]
  funext j
  simp only [coords,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,of_apply,
    mul_assoc,← Finset.mul_sum,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring


def phase (w : Vec n) (z : ℂ) : CM n :=
  1 + replicateCol Unit ((z-1) • w) * replicateRow Unit (star w)

lemma phase_apply (w : Vec n) (z : ℂ) (x : Vec n) :
    (phase w z).mulVec x = x + ((z-1)*(star w ⬝ᵥ x)) • w := by
  rw [phase,add_mulVec,one_mulVec]
  funext i
  simp [Matrix.mulVec,Matrix.mul_apply,dotProduct,Finset.mul_sum,
    mul_comm,mul_left_comm]

lemma phase_det (w : Vec n) (hw : star w ⬝ᵥ w = 1) (z : ℂ) :
    (phase w z).det = z := by
  rw [phase,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,hw,smul_eq_mul]; ring

lemma doubleCoeff (c t : ℂ) (hc : star c * c = 1) :
    -(2 * ((star c * t).re : ℂ)) * c -
      2 * ((t - 2 * ((star c * t).re : ℂ) * c).re : ℂ) = ((star c)^2 - 1)*t := by
  have a (z : ℂ) : 2 * (z.re : ℂ) = z + star z := by
    apply Complex.ext <;> simp; ring
  rw [a (star c * t),a]
  simp only [star_sub,star_mul',star_add,star_star]
  linear_combination star t * hc

lemma phase_reflect (w : Vec n) (hw : star w ⬝ᵥ w = 1) (c : ℂ) (hc : star c * c = 1) :
    realify h (phase w ((star c)^2)) =
    reflection (splitVec h w) * reflection (splitVec h (c • w)) := by
  apply Matrix.mulVec_injective
  funext x
  apply coords_inj h
  rw [coords_mul,phase_apply,← mulVec_mulVec,coords_reflect h,coords_reflect h,
    coords_split,coords_split,star_smul,smul_dotProduct,smul_eq_mul,smul_smul,
    dotProduct_sub,dotProduct_smul,hw,smul_eq_mul,mul_one,← doubleCoeff c _ hc,
    neg_mul,sub_smul,neg_smul]
  abel


lemma phase_star (w : Vec n) (z : ℂ) :
    (phase w z)ᴴ = phase w (star z) := by
  ext i j
  simp [phase,Matrix.mul_apply,Matrix.one_apply,eq_comm,star_sub,star_mul']
  ring_nf
  simp

lemma phase_unit (w : Vec n) (hw : star w ⬝ᵥ w = 1) (z : ℂ) (hz : star z * z = 1) :
    (phase w z)ᴴ * phase w z = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [phase_star,← mulVec_mulVec,phase_apply,phase_apply,dotProduct_add,dotProduct_smul,
    hw,smul_eq_mul,mul_one,add_assoc,← add_smul,one_mulVec]
  rw [show (z - 1) * (star w ⬝ᵥ x) + (star z - 1) *
      (star w ⬝ᵥ x + (z - 1) * (star w ⬝ᵥ x)) = 0 by
        linear_combination (star w ⬝ᵥ x) * hz,zero_smul,add_zero]

include h in
lemma vectorVac (x : Fin n → ℝ) (I : Word n) :
    vectorMatrix x I ∅ = ∑ j : Fin (n/2), coords x j * creation n j I ∅ := by
  rw [vectorMatrix,pairs h,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have t : (creation n j)ᴴ I ∅ = 0 := by
    simp [creation,j.isLt,show (∅ : Word n) ≠ insert j I by intro a; have : j ∈ (∅ : Word n) := a.symm ▸ Finset.mem_insert_self j I; simp at this]
  simp only [ge,gf,paired,show 2*j.val/2=j.val by omega,show (2*j.val+1)/2=j.val by omega,
    show 2*j.val%2=0 by omega,show (2*j.val+1)%2≠0 by omega,ite_true,ite_false,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,t,coords]
  ring

lemma phaseVac (w : Vec n) (hw : star w ⬝ᵥ w = 1) (c : ℂ) (I : Word n) :
    (vectorMatrix (splitVec h w) * vectorMatrix (splitVec h (c • w))) I ∅ =
      -c * (1 : Mat n) I ∅ := by
  have hv : ∑ i, (splitVec h w i)^2 = 1 := by
    simpa [pow_two,hw] using (coords_dot h (splitVec h w) (splitVec h w)).symm
  have col' (K : Word n) : vectorMatrix (splitVec h (c • w)) K ∅ =
      c * vectorMatrix (splitVec h w) K ∅ := by
    simp [vectorVac h,Finset.mul_sum,mul_assoc]
  rw [Matrix.mul_apply]
  simp_rw [col',← mul_assoc,mul_comm _ c,mul_assoc]
  rw [← Finset.mul_sum,← Matrix.mul_apply,vectorSquare _ hv,Matrix.neg_apply]
  ring


lemma normStar (z : ℂ) : star z * z = 1 ↔ ‖z‖ = 1 := by
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
    Complex.ofReal_eq_one]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · simp +contextual

lemma normalizeVec (v : Vec n) (hv : v ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ star r * r = star v ⬝ᵥ v := by
  let s := ∑ i, Complex.normSq (v i)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have t : (s : ℂ) = star v ⬝ᵥ v := by
    simp [s,dotProduct,Complex.normSq_eq_conj_mul_self]
  have h0 : s ≠ 0 := by
    intro a
    apply hv
    funext i
    have b : Complex.normSq (v i) ≤ s :=
      Finset.single_le_sum (f := fun j => Complex.normSq (v j))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp (le_antisymm (a ▸ b) (Complex.normSq_nonneg _))
  refine ⟨↑(Real.sqrt s),by simp [Real.sqrt_ne_zero hs |>.mpr h0],?_⟩
  rw [← t]
  simp [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt hs]

lemma moveVector (x y : Vec n) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hne : x ≠ y) :
    ∃ w : Vec n, ∃ z : ℂ, star w ⬝ᵥ w = 1 ∧ star z * z = 1 ∧
      (phase w z).mulVec x = y ∧
      ∀ t : Vec n, star t ⬝ᵥ x = 0 → star t ⬝ᵥ y = 0 → (phase w z).mulVec t = t := by
  let v := x - y
  let a := star v ⬝ᵥ x
  obtain ⟨r,hr,hrv⟩ := normalizeVec v (sub_ne_zero.mpr hne)
  have e : star r * r = a + star a := by
    rw [hrv]
    simp only [a,v,star_sub,sub_dotProduct,dotProduct_sub,hx,hy,
      star_one]
    rw [Matrix.star_dotProduct x y]
    ring
  have hr' : star r ≠ 0 := star_ne_zero.mpr hr
  have ha : a ≠ 0 := by
    intro ha
    simp [ha,hr] at e
  have ha' : star a ≠ 0 := star_ne_zero.mpr ha
  refine ⟨r⁻¹ • v,-star a/a,?_,?_,?_,?_⟩
  · rw [star_smul,smul_dotProduct,dotProduct_smul,← hrv,star_inv₀,smul_eq_mul,smul_eq_mul]
    field_simp
  · rw [star_div₀,star_neg,star_star]
    field_simp
  · rw [phase_apply,star_smul,smul_dotProduct,smul_eq_mul,smul_smul,star_inv₀]
    have b : (-star a / a - 1) * ((star r)⁻¹ * a) * r⁻¹ = -1 := by
      field_simp
      linear_combination e
    rw [b,neg_one_smul]
    unfold v
    abel
  · intro t tx ty
    have b : star v ⬝ᵥ t = 0 := by
      have c : star t ⬝ᵥ v = 0 := by simp [v,dotProduct_sub,tx,ty]
      rw [Matrix.star_dotProduct,c,star_zero]
    rw [phase_apply,star_smul,smul_dotProduct,b,smul_zero,mul_zero,zero_smul,add_zero]


def Good (h : Even n) (U : CM n) : Prop :=
  ∃ A : Mat n, SpinPair n (realify h U) A ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^2 = U.det ∧ ∀ I, (z • A) I ∅ = (1 : Mat n) I ∅

lemma goodOne : Good h 1 := by
  refine ⟨1,?_,1,by simp,by simp,by simp⟩
  rw [realify_one]
  exact .one

lemma goodPhase {U : CM n} (gu : Good h U) (w : Vec n) (hw : star w ⬝ᵥ w = 1)
    (z : ℂ) (hz : star z * z = 1) : Good h (phase w z * U) := by
  obtain ⟨A,ha,d,hd,hd2,hdv⟩ := gu
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  let c := star b
  have cz : (star c)^2 = z := by simpa [c] using hb
  have hc : star c * c = 1 := by
    rw [normStar]
    have a := congrArg Norm.norm cz
    rw [norm_pow,norm_star,(normStar z).mp hz] at a
    nlinarith [norm_nonneg c]
  have hu (v : Vec n) (hv : star v ⬝ᵥ v = 1) : ∑ i, splitVec h v i ^ 2 = 1 := by
    simpa [pow_two,hv] using (coords_dot h (splitVec h v) (splitVec h v)).symm
  have hcw : star (c • w) ⬝ᵥ (c • w) = 1 := by
    rw [star_smul,smul_dotProduct,dotProduct_smul,hw,smul_eq_mul,smul_eq_mul,mul_one,hc]
  let D := vectorMatrix (splitVec h w) * vectorMatrix (splitVec h (c • w))
  refine ⟨D * A,?_, -star c * d,?_,?_,?_⟩
  · rw [realify_mul,← cz,phase_reflect h w hw c hc]
    exact .step _ _ (hu w hw) (hu _ hcw) ha
  · simp [(normStar c).mp hc,hd]
  · rw [Matrix.det_mul,phase_det w hw,mul_pow,neg_sq,cz,hd2]
  · intro I
    rw [mul_smul,← mul_smul_comm,Matrix.smul_apply,Matrix.mul_apply]
    simp_rw [hdv]
    rw [← Matrix.mul_apply,mul_one,smul_eq_mul,show D I ∅ = _ from phaseVac h w hw c I,
      ← mul_assoc,neg_mul_neg,hc,one_mul]

lemma unitDot {U : CM n} (hu : Uᴴ * U = 1) (x y : Vec n) :
    star (U.mulVec x) ⬝ᵥ U.mulVec y = star x ⬝ᵥ y := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hu,one_mulVec]

lemma goodSupport (S : Finset (Fin (n/2))) (U : CM n) (hu : Uᴴ * U = 1)
    (fixes : ∀ i ∉ S, U.mulVec (Pi.single i 1) = Pi.single i 1) : Good h U := by
  induction S using Finset.induction_on generalizing U with
  | empty =>
    have t : U = 1 := by
      ext i j
      have b := fixes j (by simp)
      rw [Matrix.mulVec_single_one] at b
      simpa [Pi.single_apply,Matrix.one_apply] using congrFun b i
    rw [t]
    exact goodOne h
  | @insert j S hj ih =>
    let x : Vec n := Pi.single j 1
    by_cases d : x = U.mulVec x
    · apply ih U hu
      intro i hi
      by_cases ij : i = j
      · subst i; exact d.symm
      exact fixes i (by simp [ij,hi])
    have hx : star x ⬝ᵥ x = 1 := by simp [x]
    obtain ⟨w,z,hw,hz,hy,ht⟩ := moveVector x (U.mulVec x) hx
      ((unitDot hu x x).trans hx) d
    let P := phase w z
    have hp : Pᴴ * P = 1 := phase_unit w hw z hz
    have ph : P * Pᴴ = 1 := mul_eq_one_comm.mp hp
    have hv : (Pᴴ * U)ᴴ * (Pᴴ * U) = 1 := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc,← mul_assoc P,ph,one_mul,hu]
    have g : Good h (Pᴴ * U) := by
      apply ih _ hv
      intro i hi
      have t : U.mulVec (Pi.single i 1) = P.mulVec (Pi.single i 1) := by
        by_cases ij : i = j
        · subst i; exact hy.symm
        have b := fixes i (by simp [ij,hi])
        have a : star (Pi.single i (1 : ℂ)) ⬝ᵥ x = 0 := by
          simp [x,Pi.single_apply,Ne.symm ij,dotProduct]
        have c := unitDot hu (Pi.single i 1) x
        rw [b,a] at c
        exact b.trans (ht _ a c).symm
      rw [← mulVec_mulVec,t,mulVec_mulVec,hp,one_mulVec]
    have p : Good h (P * (Pᴴ * U)) := goodPhase h g w hw z hz
    rwa [← mul_assoc,ph,one_mul] at p

lemma good (U : CM n) (hu : Uᴴ * U = 1) : Good h U :=
  goodSupport h Finset.univ U hu (by simp)

open private chargeUnit from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction

lemma relativeSign {R : Rotation n} {A C : Mat n} (ha : SpinPair n R A)
    (hc : SpinPair n R C) : C = A ∨ C = -A := by
  obtain ⟨al,ar,ae,_⟩ := SpinAction.representation ha
  obtain ⟨cl,_,ce,_⟩ := SpinAction.representation hc
  let z := (Aᴴ * C) ∅ ∅
  have scal : Aᴴ * C = z • (1 : Mat n) := by
    apply centralScalar
    intro k
    have v : vectorMatrix (Pi.single k 1) = generator n k := by
      simp [vectorMatrix,Pi.single_apply,ite_smul]
    rw [← v,mul_assoc,ce,← mul_assoc]
    have a := congrArg (fun X : Mat n => Aᴴ * X * Aᴴ) (ae (Pi.single k 1))
    rw [← mul_assoc,al,one_mul,mul_assoc Aᴴ,mul_assoc _ A,ar,mul_one] at a
    rw [← a,mul_assoc]
  have rr : RealSpin Aᴴ := by
    have a := congrArg (fun X : Mat n => bar n Aᴴ * X * Aᴴ) (show
      chargeMatrix n * A = bar n A * chargeMatrix n from pairReal ha)
    rw [mul_assoc, mul_assoc,ar,mul_one,← mul_assoc (bar n Aᴴ),← map_mul,al,map_one,one_mul] at a
    exact a.symm
  have rt := rr.mul (pairReal hc)
  have unit : chargeMatrix n * (chargeMatrix n)ᴴ = 1 := (chargeUnit (n:=n) _ le_rfl).2
  unfold RealSpin at rt
  rw [scal,barSmul,map_one,mul_smul_comm,smul_mul_assoc,mul_one,one_mul] at rt
  have a := congrArg (fun X : Mat n => X * (chargeMatrix n)ᴴ) rt
  rw [smul_mul_assoc,smul_mul_assoc,unit] at a
  have zr : star z = z := by simpa using congrArg (fun X : Mat n => X ∅ ∅) a.symm
  have b : (Aᴴ * C)ᴴ * (Aᴴ * C) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc,← mul_assoc A,ar,one_mul,cl]
  rw [scal,conjTranspose_smul,zr,conjTranspose_one,smul_mul_assoc,one_mul,smul_smul] at b
  have zz : z^2 = (1:ℂ)^2 := by
    simpa [sq] using congrArg (fun X : Mat n => X ∅ ∅) b
  have cz : C = z • A := by
    simpa [← mul_assoc,ar,mul_smul_comm] using congrArg (fun X : Mat n => A * X) scal
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp zz with q|q <;> simp [cz,q]

lemma Exterior.mul {U V : CM n} {A C : Mat n} (ha : Exterior U A) (hc : Exterior V C) :
    Exterior (U * V) (A * C) := by
  constructor
  · intro I
    simp [Matrix.mul_apply,hc.1,ha.1]
  · intro j
    rw [mul_assoc,hc.2,← mul_assoc,← mul_assoc]
    congr 1
    simp only [wedgeColumn,Finset.mul_sum,mul_smul_comm,ha.2,Finset.sum_mul,
      smul_mul_assoc,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp [mul_comm]

lemma exteriorOne (n : ℕ) : Exterior (n:=n) 1 1 := by
  constructor
  · simp [Matrix.one_apply]
  · intro j
    simp [wedgeColumn,Matrix.one_apply,ite_smul]

lemma normalized {U : CM n} {A : Mat n} {z : ℂ} (ha : SpinPair n (realify h U) A)
    (hv : ∀ I, (z • A) I ∅ = (1 : Mat n) I ∅) : Exterior U (z • A) := by
  refine ⟨fun I => (hv I).trans Matrix.one_apply,?_⟩
  intro j
  rw [smul_mul_assoc,spinWedge h U ha,mul_smul_comm]

theorem canonical : Specs.IndexGeometry.GEO12.KahlerLift.canonical := by
  intro n h
  obtain ⟨F,hF,uniq⟩ := smoothExterior n
  refine ⟨F,hF,uniq _ _ (exteriorOne n),?_⟩
  intro U hu
  obtain ⟨A,ha,z,hz,hdet,hv⟩ := good h U hu
  have extA := normalized h ha hv
  have eqA := uniq _ _ extA
  have extF : Exterior U (F U) := eqA.symm ▸ extA
  refine ⟨⟨A,z,ha,hz,by simp,eqA,hdet.symm⟩,?_,extF.1,extF.2,?_⟩
  · intro C hc
    have t : z * A ∅ ∅ = 1 := by simpa using hv ∅
    have q : (A ∅ ∅)⁻¹ = z := (eq_inv_of_mul_eq_one_left t).symm
    have a : ‖A ∅ ∅‖ = 1 := by simpa [norm_mul,hz] using congrArg Norm.norm t
    rcases relativeSign ha hc with rfl|rfl <;> simp [eqA,q,a,hdet]
  · intro V hv'
    obtain ⟨C,hc,d,_,_,hd⟩ := good h V hv'
    rw [uniq _ _ (normalized h hc hd)]
    exact uniq _ _ (extF.mul (normalized h hc hd))


/-- The dual of the conjugate frame action and its connection form.
The two determinant factors are those of T¹⁰ and its dual K. -/
lemma unitaryCoframe (U : CM n) (hu : Uᴴ * U = 1) (hb : Bᴴ = -B) :
    ((U.map (starRingEnd ℂ))ᵀ)⁻¹ = U ∧
    -(B.map (starRingEnd ℂ))ᵀ = B ∧
    U.det * ((U⁻¹)ᵀ).det = 1 ∧
    -(-(Bᵀ)).trace = B.trace := by
  change (Uᴴ)⁻¹ = U ∧ -Bᴴ = B ∧ _ ∧ _
  have hd := congrArg Matrix.det hu
  rw [Matrix.det_mul,Matrix.det_one] at hd
  have hn : U.det ≠ 0 := right_ne_zero_of_mul_eq_one hd
  rw [Matrix.inv_eq_right_inv hu,hb]
  simp [hn]

end IndexGeometry.GEO12.KahlerLift
