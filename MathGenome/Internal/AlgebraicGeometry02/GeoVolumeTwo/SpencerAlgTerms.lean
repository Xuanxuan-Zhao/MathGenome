import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SpencerAlgTerms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DOP01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopAnalytic

/-!
The terms act on forms written as f dx₁ ∧ ... ∧ dx_q on all subopens.
A wedge evaluates by a determinant, and the boundary is precomposition with
the exterior derivative. Differentiating the determinant gives ordered pairs
of omitted rows. Pairing the two orders produces the commutator.

We take locally finite sums of D-multiples of these evaluations. In a stable
frame the ordered wedges span locally, and evaluation against coordinate
differentials detects every coefficient. The coefficients glue, since on a
Noetherian space a locally finite order bound gives a global finite bound.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Matrix TopologicalSpace
namespace GeoVolumeTwo.SpencerAlgTerms
open GeoVolumeTwo.Differential AnalyticD DOP01
set_option backward.isDefEq.respectTransparency false

section Determinant
variable {B : Type} [CommRing B] {q : ℕ}

lemma kill_one (D : AddMonoid.End B)
    (h : ∀ x y, D (x*y) = D x * y + x * D y) : D 1 = 0 := by
  have e := h 1 1
  simp only [mul_one, one_mul] at e
  exact (add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← e, add_zero]))

lemma signed (D : AddMonoid.End B) (i : ℕ) (x : B) :
    D ((-1)^i * x) = (-1)^i * D x := by
  induction i with
  | zero => simp
  | succ i ih => simp [pow_succ, ih]

lemma diff_det (D : AddMonoid.End B)
    (h : ∀ x y, D (x*y) = D x * y + x * D y)
    (A : Matrix (Fin q) (Fin q) B) :
    D A.det = ∑ i, (A.updateRow i (D ∘ A i)).det := by
  induction q with
  | zero => simp [kill_one D h]
  | succ q ih =>
    rw [det_succ_row_zero, map_sum]
    conv_rhs => rw [Fin.sum_univ_succ, det_succ_row_zero]
    conv_rhs => rhs; arg 2; ext i; rw [det_succ_row_zero]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin q)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have m (u : Fin (q+1) → B) :
        (A.updateRow 0 u).submatrix Fin.succ j.succAbove = A.submatrix Fin.succ j.succAbove := by
      ext
      simp
    have k (i : Fin q) :
        (A.updateRow i.succ (D ∘ A i.succ)).submatrix Fin.succ j.succAbove =
        (A.submatrix Fin.succ j.succAbove).updateRow i
          (D ∘ (A.submatrix Fin.succ j.succAbove) i) := by
      ext a b
      by_cases e : a = i
      · subst a; simp
      · simp [e]
    rw [mul_assoc, signed]
    simp only [mul_assoc, h, ih, m, k, updateRow_self, Function.comp_apply,
      updateRow_ne (Fin.succ_ne_zero _).symm, mul_add, Finset.mul_sum]

lemma det_insert (A : Matrix (Fin (q+1)) (Fin (q+1)) B) (i : Fin (q+1))
    (u : Fin (q+1) → B) :
    (A.updateRow i u).det =
      (-1)^i.val * (Matrix.of (Fin.cons u (A ∘ i.succAbove))).det := by
  rw [det_succ_row _ i, det_succ_row_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (A.updateRow i u).submatrix i.succAbove j.succAbove =
      (Matrix.of (Fin.cons u (A ∘ i.succAbove))).submatrix Fin.succ j.succAbove := by
    ext a b
    simp [Fin.succAbove_ne]
  simp [e, pow_add, mul_assoc]

end Determinant

variable {q : ℕ}

def flipHoles (q : ℕ) : Equiv.Perm (Fin (q+1) × Fin q) :=
  let f := fun p : Fin (q+1) × Fin q => (p.1.succAbove p.2, p.2.predAbove p.1)
  have hf : Function.Involutive f := by
    rintro ⟨i,j⟩
    simp [f, Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  ⟨f,f,hf,hf⟩

lemma pair_sum {G : Type} [AddCommMonoid G] (F : Fin (q+1) → Fin q → G) :
    ∑ i, ∑ j, F i j = ∑ i, ∑ j, if i < i.succAbove j then
      F i j + F (i.succAbove j) (j.predAbove i) else 0 := by
  let g := fun p : Fin (q+1) × Fin q =>
    if p.1 < p.1.succAbove p.2 then 0 else F p.1 p.2
  have e := Equiv.sum_comp (flipHoles q) g
  simp only [Fintype.sum_prod_type, flipHoles, Equiv.coe_fn_mk, g,
    Fin.succAbove_succAbove_predAbove] at e
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [show F i j = (if i < i.succAbove j then F i j else 0) +
      (if i < i.succAbove j then 0 else F i j) by split <;> simp]
  simp only [Finset.sum_add_distrib]
  rw [← e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_or_gt_of_ne (Fin.succAbove_ne i j) with h|h <;> simp [h, not_lt.mpr h.le]

section Evaluation

variable {B : Type} [CommRing B]

def jac (v : Fin q → AddMonoid.End B) (x : Fin q → B) : Matrix (Fin q) (Fin q) B :=
  Matrix.of fun i j => v i (x j)

lemma jac_cons (D : AddMonoid.End B) (v : Fin q → AddMonoid.End B)
    (x : Fin (q+1) → B) :
    jac (Fin.cons D v) x = Matrix.of (Fin.cons (D ∘ x) (fun i => v i ∘ x)) := by
  ext i j
  cases i using Fin.cases <;> simp [jac]

lemma jac_sub (D E : AddMonoid.End B) (v : Fin q → AddMonoid.End B)
    (x : Fin (q+1) → B) :
    (jac (Fin.cons (D-E) v) x).det =
    (jac (Fin.cons D v) x).det - (jac (Fin.cons E v) x).det := by
  simp only [jac_cons, det_succ_row_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m (u : Fin (q+1) → B) :
      (Matrix.of (Fin.cons u (fun i => v i ∘ x))).submatrix Fin.succ j.succAbove =
      Matrix.of (fun i k => v i (x (j.succAbove k))) := by ext; simp
  simp [m, show (D-E) (x j) = D (x j) - E (x j) from rfl, mul_sub, sub_mul]

def correction (v : Fin (q+2) → AddMonoid.End B) (x : Fin (q+1) → B)
    (i : Fin (q+2)) (j : Fin (q+1)) :=
  (-1 : B)^(i.val+j.val) *
    (jac (Fin.cons (v i * v (i.succAbove j)) (v ∘ i.succAbove ∘ j.succAbove)) x).det

lemma correction_pair (v : Fin (q+2) → AddMonoid.End B) (x : Fin (q+1) → B)
    (i : Fin (q+2)) (j : Fin (q+1)) (h : i < i.succAbove j) :
    correction v x i j + correction v x (i.succAbove j) (j.predAbove i) =
    -((-1 : B)^(i.val+(i.succAbove j).val) *
      (jac (Fin.cons (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
        (v ∘ i.succAbove ∘ j.succAbove)) x).det) := by
  have e : v ∘ (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove =
      v ∘ i.succAbove ∘ j.succAbove := by
    funext k
    simp [Fin.succAbove_succAbove_succAbove_predAbove]
  unfold correction
  rw [Fin.succAbove_succAbove_predAbove, e, jac_sub]
  have l := (Fin.lt_succAbove_iff_le_castSucc i j).mp h
  rw [Fin.predAbove_of_le_castSucc _ _ l, Fin.succAbove_of_le_castSucc _ _ l,
    Fin.val_succ, Fin.coe_castPred]
  simp only [pow_add, pow_one]
  ring

lemma minors_diff (v : Fin (q+2) → AddMonoid.End B)
    (hv : ∀ i x y, v i (x*y) = v i x * y + x * v i y)
    (x : Fin (q+1) → B) :
    ∑ i, (-1 : B)^i.val * v i (jac (v ∘ i.succAbove) x).det =
    ∑ i, ∑ j, if i < i.succAbove j then
      -((-1 : B)^(i.val+(i.succAbove j).val) *
        (jac (Fin.cons (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
          (v ∘ i.succAbove ∘ j.succAbove)) x).det) else 0 := by
  trans ∑ i, ∑ j, correction v x i j
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [diff_det _ (hv i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [det_insert, correction, pow_add, mul_assoc, jac_cons]
    rfl
  rw [pair_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · exact correction_pair v x i j ‹_›
  · rfl

lemma jac_leibniz (v : Fin (q+1) → AddMonoid.End B)
    (hv : ∀ i x y, v i (x*y) = v i x * y + x * v i y)
    (f : B) (x : Fin q → B) :
    ∑ i : Fin (q+1), (-1 : B)^i.val * v i (f * (jac (v ∘ i.succAbove) x).det) =
    (jac v (Fin.cons f x)).det +
      f * ∑ i : Fin (q+1), (-1 : B)^i.val * v i (jac (v ∘ i.succAbove) x).det := by
  rw [det_succ_column_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (jac v (Fin.cons f x)).submatrix i.succAbove Fin.succ =
      jac (v ∘ i.succAbove) x := by ext; simp [jac]
  rw [hv, e, show jac v (Fin.cons f x) i 0 = v i f by simp [jac]]
  ring

lemma jac_formula (v : Fin (q+2) → AddMonoid.End B)
    (hv : ∀ i x y, v i (x*y) = v i x * y + x * v i y)
    (f : B) (x : Fin (q+1) → B) :
    (jac v (Fin.cons f x)).det =
    (∑ i : Fin (q+2), (-1 : B)^i.val * v i (f * (jac (v ∘ i.succAbove) x).det)) +
    ∑ i : Fin (q+2), ∑ j : Fin (q+1), if i < i.succAbove j then
      (-1 : B)^(i.val+(i.succAbove j).val) *
        (f * (jac (Fin.cons (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
          (v ∘ i.succAbove ∘ j.succAbove)) x).det) else 0 := by
  rw [jac_leibniz v hv, minors_diff v hv, add_assoc, eq_comm, add_eq_left,
    ← neg_eq_iff_add_eq_zero]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> ring

end Evaluation

variable {X : Space} {U V W : X.left.Opens}

/-- Test on f dx₁ ∧ ... ∧ dx_q on every subopen. -/
abbrev Test (X : Space) (U : X.left.Opens) (q : ℕ) :=
  ∀ V : Set.Iic U, R X V.val → (Fin q → R X V.val) → R X V.val

def cut (h : V ≤ U) : Test X U q →+ Test X V q where
  toFun s W := s ⟨W.val, W.property.trans h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def post (P : Op X U) : AddMonoid.End (Test X U q) where
  toFun s V f x := P V (s V f x)
  map_zero' := by funext V f x; exact map_zero (P V)
  map_add' s t := by funext V f x; exact map_add (P V) _ _

def wedge (v : Fin q → Op X U) : Test X U q :=
  fun V f x => f * (jac (fun i => v i V) x).det

def boundary (q : ℕ) : Test X U (q+1) →+ Test X U q where
  toFun s V f x := s V 1 (Fin.cons f x)
  map_zero' := rfl
  map_add' _ _ := rfl

def evaluate : Test X U 0 →+ R X U where
  toFun s := s ⟨U,show U ≤ U from le_rfl⟩ 1 Fin.elim0
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cut_post (h : V ≤ U) (P : Op X U) (s : Test X U q) :
    cut h (post P s) = post (res h P) (cut h s) := rfl

lemma cut_wedge (h : V ≤ U) (v : Fin q → Op X U) :
    cut h (wedge v) = wedge (fun i => res h (v i)) := rfl

lemma cut_boundary (h : V ≤ U) (s : Test X U (q+1)) :
    cut h (boundary q s) = boundary q (cut h s) := rfl

lemma boundary_post (P : Op X U) (s : Test X U (q+1)) :
    boundary q (post P s) = post P (boundary q s) := rfl

lemma wedge_repeat (v : Fin q → Op X U) (i j : Fin q) (h : i ≠ j) (e : v i = v j) :
    wedge v = 0 := by
  funext V f x
  unfold wedge
  rw [det_zero_of_row_eq h (by funext k; simp [jac, e]), mul_zero]
  rfl

lemma wedge_update (v : Fin q → Op X U) (i : Fin q) (A : Op X U) (V : Set.Iic U)
    (f : R X V.val) (x : Fin q → R X V.val) :
    wedge (Function.update v i A) V f x =
    f * ((jac (fun k => v k V) x).updateRow i (A V ∘ x)).det := by
  unfold wedge
  congr 2
  ext k l
  by_cases e : k = i
  · subst k; simp [jac]
  · simp [jac,e]

lemma wedge_add (v : Fin q → Op X U) (i : Fin q) (A : Op X U) :
    wedge (Function.update v i (v i + A)) = wedge v + wedge (Function.update v i A) := by
  funext V f x
  simp only [Pi.add_apply, wedge_update]
  let J := jac (fun k => v k V) x
  rw [show (v i V + A V) ∘ x = J i + (A V ∘ x) from rfl, det_updateRow_add,
    show J = jac (fun k => v k V) x from rfl, updateRow_eq_self, mul_add]
  rfl

lemma wedge_mul (v : Fin q → Op X U) (i : Fin q) (a : R X U) :
    wedge (Function.update v i (mult a * v i)) = post (mult a) (wedge v) := by
  funext V f x
  rw [wedge_update, show (mult a * v i) V ∘ x =
    rs V.property a • (jac (fun k => v k V) x) i from rfl,
    det_updateRow_smul, updateRow_eq_self, mul_left_comm]
  rfl

lemma boundary_twice (v : Fin (q+2) → Op X U) (hv : ∀ i, AlgebraicField (v i)) :
    boundary q (boundary (q+1) (wedge v)) = 0 := by
  funext V f x
  change (1 : R X V.val) * (jac (fun i => v i V) (Fin.cons 1 (Fin.cons f x))).det = 0
  rw [det_eq_zero_of_column_eq_zero 0, mul_zero]
  intro i
  simp only [jac, of_apply, Fin.cons_zero]
  exact kill_one _ ((hv i).2 V.val V.property)

lemma evaluate_wedge (P : Op X U) :
    evaluate (post P (wedge Fin.elim0)) = topEv U P 1 := by
  change topEv U P (1 * (jac _ _).det) = _
  rw [det_isEmpty, one_mul]

lemma boundary_one (v : Fin 1 → Op X U) :
    boundary 0 (wedge v) = post (v 0) (wedge Fin.elim0) := by
  funext V f x
  change (1 : R X V.val) * (jac (fun i => v i V) (Fin.cons f x)).det =
    v 0 V (wedge Fin.elim0 V f x)
  simp [wedge, det_unique, jac, show (default : Fin 1) = 0 from rfl]

lemma boundary_formula (v : Fin (q+2) → Op X U) (hv : ∀ i, AlgebraicField (v i)) :
    boundary (q+1) (wedge v) =
      (∑ i, (-1 : ℤ)^i.val • post (v i) (wedge (v ∘ i.succAbove))) +
      ∑ i : Fin (q+2), ∑ j : Fin (q+1),
        if i < i.succAbove j then
          (-1 : ℤ)^(i.val + (i.succAbove j).val) •
            wedge (Fin.cons (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
              (v ∘ i.succAbove ∘ j.succAbove))
        else 0 := by
  funext V f x
  simp only [Pi.add_apply, Finset.sum_apply, ite_apply, Pi.zero_apply, Pi.smul_apply]
  simp only [ zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  change 1 * (jac (fun i => v i V) (Fin.cons f x)).det = _
  rw [one_mul, jac_formula _ (fun i => (hv i).2 V.val V.property)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · unfold wedge
    congr 4
    funext k
    cases k using Fin.cases <;> simp only [Fin.cons_succ, Fin.cons_zero] <;> rfl
  · rfl

lemma field_tangent {P : Op X U} : AlgebraicField P ↔ tangent P := by
  unfold AlgebraicField tangent
  apply and_congr_right
  intro _
  constructor <;> intro h V k a b <;> rw [h] <;> ring

lemma field_bracket {P Q : Op X U} (p : AlgebraicField P) (r : AlgebraicField Q) :
    AlgebraicField (P*Q-Q*P) := by
  refine ⟨?_,?_⟩
  · have e := seBin p.1 r.1
    have g := seBin r.1 p.1
    exact (seBin e.2.2 g.2.2).1
  intro V h a b
  let D := P ⟨V,h⟩
  let E := Q ⟨V,h⟩
  change D (E (a*b)) - E (D (a*b)) = (D (E a) - E (D a))*b + a*(D (E b) - E (D b))
  have d : ∀ x y, D (x*y) = D x * y + x * D y := p.2 V h
  have e : ∀ x y, E (x*y) = E x * y + x * E y := r.2 V h
  simp only [d,e,map_add]
  ring

/-- Finite sums of D-multiples of decomposable sections. -/
def spanD (X : Space) (U : X.left.Opens) (q : ℕ) : AddSubgroup (Test X U q) :=
  AddSubgroup.closure {s | ∃ (P : Op X U) (v : Fin q → Op X U),
    P ∈ operators X U ∧ (∀ i, AlgebraicField (v i)) ∧ s = post P (wedge v)}

lemma gen_mem {P : Op X U} (hp : P ∈ operators X U) {v : Fin q → Op X U}
    (hv : ∀ i, AlgebraicField (v i)) : post P (wedge v) ∈ spanD X U q :=
  AddSubgroup.subset_closure ⟨P,v,hp,hv,rfl⟩

lemma one_mem : (1 : Op X U) ∈ operators X U := by
  have e : mult (1 : R X U) = (1 : Op X U) := by
    funext V
    apply AddMonoidHom.ext
    intro f
    change rs V.property 1 * f = f
    rw [map_one,one_mul]
  rw [← e]
  exact ⟨0, fNat.mpr (fMult _)⟩

lemma wedge_mem {v : Fin q → Op X U} (hv : ∀ i, AlgebraicField (v i)) :
    wedge v ∈ spanD X U q := gen_mem one_mem hv

lemma prod_mem {P Q : Op X U} (p : P ∈ operators X U) (r : Q ∈ operators X U) :
    P * Q ∈ operators X U := by
  obtain ⟨m,hm⟩ := p
  obtain ⟨n,hn⟩ := r
  exact ⟨m+n,fNat.mpr (fProd (fNat.mp hm) (fNat.mp hn))⟩

lemma restrict_mem (h : V ≤ U) {P : Op X U} (p : P ∈ operators X U) :
    res h P ∈ operators X V := by
  obtain ⟨m,hm⟩ := p
  exact ⟨m,fNat.mpr (fRes h (fNat.mp hm))⟩

lemma span_induction {C : Test X U q → Prop} {s : Test X U q} (hs : s ∈ spanD X U q)
    (gen : ∀ P : Op X U, P ∈ operators X U → ∀ v : Fin q → Op X U,
      (∀ i, AlgebraicField (v i)) → C (post P (wedge v)))
    (zero : C 0) (add : ∀ a b, C a → C b → C (a+b)) (neg : ∀ a, C a → C (-a)) :
    C s := by
  induction hs using AddSubgroup.closure_induction with
  | mem s h => obtain ⟨P,v,p,hv,rfl⟩ := h; exact gen P p v hv
  | zero => exact zero
  | add a b _ _ ha hb => exact add a b ha hb
  | neg a _ ha => exact neg a ha

lemma map_span {G : Type} [AddCommGroup G] (L : Test X U q →+ G) (H : AddSubgroup G)
    (gen : ∀ P : Op X U, P ∈ operators X U → ∀ v : Fin q → Op X U,
      (∀ i, AlgebraicField (v i)) → L (post P (wedge v)) ∈ H)
    {s : Test X U q} (hs : s ∈ spanD X U q) : L s ∈ H := by
  apply span_induction (C := fun t => L t ∈ H) hs gen
  · rw [map_zero]; exact H.zero_mem
  · intro a b ha hb; rw [map_add]; exact H.add_mem ha hb
  · intro a ha; rw [map_neg]; exact H.neg_mem ha

lemma post_span {P : Op X U} (p : P ∈ operators X U) {s : Test X U q}
    (hs : s ∈ spanD X U q) : post P s ∈ spanD X U q := by
  apply map_span (post P) _ _ hs
  intro Q r v hv
  exact gen_mem (prod_mem p r) hv

lemma cut_span (h : V ≤ U) {s : Test X U q} (hs : s ∈ spanD X U q) :
    cut h s ∈ spanD X V q := by
  apply map_span (cut h) _ _ hs
  intro P p v hv
  rw [cut_post, cut_wedge]
  exact gen_mem (restrict_mem h p) (fun i => field_tangent.mpr
    (tanRes h (field_tangent.mp (hv i))))

lemma boundary_span {s : Test X U (q+1)} (hs : s ∈ spanD X U (q+1)) :
    boundary q s ∈ spanD X U q := by
  apply map_span (boundary q) _ _ hs
  intro P p v hv
  rw [boundary_post]
  apply post_span p
  cases q with
  | zero =>
    rw [boundary_one]
    exact gen_mem ⟨1,fNat.mpr (fDer (field_tangent.mp (hv 0)))⟩ (fun i => Fin.elim0 i)
  | succ q =>
    rw [boundary_formula v hv]
    apply AddSubgroup.add_mem
    · apply AddSubgroup.sum_mem
      intro i _
      apply AddSubgroup.zsmul_mem
      exact gen_mem ⟨1,fNat.mpr (fDer (field_tangent.mp (hv i)))⟩ (fun j => hv _)
    apply AddSubgroup.sum_mem
    intro i _
    apply AddSubgroup.sum_mem
    intro j _
    split
    · apply AddSubgroup.zsmul_mem
      apply wedge_mem
      intro k
      cases k using Fin.cases
      · rw [Fin.cons_zero]; exact field_bracket (hv _) (hv _)
      · rw [Fin.cons_succ]; exact hv _
    · exact AddSubgroup.zero_mem _

lemma square_span {s : Test X U (q+2)} (hs : s ∈ spanD X U (q+2)) :
    boundary q (boundary (q+1) s) = 0 := by
  apply span_induction (C := fun t => boundary q (boundary (q+1) t) = 0) hs
  · intro P _ v hv
    rw [boundary_post, boundary_post, boundary_twice v hv, map_zero]
  · simp
  · intro a b ha hb; rw [map_add, map_add, ha, hb, add_zero]
  · intro a ha; rw [map_neg, map_neg, ha, neg_zero]

lemma evaluate_boundary_span {s : Test X U 1} (hs : s ∈ spanD X U 1) :
    evaluate (boundary 0 s) = 0 := by
  apply span_induction (C := fun t => evaluate (boundary 0 t) = 0) hs
  · intro P _ v hv
    rw [boundary_post, boundary_one]
    change evaluate (post (P * v 0) (wedge Fin.elim0)) = 0
    rw [evaluate_wedge]
    change topEv U P (topEv U (v 0) 1) = 0
    rw [kill_one (topEv U (v 0)) ((hv 0).2 U le_rfl), map_zero]
  · simp
  · intro a b ha hb; rw [map_add, map_add, ha, hb, add_zero]
  · intro a ha; rw [map_neg, map_neg, ha, neg_zero]

def CompatibleTest (s : Test X U q) : Prop :=
  ∀ V (h : V ≤ U) W (k : W ≤ V) f x, rs k (s ⟨V,h⟩ f x) =
    s ⟨W,k.trans h⟩ (rs k f) (rs k ∘ x)

lemma post_compatible {s : Test X U q} (hs : CompatibleTest s) {P : Op X U}
    (p : SheafEnd P) : CompatibleTest (post P s) := by
  intro V h W k f x
  change rs k (P ⟨V,h⟩ (s ⟨V,h⟩ f x)) = P ⟨W,k.trans h⟩ _
  rw [show rs k (P ⟨V,h⟩ (s ⟨V,h⟩ f x)) = P ⟨W,k.trans h⟩ (rs k _) from
    (p V h _).2 W k, hs V h W k]

lemma wedge_compatible {v : Fin q → Op X U} (hv : ∀ i, AlgebraicField (v i)) :
    CompatibleTest (wedge v) := by
  intro V h W k f x
  unfold wedge
  rw [map_mul, RingHom.map_det]
  congr 2
  ext i j
  exact ((hv i).1 V h (x j)).2 W k

lemma boundary_compatible {s : Test X U (q+1)} (hs : CompatibleTest s) :
    CompatibleTest (boundary q s) := by
  intro V h W k f x
  change rs k (s ⟨V,h⟩ 1 (Fin.cons f x)) = s ⟨W,k.trans h⟩ 1 _
  rw [hs V h W k, map_one]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

def localD (X : Space) (U : X.left.Opens) (q : ℕ) : AddSubgroup (Test X U q) where
  carrier := {s | CompatibleTest s ∧ ∀ z ∈ U, ∃ V, ∃ h : V ≤ U,
    z ∈ V ∧ cut h s ∈ spanD X V q}
  zero_mem' := by
    refine ⟨fun V h W k f x => map_zero _,fun z hz => ⟨U,le_rfl,hz,?_⟩⟩
    rw [map_zero]; exact AddSubgroup.zero_mem _
  add_mem' := by
    rintro s t ⟨a,b⟩ ⟨c,d⟩
    constructor
    · intro V h W k f x
      simp only [Pi.add_apply,map_add,a V h W k,c V h W k]
    intro z hz
    obtain ⟨V,h,hzv,hv⟩ := b z hz
    obtain ⟨W,k,hzw,hw⟩ := d z hz
    refine ⟨V ⊓ W,inf_le_left.trans h,⟨hzv,hzw⟩,?_⟩
    rw [map_add]
    exact AddSubgroup.add_mem _ (cut_span (show V ⊓ W ≤ V from inf_le_left) hv)
      (cut_span (show V ⊓ W ≤ W from inf_le_right) hw)
  neg_mem' := by
    rintro s ⟨a,b⟩
    constructor
    · intro V h W k f x
      simp only [Pi.neg_apply,map_neg,a V h W k]
    intro z hz
    obtain ⟨V,h,hzv,hv⟩ := b z hz
    exact ⟨V,h,hzv,by rw [map_neg]; exact AddSubgroup.neg_mem _ hv⟩

lemma local_cut (h : V ≤ U) {s : Test X U q} (hs : s ∈ localD X U q) :
    cut h s ∈ localD X V q := by
  refine ⟨fun W k => hs.1 W (k.trans h),?_⟩
  intro z hz
  obtain ⟨W,k,hzw,hw⟩ := hs.2 z (h hz)
  exact ⟨V ⊓ W,inf_le_left,⟨hz,hzw⟩,cut_span (show V ⊓ W ≤ W from inf_le_right) hw⟩

lemma local_post {P : Op X U} (p : P ∈ operators X U) {s : Test X U q}
    (hs : s ∈ localD X U q) : post P s ∈ localD X U q := by
  refine ⟨post_compatible hs.1 p.choose_spec.1,?_⟩
  intro z hz
  obtain ⟨V,h,hzv,hv⟩ := hs.2 z hz
  exact ⟨V,h,hzv,post_span (restrict_mem h p) hv⟩

lemma local_boundary {s : Test X U (q+1)} (hs : s ∈ localD X U (q+1)) :
    boundary q s ∈ localD X U q := by
  refine ⟨boundary_compatible hs.1,?_⟩
  intro z hz
  obtain ⟨V,h,hzv,hv⟩ := hs.2 z hz
  exact ⟨V,h,hzv,boundary_span hv⟩

lemma local_wedge {v : Fin q → Op X U} (hv : ∀ i, AlgebraicField (v i)) :
    wedge v ∈ localD X U q :=
  ⟨wedge_compatible hv,fun _ hz => ⟨U,le_rfl,hz,wedge_mem hv⟩⟩


variable {ι : Type} {O : ι → X.left.Opens}

lemma cut_cover (O : ι → X.left.Opens) (h : U ≤ iSup O) :
    U ≤ ⨆ i, U ⊓ O i := by
  intro z hz
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h hz)
  exact Opens.mem_iSup.mpr ⟨i,hz,hi⟩

lemma eq_cover (h : U ≤ iSup O) {a b : R X U}
    (e : ∀ i W (k : W ≤ U), W ≤ O i → rs k a = rs k b) : a = b :=
  X.left.sheaf.eq_of_locally_eq' (fun i => U ⊓ O i) U (fun _ => homOfLE inf_le_left)
    (cut_cover O h) a b (fun i => e i _ _ inf_le_right)

lemma test_ext_cover (h : U ≤ iSup O) {s t : Test X U q}
    (a : CompatibleTest s) (b : CompatibleTest t)
    (e : ∀ i W (k : W ≤ U), W ≤ O i → cut k s = cut k t) : s = t := by
  funext V f x
  apply eq_cover (V.property.trans h)
  intro i W k l
  rw [a V.val V.property W k, b V.val V.property W k]
  exact congrArg (fun u : Test X W q => u ⟨W,show W ≤ W from le_rfl⟩ (rs k f) (rs k ∘ x))
    (e i W (k.trans V.property) l)

section Glue
variable (s : ∀ i, ↥(localD X (O i) q))
  (c : ∀ i j, cut (show O i ⊓ O j ≤ O i from inf_le_left) (s i).val =
    cut inf_le_right (s j).val)

include c in
lemma agree (i j : ι) (k : U ≤ O i) (l : U ≤ O j) (f : R X U) (x : Fin q → R X U) :
    (s i).val ⟨U,k⟩ f x = (s j).val ⟨U,l⟩ f x :=
  congrArg (fun u : Test X (O i ⊓ O j) q => u ⟨U,le_inf k l⟩ f x) (c i j)

include c in
lemma glue_value (h : U ≤ iSup O) (f : R X U) (x : Fin q → R X U) :
    ∃ a : R X U, ∀ i W (k : W ≤ U) (l : W ≤ O i),
      rs k a = (s i).val ⟨W,l⟩ (rs k f) (rs k ∘ x) := by
  let F := fun i W (k : W ≤ U) (l : W ≤ O i) =>
    (s i).val ⟨W,l⟩ (rs k f) (rs k ∘ x)
  have nat (i V) (k : V ≤ U) (l : V ≤ O i) (W) (m : W ≤ V) :
      rs m (F i V k l) = F i W (m.trans k) (m.trans l) := by
    unfold F
    rw [(s i).property.1 V l W m, transRs]
    rw [show rs m ∘ rs k ∘ x = rs (m.trans k) ∘ x from funext fun j => transRs m k (x j)]
  let g := fun i => F i (U ⊓ O i) inf_le_left inf_le_right
  have comp : TopCat.Presheaf.IsCompatible X.left.presheaf (fun i => U ⊓ O i) g := by
    intro i j
    change rs (show (U ⊓ O i) ⊓ (U ⊓ O j) ≤ U ⊓ O i from inf_le_left) (g i) =
      rs inf_le_right (g j)
    unfold g
    rw [nat,nat]
    exact agree s c i j _ _ _ _
  obtain ⟨a,ha,_⟩ := X.left.sheaf.existsUnique_gluing' (fun i => U ⊓ O i) U
    (fun _ => homOfLE inf_le_left) (cut_cover O h) g comp
  refine ⟨a,fun i W k l => ?_⟩
  have e : rs (show U ⊓ O i ≤ U from inf_le_left) a = g i := ha i
  have d := congrArg (rs (le_inf k l)) e
  unfold g at d
  rw [transRs,nat] at d
  exact d

include c in
lemma glue_sections :
    ∃! t : ↥(localD X (iSup O) q), ∀ i, cut (le_iSup O i) t.val = (s i).val := by
  let u : Test X (iSup O) q := fun V f x => (glue_value s c V.property f x).choose
  have spec (V) (h : V ≤ iSup O) (f : R X V) (x : Fin q → R X V) (i W)
      (k : W ≤ V) (l : W ≤ O i) :
      rs k (u ⟨V,h⟩ f x) = (s i).val ⟨W,l⟩ (rs k f) (rs k ∘ x) :=
    (glue_value s c h f x).choose_spec i W k l
  have loc (i) : cut (le_iSup O i) u = (s i).val := by
    funext V f x
    have e := spec V.val (V.property.trans (le_iSup O i)) f x i V.val le_rfl V.property
    rw [rsId,rsId,show rs (le_refl V.val) ∘ x = x from funext fun j => rsId (x j)] at e
    exact e
  have good : u ∈ localD X (iSup O) q := by
    constructor
    · intro V h W k f x
      apply eq_cover (k.trans h)
      intro i Z m l
      rw [transRs,spec V h _ _ i _ _ l,spec W (k.trans h) _ _ i _ _ l,transRs]
      rw [show rs m ∘ rs k ∘ x = rs (m.trans k) ∘ x from funext fun j => transRs m k (x j)]
    intro z hz
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hz
    obtain ⟨V,k,hv,d⟩ := (s i).property.2 z hi
    rw [← loc i] at d
    exact ⟨V,k.trans (le_iSup O i),hv,d⟩
  refine ⟨⟨u,good⟩,loc,fun t ht => Subtype.ext ?_⟩
  apply test_ext_cover (le_refl (iSup O)) t.property.1 good.1
  intro i W k l
  exact congrArg (cut (q := q) l) ((ht i).trans (loc i).symm)

end Glue

lemma valid_mult (a : R X U) : mult a ∈ operators X U := ⟨0,fNat.mpr (fMult a)⟩

def operate (q : ℕ) (P : Op X U) : AddMonoid.End ↥(localD X U q) := by
  classical
  exact if p : P ∈ operators X U then
    { toFun := fun s => ⟨post P s.val,local_post p s.property⟩
      map_zero' := Subtype.ext (map_zero (post P))
      map_add' := fun s t => Subtype.ext (map_add (post P) s.val t.val) }
    else 0

lemma operate_val {P : Op X U} (p : P ∈ operators X U) (s : ↥(localD X U q)) :
    (operate q P s).val = post P s.val := by
  unfold operate
  rw [dite_eq_left p]
  rfl

instance localModule (X : Space) (U : X.left.Opens) (q : ℕ) :
    Module (R X U) ↥(localD X U q) where
  smul a s := ⟨post (mult a) s.val, local_post (valid_mult a) s.property⟩
  one_smul s := by
    apply Subtype.ext
    funext V f x
    change rs V.property 1 * s.val V f x = _
    rw [map_one,one_mul]
  mul_smul a b s := by
    apply Subtype.ext
    funext V f x
    change rs V.property (a*b) * s.val V f x = rs V.property a * (rs V.property b * _)
    rw [map_mul,mul_assoc]
  smul_zero a := Subtype.ext (map_zero (post (mult a)))
  smul_add a s t := Subtype.ext (map_add (post (mult a)) s.val t.val)
  add_smul a b s := by
    apply Subtype.ext
    funext V f x
    change rs V.property (a+b) * s.val V f x =
      rs V.property a * s.val V f x + rs V.property b * s.val V f x
    rw [map_add,add_mul]
  zero_smul s := by
    apply Subtype.ext
    funext V f x
    change rs V.property 0 * s.val V f x = 0
    rw [map_zero,zero_mul]

def pre (X : Space) (q : ℕ) : X.left.PresheafOfModules where
  obj U := ModuleCat.of (R X U.unop) ↥(localD X U.unop q)
  map {U V} g := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (rs g.unop.le)).obj (ModuleCat.of (R X V.unop) ↥(localD X V.unop q)))
    { toFun := fun s => ⟨cut g.unop.le s.val,local_cut _ s.property⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := by
        intro a s
        apply Subtype.ext
        funext W f x
        change rs (W.property.trans g.unop.le) a * _ = rs W.property (rs g.unop.le a) * _
        rw [transRs]
        rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf (X : Space) (q : ℕ) : X.left.Modules := by
  refine ⟨pre X q, ?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := X.left.toTopCat)
    (pre X q).presheaf).mpr
  intro ι O s c
  obtain ⟨t,ht,uniq⟩ := glue_sections (O := O) (q := q) s
    (fun i j => congrArg Subtype.val (c i j))
  refine ⟨t,fun i => Subtype.ext (ht i),fun u hu => uniq u (fun i => ?_)⟩
  exact congrArg Subtype.val (hu i)

lemma plus_mem {P Q : Op X U} (p : P ∈ operators X U) (r : Q ∈ operators X U) :
    P + Q ∈ operators X U := by
  obtain ⟨m,hm⟩ := p
  obtain ⟨n,hn⟩ := r
  exact ⟨m+n,fNat.mpr (fBin (fMono (fNat.mp hm) (by omega : m+1 ≤ m+n+1))
    (fMono (fNat.mp hn) (by omega))).2⟩

def term (X : Space) (q : ℕ) : LeftModule X where
  M := sheaf X q
  act := operate q
  outside P p := by unfold operate; rw [dite_eq_right p]
  add P Q p r := by
    apply AddMonoidHom.ext
    intro s
    apply Subtype.ext
    change (operate q (P+Q) s).val = (operate q P s).val + (operate q Q s).val
    rw [operate_val (plus_mem p r),operate_val p,operate_val r]
    rfl
  comp P Q p r := by
    apply AddMonoidHom.ext
    intro s
    apply Subtype.ext
    change (operate q (P*Q) s).val = (operate q P (operate q Q s)).val
    rw [operate_val (prod_mem p r),operate_val p,operate_val r]
    rfl
  functions f s := Subtype.ext (operate_val (valid_mult f) s)
  natural h P p s := by
    apply Subtype.ext
    change cut h (operate q P s).val =
      (operate q (res h P) ⟨cut h s.val,local_cut h s.property⟩).val
    rw [operate_val p,operate_val (restrict_mem h p)]
    rfl

def pureTest (X : Space) : Pure (term X) := by
  classical
  intro U q v
  exact if h : ∀ i, AlgebraicField (v i) then
    (⟨wedge v, local_wedge h⟩ : ↥(localD X U q)) else 0

def diff (X : Space) (q : ℕ) (U : X.left.Opens) :
    Sections (term X (q+1)) U →+ Sections (term X q) U :=
  { toFun := fun s => (⟨boundary q s.val,local_boundary s.property⟩ : ↥(localD X U q))
    map_zero' := Subtype.ext rfl
    map_add' := fun _ _ => Subtype.ext rfl }

def aug (X : Space) (U : X.left.Opens) : Sections (term X 0) U →+ R X U :=
  evaluate.comp (localD X U 0).subtype

def raw : Sections (term X q) U →+ Test X U q := (localD X U q).subtype

lemma raw_inj : Function.Injective (raw (X := X) (U := U) (q := q)) :=
  fun _ _ e => Subtype.ext e

lemma raw_pure {v : Fin q → Op X U} (hv : ∀ i, AlgebraicField (v i)) :
    raw (pureTest X v) = wedge v := by
  unfold pureTest
  rw [dite_eq_left hv]
  rfl

lemma raw_action {P : Op X U} (p : P ∈ operators X U) (s : Sections (term X q) U) :
    raw ((term X q).act P s) = post P (raw s) := operate_val p s

lemma raw_rest (h : V ≤ U) (s : Sections (term X q) U) :
    raw (rest (term X q) h s) = cut h (raw s) := rfl

lemma raw_diff (s : Sections (term X (q+1)) U) :
    raw (diff X q U s) = boundary q (raw s) := rfl

lemma raw_mem (s : Sections (term X q) U) : raw s ∈ localD X U q := s.property

lemma aug_natural (h : V ≤ U) (s : Sections (term X 0) U) :
    rs h (aug X U s) = aug X V (rest (term X 0) h s) := by
  have e := (raw_mem s).1 U le_rfl V h 1 Fin.elim0
  rw [map_one,show rs h ∘ (Fin.elim0 : Fin 0 → R X U) = Fin.elim0 from
    funext fun i => Fin.elim0 i] at e
  exact e

lemma square (s : Sections (term X (q+2)) U) : diff X q U (diff X (q+1) U s) = 0 := by
  apply raw_inj
  rw [map_zero]
  choose O k hz ho using (show ∀ z : ↥U, ∃ V, ∃ h : V ≤ U,
      z.val ∈ V ∧ cut h (raw s) ∈ spanD X V (q+2) from fun z => (raw_mem s).2 z.val z.property)
  have h : U ≤ iSup O := fun z h => Opens.mem_iSup.mpr ⟨⟨z,h⟩,hz _⟩
  apply test_ext_cover h (raw_mem _).1 (show (0 : Test X U q) ∈ localD X U q from
    AddSubgroup.zero_mem _).1
  intro i W m l
  rw [map_zero,raw_diff,raw_diff,cut_boundary,cut_boundary]
  exact square_span (cut_span l (ho i))

lemma aug_diff (s : Sections (term X 1) U) : aug X U (diff X 0 U s) = 0 := by
  choose O k hz ho using (show ∀ z : ↥U, ∃ V, ∃ h : V ≤ U,
      z.val ∈ V ∧ cut h (raw s) ∈ spanD X V 1 from fun z => (raw_mem s).2 z.val z.property)
  have h : U ≤ iSup O := fun z h => Opens.mem_iSup.mpr ⟨⟨z,h⟩,hz _⟩
  apply eq_cover h
  intro i W m l
  rw [aug_natural,map_zero]
  exact evaluate_boundary_span (cut_span l (ho i))

end GeoVolumeTwo.SpencerAlgTerms

namespace GeoVolumeTwo.SpencerAlgTerms
open GeoVolumeTwo.Differential AnalyticD DOP01
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {U V W : X.left.Opens} {n q : ℕ}

lemma field_sum {P Q : Op X U} (p : AlgebraicField P) (r : AlgebraicField Q) :
    AlgebraicField (P+Q) := by
  refine ⟨(seBin p.1 r.1).2.1,?_⟩
  intro V h a b
  change P ⟨V,h⟩ (a*b) + Q ⟨V,h⟩ (a*b) =
    (P ⟨V,h⟩ a + Q ⟨V,h⟩ a)*b + a*(P ⟨V,h⟩ b + Q ⟨V,h⟩ b)
  rw [p.2,r.2]
  ring

lemma field_mul (f : R X U) {P : Op X U} (p : AlgebraicField P) :
    AlgebraicField (mult f * P) := by
  refine ⟨(seBin (seMult f) p.1).2.2,?_⟩
  intro V h a b
  change rs h f * P ⟨V,h⟩ (a*b) =
    rs h f * P ⟨V,h⟩ a*b + a*(rs h f * P ⟨V,h⟩ b)
  rw [p.2]
  ring

lemma field_update {v : Fin q → Op X U} (hv : ∀ i, AlgebraicField (v i)) (i : Fin q)
    {P : Op X U} (p : AlgebraicField P) : ∀ j, AlgebraicField (Function.update v i P j) :=
  fun j => by by_cases e : j = i <;> simp [e,p,hv]

lemma field_valid {P : Op X U} (p : AlgebraicField P) : P ∈ operators X U :=
  ⟨1,fNat.mpr (fDer (field_tangent.mp p))⟩

lemma formula (v : Fin (q+1) → Op X U) (hv : ∀ i, AlgebraicField (v i)) :
    diff X q U (pureTest X v) =
      (∑ i, (-1 : ℤ)^i.val • (term X q).act (v i) (pureTest X (v ∘ i.succAbove))) +
        brackets (term X) (pureTest X) v := by
  apply raw_inj
  rw [raw_diff,raw_pure hv,map_add,map_sum]
  have e (i : Fin (q+1)) :
      raw ((-1 : ℤ)^i.val • (term X q).act (v i) (pureTest X (v ∘ i.succAbove))) =
      (-1 : ℤ)^i.val • post (v i) (wedge (v ∘ i.succAbove)) := by
    rw [map_zsmul,raw_action (field_valid (hv i)),raw_pure (v := v ∘ i.succAbove) (fun j => hv (i.succAbove j))]
  simp only [e]
  cases q with
  | zero =>
    rw [boundary_one,brackets,map_zero,add_zero,Fin.sum_univ_one,Fin.val_zero,pow_zero,
      one_smul,show v ∘ (0 : Fin 1).succAbove = Fin.elim0 from funext fun i => Fin.elim0 i]
  | succ q =>
    rw [boundary_formula v hv,brackets,map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rw [map_zsmul,raw_pure]
      intro k
      cases k using Fin.cases
      · rw [Fin.cons_zero]; exact field_bracket (hv _) (hv _)
      · rw [Fin.cons_succ]; exact hv _
    · rw [map_zero]

lemma aug_evaluate (P : Op X U) (p : P ∈ operators X U) :
    aug X U ((term X 0).act P (pureTest X Fin.elim0)) = topEv U P 1 := by
  change evaluate (raw _) = _
  rw [raw_action p,raw_pure (fun i => Fin.elim0 i),evaluate_wedge]

open Classical in
def FreeOn (b : Fin n → Op X U) : Prop :=
  ∀ q (s : Sections (term X q) U), ∃! c : (Fin q ↪o Fin n) → Op X U,
    (∀ I, c I ∈ operators X U) ∧ s = ∑ I, (term X q).act (c I) (pureTest X (b ∘ I))

lemma assemble (free : ∀ (X : Space) (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom → ∀ U (b : Fin n → Op X U), Stable b → FreeOn b) :
    construction := by
  classical
  intro X n hv hs _
  refine ⟨term X,pureTest X,diff X,aug X,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro U V h q v p
    apply raw_inj
    rw [raw_rest,raw_pure p,cut_wedge,raw_pure]
    exact fun i => field_tangent.mpr (tanRes h (field_tangent.mp (p i)))
  · intro U q v p i j e r
    apply raw_inj
    rw [raw_pure p,wedge_repeat v i j e r,map_zero]
  · intro U q v p i A a
    apply raw_inj
    rw [map_add,raw_pure p,raw_pure (field_update p i a),
      raw_pure (field_update p i (field_sum (p i) a)),wedge_add]
  · intro U q v p i f
    apply raw_inj
    rw [raw_pure (field_update p i (field_mul f (p i))),raw_action (valid_mult f),
      raw_pure p,wedge_mul]
  · exact fun v p => formula v p
  · intro q U A p s
    apply raw_inj
    rw [raw_diff,raw_action p,raw_action p,raw_diff,boundary_post]
  · intro q U V h s
    rfl
  · exact fun _ A p => aug_evaluate A p
  · intro U A p s
    change evaluate (raw _) = _
    rw [raw_action p]
    rfl
  · exact fun _ _ h s => aug_natural h s
  · intro U f
    refine ⟨(term X 0).act (mult f) (pureTest X Fin.elim0),?_⟩
    rw [aug_evaluate _ (valid_mult f),topMult,mul_one]
  · exact fun _ _ s => square s
  · exact fun _ s => aug_diff s
  · intro U b p V h
    exact free X n hv hs V (fun i => res h (b i)) (fun W k => p W (k.trans h))

end GeoVolumeTwo.SpencerAlgTerms

namespace GeoVolumeTwo.SpencerAlgTerms
open GeoVolumeTwo.Differential AnalyticD DOP01
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {U V W : X.left.Opens} {n q : ℕ}

open Classical
abbrev Ix (n q : ℕ) := Fin q ↪o Fin n

def series (b : Fin n → Op X U) (c : Ix n q → Op X U) : Test X U q :=
  ∑ I, post (c I) (wedge (b ∘ I))

lemma series_add (b : Fin n → Op X U) (c d : Ix n q → Op X U) :
    series b (c+d) = series b c + series b d := by
  unfold series
  rw [← Finset.sum_add_distrib]
  rfl

lemma series_neg (b : Fin n → Op X U) (c : Ix n q → Op X U) :
    series b (-c) = -series b c := by
  unfold series
  rw [← Finset.sum_neg_distrib]
  rfl

lemma zero_valid : (0 : Op X U) ∈ operators X U := ⟨0,fNat.mpr (fZero _)⟩

lemma neg_valid {P : Op X U} (p : P ∈ operators X U) : -P ∈ operators X U := by
  obtain ⟨m,h⟩ := p
  rw [← zero_sub]
  exact ⟨m,fNat.mpr (fBin (fZero _) (fNat.mp h)).1⟩

def generated (b : Fin n → Op X U) (q : ℕ) : AddSubgroup (Test X U q) where
  carrier := {s | ∃ c : Ix n q → Op X U, (∀ I, c I ∈ operators X U) ∧ series b c = s}
  zero_mem' := ⟨0,fun _ => zero_valid,by
    unfold series
    exact Finset.sum_eq_zero fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨c,p,rfl⟩ ⟨d,r,rfl⟩
    exact ⟨c+d,fun i => plus_mem (p i) (r i),series_add b c d⟩
  neg_mem' := by
    rintro _ ⟨c,p,rfl⟩
    exact ⟨-c,fun i => neg_valid (p i),series_neg b c⟩

lemma post_generated {b : Fin n → Op X U} {P : Op X U} (p : P ∈ operators X U)
    {s : Test X U q} (hs : s ∈ generated b q) : post P s ∈ generated b q := by
  obtain ⟨c,r,rfl⟩ := hs
  refine ⟨fun i => P * c i, fun i => prod_mem p (r i), ?_⟩
  unfold series
  rw [map_sum]
  rfl

lemma wedge_index (b : Fin n → Op X U) (I : Ix n q) :
    wedge (b ∘ I) ∈ generated b q := by
  refine ⟨fun J => if J = I then 1 else 0, fun J => ?_,?_⟩
  · dsimp only; split
    · exact one_mem
    · exact zero_valid
  unfold series
  rw [Finset.sum_eq_single I]
  · dsimp only; rw [ite_eq_left rfl]
    rfl
  · intro J _ h
    dsimp only; rw [ite_eq_right h]
    rfl
  · simp

lemma wedge_tuple (b : Fin n → Op X U) (v : Fin q → Fin n) :
    wedge (b ∘ v) ∈ generated b q := by
  by_cases h : Function.Injective v
  · let σ := Tuple.sort v
    let I : Ix n q := OrderEmbedding.ofStrictMono (v ∘ σ) ((Tuple.monotone_sort v).strictMono_of_injective
      (h.comp σ.injective))
    let a : R X U := ((Equiv.Perm.sign σ.symm : ℤ) : R X U)
    have e : wedge (b ∘ v) = post (mult a) (wedge (b ∘ I)) := by
      funext V f x
      let A := jac (fun i => b (I i) V) x
      have d : jac (fun i => b (v i) V) x = A.submatrix σ.symm id := by
        ext i j
        change b (v i) V (x j) = b (v (σ (σ.symm i))) V (x j)
        rw [Equiv.apply_symm_apply]
      change f * (jac (fun i => b (v i) V) x).det = rs V.property a * (f * A.det)
      rw [d,det_permute,show rs V.property a = _ from map_intCast (rs V.property)
        (Equiv.Perm.sign σ.symm : ℤ),mul_left_comm]
    rw [e]
    exact post_generated (valid_mult a) (wedge_index b I)
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,ne⟩ := h
  rw [wedge_repeat _ i j ne (by simp [e])]
  exact AddSubgroup.zero_mem _

lemma wedge_update_add (v : Fin q → Op X U) (i : Fin q) (A B : Op X U) :
    wedge (Function.update v i (A+B)) =
    wedge (Function.update v i A) + wedge (Function.update v i B) := by
  simpa using wedge_add (Function.update v i A) i B

lemma wedge_update_mul (v : Fin q → Op X U) (i : Fin q) (a : R X U) (A : Op X U) :
    wedge (Function.update v i (mult a * A)) =
    post (mult a) (wedge (Function.update v i A)) := by
  simpa using wedge_mul (Function.update v i A) i a

lemma wedge_update_sum (v : Fin q → Op X U) (i : Fin q)
    (u : Fin n → Op X U) (t : Finset (Fin n)) :
    wedge (Function.update v i (∑ j ∈ t, u j)) =
      ∑ j ∈ t, wedge (Function.update v i (u j)) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact add_left_cancel (by simpa using
      (wedge_update_add v i 0 0).symm : wedge (Function.update v i 0) +
        wedge (Function.update v i 0) = wedge (Function.update v i 0) + 0)
  | insert j t hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,wedge_update_add,ih]

lemma wedge_generated {b : Fin n → Op X U} (hb : frame b)
    (v : Fin q → Op X U) (hv : ∀ i, AlgebraicField (v i)) : wedge v ∈ generated b q := by
  suffices ∀ t : Finset (Fin q), ∀ w : Fin q → Op X U, (∀ i, AlgebraicField (w i)) →
      (∀ i ∉ t, ∃ j, w i = b j) → wedge w ∈ generated b q from
    this Finset.univ v hv (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro w _ hw
    choose u e using (show ∀ i, ∃ j, w i = b j from fun i => hw i (by simp))
    rw [show w = b ∘ u from funext e]
    exact wedge_tuple b u
  | insert i t hi ih =>
    intro w hw e
    obtain ⟨a,ha,_⟩ := hb.2.2 (w i) (field_tangent.mp (hw i))
    have k := wedge_update_sum w i (fun j => mult (a j) * b j) Finset.univ
    rw [← ha, Function.update_eq_self] at k
    rw [k]
    apply AddSubgroup.sum_mem
    intro j _
    rw [wedge_update_mul]
    apply post_generated (valid_mult _)
    apply ih _ (field_update hw i (field_tangent.mpr (hb.1 j)))
    intro l hl
    by_cases h : l = i
    · exact ⟨j,by simp [h]⟩
    rw [Function.update_of_ne h]
    exact e l (by simp [h,hl])

lemma span_generated {b : Fin n → Op X U} (hb : frame b) {s : Test X U q}
    (hs : s ∈ spanD X U q) : s ∈ generated b q := by
  apply span_induction (C := fun t => t ∈ generated b q) hs
  · intro P p v hv
    exact post_generated p (wedge_generated hb v hv)
  · exact AddSubgroup.zero_mem _
  · exact fun _ _ => AddSubgroup.add_mem _
  · exact fun _ => AddSubgroup.neg_mem _

end GeoVolumeTwo.SpencerAlgTerms

namespace GeoVolumeTwo.SpencerAlgTerms
open GeoVolumeTwo.Differential AnalyticD DOP01
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {U V W : X.left.Opens} {n q : ℕ}
open Classical
variable {B : Type} [CommRing B]

def minor (I : Ix n q) (y : Fin q → Fin n → B) :=
  (Matrix.of fun i j => y j (I i)).det

lemma minor_update (I : Ix n q) (y : Fin q → Fin n → B) (j : Fin q) (u : Fin n → B) :
    minor I (Function.update y j u) =
      ((Matrix.of fun i k => y k (I i)).updateCol j (u ∘ I)).det := by
  unfold minor
  congr 1
  ext i k
  by_cases e : k = j <;> simp [e]

def testMinor (A : Ix n q → AddMonoid.End B) (y : Fin q → Fin n → B) (f : B) :=
  ∑ I, A I (f * minor I y)

lemma test_add (A : Ix n q → AddMonoid.End B) (y : Fin q → Fin n → B)
    (j : Fin q) (u v : Fin n → B) (f : B) :
    testMinor A (Function.update y j (u+v)) f =
    testMinor A (Function.update y j u) f + testMinor A (Function.update y j v) f := by
  unfold testMinor
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [minor_update,minor_update,minor_update,
    show (u+v) ∘ I = u ∘ I + v ∘ I from rfl,det_updateCol_add,mul_add,map_add]

lemma test_scale (A : Ix n q → AddMonoid.End B) (y : Fin q → Fin n → B)
    (j : Fin q) (u : Fin n → B) (a f : B) :
    testMinor A (Function.update y j (a • u)) f =
    testMinor A (Function.update y j u) (f*a) := by
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [minor_update,minor_update,show (a • u) ∘ I = a • (u ∘ I) from rfl,
    det_updateCol_smul,mul_assoc]

lemma test_all (A : Ix n q → AddMonoid.End B) (d : B → Fin n → B)
    (span : ∀ u : Fin n → B, ∃ a x : Fin n → B, u = ∑ k, a k • d (x k))
    (zero : ∀ x f, testMinor A (d ∘ x) f = 0) (y : Fin q → Fin n → B) (f : B) :
    testMinor A y f = 0 := by
  suffices ∀ t : Finset (Fin q), ∀ w : Fin q → Fin n → B, (∀ i ∉ t, ∃ x, w i = d x) →
      ∀ a, testMinor A w a = 0 from this Finset.univ y (by simp) f
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro w hw
    choose x e using (show ∀ i, ∃ x, w i = d x from fun i => hw i (by simp))
    rw [show w = d ∘ x from funext e]
    exact zero x
  | insert i t hi ih =>
    intro w hw a
    obtain ⟨c,x,e⟩ := span (w i)
    have aux (s : Finset (Fin n)) :
        testMinor A (Function.update w i (∑ k ∈ s, c k • d (x k))) a = 0 := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        have h := test_add A w i 0 0 a
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      | insert k s hk h =>
        rw [Finset.sum_insert hk,test_add,h,add_zero,test_scale]
        apply ih
        intro l hl
        by_cases r : l = i
        · exact ⟨x k,by simp [r]⟩
        rw [Function.update_of_ne r]
        exact hw l (by simp [r,hl])
    simpa only [← e,Function.update_eq_self] using aux Finset.univ

def delta (J : Ix n q) (j : Fin q) (i : Fin n) : B := if i = J j then 1 else 0

lemma minor_delta (I J : Ix n q) :
    minor I (delta J) = if I = J then (1 : B) else 0 := by
  split
  next e =>
    subst I
    unfold minor
    convert det_one (n := Fin q) (R := B) using 2
    ext i j
    simp [delta, Matrix.one_apply]
  next ne =>
    have h : ¬ Set.range I ⊆ Set.range J := by
      intro r
      have e := Set.eq_of_subset_of_ncard_le r (by
        rw [Set.ncard_range_of_injective I.injective, Set.ncard_range_of_injective J.injective])
      exact ne (DFunLike.ext' ((I.strictMono.range_inj_of_wellFoundedLT J.strictMono).mp e))
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Set.not_subset.mp h
    apply det_eq_zero_of_row_eq_zero i
    intro j
    exact ite_eq_right (fun e => hi ⟨j,e.symm⟩)

lemma detect_minor (A : Ix n q → AddMonoid.End B) (d : B → Fin n → B)
    (span : ∀ u : Fin n → B, ∃ a x : Fin n → B, u = ∑ k, a k • d (x k))
    (zero : ∀ x f, testMinor A (d ∘ x) f = 0) (J : Ix n q) (f : B) :
    A J f = 0 := by
  have h := test_all A d span zero (delta J) f
  unfold testMinor at h
  rw [Finset.sum_eq_single J] at h
  · simpa [minor_delta] using h
  · intro I _ e; simp [minor_delta,e]
  · simp

def gradients (b : Fin n → Op X U) (f : R X U) (i : Fin n) := topEv U (b i) f

lemma gradients_span {b D : Fin n → Op X U} (hb : frame b)
    {g : Specs.GeoVolumeTwo.DopParts.Poly n →+* R X U} (hd : partialFrame g D)
    (u : Fin n → R X U) : ∃ a x : Fin n → R X U, u = ∑ k, a k • gradients b (x k) := by
  choose c hc using (fun i => (hb.2.2 _ (hd.1 i)).exists)
  let C := Matrix.of c
  let M := Matrix.of fun i j => gradients b (xs g j) i
  have e : C * M = 1 := by
    ext i j
    have h : topEv U (D i) (xs g j) = if i = j then 1 else 0 := hd.2 i j
    rw [hc i,map_sum,sumEval] at h
    rw [Matrix.one_apply, ← h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (topMult (c i k) (topEv U (b k) (xs g j))).symm
  refine ⟨C *ᵥ u, xs g, ?_⟩
  calc
    u = M *ᵥ C *ᵥ u := by rw [mulVec_mulVec, mul_eq_one_comm.mp e, one_mulVec]
    _ = _ := by
      funext i
      rw [Finset.sum_apply]
      change (∑ k, M i k * (C *ᵥ u) k) = ∑ k, (C *ᵥ u) k * M i k
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma series_cut (b : Fin n → Op X U) (c : Ix n q → Op X U) (h : V ≤ U) :
    cut h (series b c) = series (fun i => res h (b i)) (fun I => res h (c I)) := by
  unfold series
  rw [map_sum]
  rfl

lemma series_top_zero {b D : Fin n → Op X U} (hb : frame b)
    {g : Specs.GeoVolumeTwo.DopParts.Poly n →+* R X U} (hd : partialFrame g D)
    {c : Ix n q → Op X U} (e : series b c = 0) (J : Ix n q) (f : R X U) :
    topEv U (c J) f = 0 := by
  apply detect_minor (fun I => topEv U (c I)) (gradients b) (gradients_span hb hd) _ J f
  intro x a
  have h := congrArg (fun t : Test X U q => t ⟨U,show U ≤ U from le_rfl⟩ a x) e
  simp only [series, Finset.sum_apply] at h
  exact h

lemma partial_neighborhood (hv : SmoothVariety X) (hs : SmoothOfRelativeDimension n X.hom)
    (z : X.left) :
    ∃ U : X.left.Opens, z ∈ U ∧ ∃ g : Specs.GeoVolumeTwo.DopParts.Poly n →+* R X U,
      ∃ D, partialFrame g D ∧ ∀ V (h : V ≤ U),
        normal (fun i => res h (D i)) ∧ gradedFrame (fun i => res h (D i)) := by
  obtain ⟨W,_,U,hu,hz,j,sm⟩ := hs.exists_isStandardSmoothOfRelativeDimension z
  have top : W = ⊤ := by
    apply top_unique
    intro y _
    exact (Subsingleton.elim (α := PrimeSpectrum ℂ) (X.hom z) y) ▸ (show X.hom z ∈ W from j hz)
  subst W
  obtain ⟨g,hg,et⟩ := sm.exists_etale_mvPolynomial
  let r := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
  let u := MvPolynomial.mapEquiv (Fin n) r
  have hc : DOP01.chart X U n (g.comp u.toRingHom) := by
    refine ⟨hu,RingHom.Etale.respectsIso.2 g u et,?_⟩
    intro c
    change g (MvPolynomial.map r.toRingHom (MvPolynomial.C c)) = _
    rw [MvPolynomial.map_C]
    exact DFunLike.congr_fun hg (r c)
  exact ⟨U,hz,_,((symbols X hv).2 U n _ (.inl hc)).exists⟩

lemma series_zero (hv : SmoothVariety X) (hs : SmoothOfRelativeDimension n X.hom)
    {b : Fin n → Op X U} (hb : Stable b) {c : Ix n q → Op X U}
    (p : ∀ I, c I ∈ operators X U) (e : series b c = 0) : c = 0 := by
  choose O ho g D hd using partial_neighborhood hv hs
  funext I V
  apply AddMonoidHom.ext
  intro f
  change c I V f = 0
  have cov : V.val ≤ iSup O := fun z _ => Opens.mem_iSup.mpr ⟨z,ho z⟩
  apply eq_cover cov
  intro z W k l
  have a := congrArg (cut (q := q) (k.trans V.property)) e
  rw [series_cut,map_zero] at a
  rw [map_zero]
  exact ((p I).choose_spec.1 V.val V.property f).2 W k |>.trans
    (series_top_zero (hb W (k.trans V.property)) (subPartial (hd z).1 l) a I (rs k f))

lemma series_inj (hv : SmoothVariety X) (hs : SmoothOfRelativeDimension n X.hom)
    {b : Fin n → Op X U} (hb : Stable b) {c d : Ix n q → Op X U}
    (p : ∀ I, c I ∈ operators X U) (r : ∀ I, d I ∈ operators X U)
    (e : series b c = series b d) : c = d := by
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  apply series_zero hv hs hb (fun i => plus_mem (p i) (neg_valid (r i)))
  change series b (c + -d) = 0
  rw [series_add,series_neg,e,add_neg_cancel]

end GeoVolumeTwo.SpencerAlgTerms

namespace GeoVolumeTwo.SpencerAlgTerms
open GeoVolumeTwo.Differential AnalyticD DOP01
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {U V W : X.left.Opens} {n q : ℕ}

open Classical
variable {ι : Type} {O : ι → X.left.Opens}

lemma res_mult (h : V ≤ U) (f : R X U) : res h (mult f) = mult (rs h f) := by
  funext W
  apply AddMonoidHom.ext
  intro a
  change rs (W.property.trans h) f * a = rs W.property (rs h f) * a
  rw [transRs]

lemma order_local (m : ℕ) {P : Op X U} (p : SheafEnd P)
    (cov : U ≤ iSup O)
    (loc : ∀ i V (h : V ≤ U), V ≤ O i → F m (res h P)) : F m P := by
  induction m generalizing U P with
  | zero =>
    have e : P = 0 := by
      funext V
      apply AddMonoidHom.ext
      intro a
      change P V a = 0
      apply eq_cover (V.property.trans cov)
      intro i W k l
      rw [map_zero]
      refine ((p V.val V.property a).2 W k).trans ?_
      change topEv W (res (k.trans V.property) P) _ = 0
      rw [f0 (loc i W _ l), map_zero]
      rfl
    rw [e]
    exact fZero _
  | succ m ih =>
    refine ⟨p,?_⟩
    rw [commTest]
    intro V h a
    have r := seRes h p
    have t := seMult a
    have u := (seBin (seBin r t).2.2 (seBin t r).2.2).1
    apply (ih u (h.trans cov) _).2
    intro i W k l
    change F m (res (k.trans h) P * res k (mult a) - res k (mult a) * res (k.trans h) P)
    rw [res_mult]
    exact fComm (loc i W (k.trans h) l) le_rfl (rs k a)

lemma operator_local (hv : SmoothVariety X) {P : Op X U} (p : SheafEnd P)
    (cov : U ≤ iSup O) (k : ∀ i, O i ≤ U)
    (loc : ∀ i, res (k i) P ∈ operators X (O i)) : P ∈ operators X U := by
  have : LocallyOfFiniteType X.hom := hv.2.2.1
  have : QuasiCompact X.hom := hv.2.2.2
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian X.hom }
  obtain ⟨t,ht⟩ := (NoetherianSpace.isCompact (U : Set X.left)).elim_finite_subcover
    (fun i => (O i : Set X.left)) (fun i => (O i).isOpen)
    (fun z hz => Set.mem_iUnion.mpr (Opens.mem_iSup.mp (cov hz)))
  have r : U ≤ ⨆ i : ↥t, O i.val := by
    intro z hz
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (ht hz)
    exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,he⟩
  choose m hm using (show ∀ i, ∃ j : ℕ, orderLE j (res (k i) P) from loc)
  refine ⟨t.sup m,fNat.mpr (order_local _ p r ?_)⟩
  intro i W h l
  exact fMono (fRes l (fNat.mp (hm i.val))) (Nat.add_le_add_right (Finset.le_sup i.property) 1)

lemma glue_operators (hv : SmoothVariety X) (cov : U ≤ iSup O) (k : ∀ i, O i ≤ U)
    (P : ∀ i, Op X (O i)) (hp : ∀ i, P i ∈ operators X (O i))
    (hc : ∀ i j, res (show O i ⊓ O j ≤ O i from inf_le_left) (P i) =
      res inf_le_right (P j)) :
    ∃ A : Op X U, A ∈ operators X U ∧ ∀ i, res (k i) A = P i := by
  let s : ∀ i, ↥(localD X (O i) 0) := fun i =>
    ⟨post (P i) (wedge Fin.elim0),local_post (hp i) (local_wedge (fun j => Fin.elim0 j))⟩
  have c : ∀ i j, cut (show O i ⊓ O j ≤ O i from inf_le_left) (s i).val =
      cut inf_le_right (s j).val := by
    intro i j
    dsimp only [s]
    rw [cut_post,cut_post,hc]
    congr 1
  let a := fun V : Set.Iic U => fun f : R X V.val =>
    (glue_value s c (V.property.trans cov) f Fin.elim0).choose
  have e (V : Set.Iic U) (f : R X V.val) (i W) (h : W ≤ V.val) (l : W ≤ O i) :
      rs h (a V f) = P i ⟨W,l⟩ (rs h f) := by
    have r := (glue_value s c (V.property.trans cov) f Fin.elim0).choose_spec i W h l
    exact r.trans (congrArg (P i ⟨W,l⟩) (by simp [wedge]))
  let A : Op X U := fun V =>
    { toFun := a V
      map_zero' := by
        apply eq_cover (V.property.trans cov)
        intro i W h l
        rw [e V _ i W h l,map_zero,map_zero]
      map_add' := by
        intro f g
        apply eq_cover (V.property.trans cov)
        intro i W h l
        rw [e V _ i W h l,map_add,map_add,map_add,e V _ i W h l,e V _ i W h l] }
  have nat : SheafEnd A := by
    intro V h f
    constructor
    · intro d
      change a ⟨V,h⟩ (constant X V d * f) = constant X V d * a ⟨V,h⟩ f
      apply eq_cover (h.trans cov)
      intro i W m l
      rw [e ⟨V,h⟩ _ i W m l,map_mul (rs m),map_mul (rs m),rsC,e ⟨V,h⟩ _ i W m l]
      exact ((hp i).choose_spec.1 W l _).1 d
    intro W m
    change rs m (a ⟨V,h⟩ f) = a ⟨W,m.trans h⟩ (rs m f)
    apply eq_cover (m.trans (h.trans cov))
    intro i Z j l
    rw [transRs,e ⟨V,h⟩ _ i Z (j.trans m) l,e ⟨W,m.trans h⟩ _ i Z j l,transRs]
  have loc (i) : res (k i) A = P i := by
    funext V
    apply AddMonoidHom.ext
    intro f
    have r := e ⟨V.val,V.property.trans (k i)⟩ f i V.val le_rfl V.property
    rw [rsId,rsId] at r
    exact r
  exact ⟨A,operator_local hv nat cov k (fun i => by rw [loc]; exact hp i),loc⟩

end GeoVolumeTwo.SpencerAlgTerms

namespace GeoVolumeTwo.SpencerAlgTerms
open GeoVolumeTwo.Differential AnalyticD DOP01
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {U V W : X.left.Opens} {n q : ℕ}
open Classical

lemma stable_res {b : Fin n → Op X U} (hb : Stable b) (h : V ≤ U) :
    Stable (fun i => res h (b i)) := fun W k => hb W (k.trans h)

lemma frame_self {b : Fin n → Op X U} (hb : Stable b) : frame b :=
  hb U le_rfl

lemma raw_series {b : Fin n → Op X U} (hb : Stable b) {c : Ix n q → Op X U}
    (p : ∀ I, c I ∈ operators X U) :
    raw (∑ I, (term X q).act (c I) (pureTest X (b ∘ I))) = series b c := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [raw_action (p I),raw_pure (v := b ∘ I) (fun i => field_tangent.mpr ((frame_self hb).1 _))]

lemma local_expansion (hv : SmoothVariety X) (hs : SmoothOfRelativeDimension n X.hom)
    {b : Fin n → Op X U} (hb : Stable b) (s : Sections (term X q) U) :
    raw s ∈ generated b q := by
  choose O k hz ho using (show ∀ z : ↥U, ∃ V, ∃ h : V ≤ U,
      z.val ∈ V ∧ cut h (raw s) ∈ spanD X V q from fun z => (raw_mem s).2 z.val z.property)
  have cov : U ≤ iSup O := fun z h => Opens.mem_iSup.mpr ⟨⟨z,h⟩,hz _⟩
  choose c p e using (show ∀ z, ∃ c : Ix n q → Op X (O z), (∀ I, c I ∈ operators X (O z)) ∧
      series (fun i => res (k z) (b i)) c = cut (k z) (raw s) from
    fun z => span_generated (hb _ (k z)) (ho z))
  have agreeC (i j : ↥U) :
      (fun I => res (show O i ⊓ O j ≤ O i from inf_le_left) (c i I)) =
      (fun I => res (show O i ⊓ O j ≤ O j from inf_le_right) (c j I)) := by
    let l : O i ⊓ O j ≤ O i := inf_le_left
    let r : O i ⊓ O j ≤ O j := inf_le_right
    have a := congrArg (cut (q := q) l) (e i)
    have d := congrArg (cut (q := q) r) (e j)
    rw [series_cut] at a d
    exact series_inj hv hs (stable_res hb (l.trans (k i)))
      (fun I => restrict_mem l (p i I)) (fun I => restrict_mem r (p j I)) (a.trans d.symm)
  choose A ha hA using (fun I => glue_operators hv cov k (fun i => c i I) (fun i => p i I)
    (fun i j => congrFun (agreeC i j) I))
  refine ⟨A,ha,?_⟩
  have compat : CompatibleTest (series b A) := by
    rw [← raw_series hb ha]
    exact (raw_mem _).1
  apply test_ext_cover cov compat (raw_mem s).1
  intro i W m l
  have eq : cut (k i) (series b A) = cut (k i) (raw s) := by
    rw [series_cut,show (fun I => res (k i) (A I)) = c i from funext fun I => hA I i,e i]
  exact congrArg (cut (q := q) l) eq

theorem exists_complex : construction := by
  classical
  apply assemble
  intro X n hv hs U b hb q s
  obtain ⟨c,p,e⟩ := local_expansion hv hs hb s
  refine ⟨c,⟨p,raw_inj (e.symm.trans (raw_series hb p).symm)⟩,?_⟩
  rintro d ⟨r,h⟩
  exact series_inj hv hs hb r p ((raw_series hb r).symm.trans
    ((congrArg raw h.symm).trans e.symm))

end GeoVolumeTwo.SpencerAlgTerms
