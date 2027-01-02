import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Configuration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Ring

noncomputable section
open scoped OnePoint ComplexConjugate
namespace IndexGeometry.TOP05.Configuration
open ConfigurationSpec OrthogonalSpec

variable {n k : ℕ} {s : Finset (Exps n)}

theorem frame_ne (a : Frame n k s) (i : Fin k) : a.vec i ≠ 0 := by
  intro h
  have H := a.orth i i
  simp [h, herm] at H

theorem fiber_bot (a : Raw n) (x : V n) :
    fiber a x = ⊥ ↔ ¬ ∃ i, a.2.2.label i = OnePoint.some x := by
  constructor
  · rintro h ⟨i,hi⟩
    have hm : a.2.2.vec i ∈ fiber a x := Submodule.subset_span ⟨i,hi,rfl⟩
    rw [h] at hm
    exact frame_ne _ _ hm
  · intro h
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,_⟩
    exact (h ⟨i,hi⟩).elim

theorem eta_infty : eta (∞ : OnePoint (V n)) = empty n := by
  apply Quotient.sound
  change fiber (single _) = fiber _
  funext x
  rw [(fiber_bot _ _).mpr (by simp [single]), (fiber_bot _ _).mpr (by simp)]

theorem eta_cont : Continuous (@eta n) := by
  apply continuous_quot_mk.comp
  apply continuous_sigmaMk.comp
  apply continuous_sigmaMk.comp
  apply continuous_induced_rng.mpr
  refine (continuous_pi fun _ => continuous_id).prodMk ?_
  exact continuous_const (y := fun (_ : Fin 1) (d : ({0} : Finset (Exps n))) => (1 : Sym n).coeff d.val)

theorem full (a : Raw 0) (h : ∃ i, a.2.2.label i = OnePoint.some 0) :
    fiber a 0 = ⊤ := by
  obtain ⟨i,hi⟩ := h
  let e := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
  have hn := (map_ne_zero_iff e e.injective).mpr (frame_ne a.2.2 i)
  apply Submodule.eq_top_iff'.mpr
  intro p
  have he : (e p / e (a.2.2.vec i)) • a.2.2.vec i = p := by
    apply e.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]
  rw [← he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

open Classical in
def detect (a : Config 0) : OnePoint (V 0) :=
  if atLabel a 0 = ⊥ then ∞ else OnePoint.some 0

theorem detect_cont : Continuous detect := by
  classical
  apply (isQuotientMap_quotient_mk' (s := rel 0)).continuous_iff.mpr
  change Continuous (fun a : Raw 0 => if fiber a 0 = ⊥ then (∞ : OnePoint (V 0)) else OnePoint.some 0)
  apply continuous_sigma
  intro k
  apply continuous_sigma
  intro s
  let f : (Fin k → OnePoint (V 0)) → OnePoint (V 0) :=
    fun l => if ¬ ∃ i, l i = OnePoint.some 0 then ∞ else OnePoint.some 0
  have hl : Continuous (fun a : Frame 0 k s => a.label) :=
    (continuous_induced_dom (f := fun a : Frame 0 k s =>
      (a.label, fun i (d : s) => (a.vec i).coeff d.val))).fst
  simp only [fiber_bot]
  exact (continuous_of_discreteTopology (f := f)).comp hl

theorem zeroLevel : ZeroLevel := by
  classical
  refine ⟨⟨⟨eta, detect, ?_, ?_⟩, eta_cont, detect_cont⟩, fun _ => rfl, eta_infty⟩
  · intro x
    change (if fiber (single x) 0 = ⊥ then (∞ : OnePoint (V 0)) else OnePoint.some 0) = x
    cases x using OnePoint.rec with
    | infty => simp [fiber_bot, single]
    | coe x => rw [Subsingleton.elim x 0]; simp [fiber_bot, single]
  · intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      change eta (if fiber a 0 = ⊥ then ∞ else OnePoint.some 0) = project a
      apply Quotient.sound
      change fiber (single _) = fiber a
      funext x
      rw [Subsingleton.elim x 0]
      split
      · rename_i h
        rw [h, fiber_bot]
        simp [single]
      · rename_i h
        rw [full a (not_not.mp (mt (fiber_bot _ _).mpr h))]
        apply full
        simp [single]

open MvPolynomial
open scoped TensorProduct
variable {m : ℕ}

theorem tensorEquiv (m n : ℕ) : ∃ e : Sym m ⊗[ℂ] Sym n ≃ₗ[ℂ] Sym (m+n),
    ∀ p q, e (p ⊗ₜ[ℂ] q) = tensor p q := by
  let e := (tensorEquivSum ℂ (Fin m) (Fin n) ℂ).trans (renameEquiv ℂ finSumFinEquiv)
  have hl (p : Sym m) : e (p ⊗ₜ[ℂ] 1) = rename (Fin.castAdd n) p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [e, renameEquiv]
    | add p q hp hq => rw [TensorProduct.add_tmul, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [← one_mul (1 : Sym n), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hp]
      simp [e, renameEquiv]
  have hr (q : Sym n) : e (1 ⊗ₜ[ℂ] q) = rename (Fin.natAdd m) q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp [e, renameEquiv]
    | add p q hp hq => rw [TensorProduct.tmul_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [← one_mul (1 : Sym m), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hp]
      simp [e, renameEquiv]
  refine ⟨e.toLinearEquiv, fun p q => ?_⟩
  change e _ = _
  rw [← mul_one p, ← one_mul q, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hl, hr]
  simp [tensor]

theorem weight_succ (d : Exps n) (i : Fin n) :
    weight (d + Finsupp.single i 1) = (d i + 1 : ℂ) * weight d := by
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (Nat.factorial (d j) : ℂ)) (Finset.mem_univ i)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]

theorem herm_X (p q : Sym n) (i : Fin n) :
    herm (p * X i) q = herm p (pderiv i q) := by
  unfold herm
  rw [support_mul_X, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro d _
  change conj ((p * X i).coeff (d + Finsupp.single i 1)) *
    q.coeff (d + Finsupp.single i 1) * weight (d + Finsupp.single i 1) = _
  rw [coeff_mul_X, weight_succ, coeff_pderiv]
  ring

theorem herm_extend (p q : Sym n) (t : Finset (Exps n)) (h : p.support ⊆ t) :
    herm p q = ∑ d ∈ t, conj (p.coeff d) * q.coeff d * weight d := by
  apply Finset.sum_subset h
  intro d _ hd
  simp [notMem_support_iff.mp hd]

theorem herm_add (p q r : Sym n) : herm (p+q) r = herm p r + herm q r := by
  rw [herm_extend (p+q) r (p.support ∪ q.support) support_add, herm_extend p r (p.support ∪ q.support) (Finset.subset_union_left),
    herm_extend q r (p.support ∪ q.support) Finset.subset_union_right]
  simp [add_mul, Finset.sum_add_distrib]

theorem herm_C (a : ℂ) (q : Sym n) : herm (C a) q = conj a * q.coeff 0 := by
  rw [herm_extend _ _ {0} (by intro d hd; by_contra h; simp [mem_support_iff, coeff_C,
    Ne.symm (Finset.mem_singleton.mpr.mt h)] at hd)]
  simp [weight]

theorem other_deriv {α : Type} (f : α → Fin n) (i : Fin n) (h : ∀ j, f j ≠ i)
    (p : MvPolynomial α ℂ) : pderiv i (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [hp, pderiv_X_of_ne (h j)]

theorem tensor_deriv_left (p : Sym m) (q : Sym n) (i : Fin m) :
    pderiv (Fin.castAdd n i) (tensor p q) = tensor (pderiv i p) q := by
  unfold tensor
  rw [pderiv_mul, pderiv_rename (Fin.castAdd_injective m n),
    other_deriv (Fin.natAdd m) (Fin.castAdd n i) (by intro j h; have := congrArg Fin.val h; simp at this; omega),
    mul_zero, add_zero]

theorem tensor_deriv_right (p : Sym m) (q : Sym n) (i : Fin n) :
    pderiv (Fin.natAdd m i) (tensor p q) = tensor p (pderiv i q) := by
  unfold tensor
  rw [pderiv_mul, pderiv_rename (Fin.natAdd_injective n m),
    other_deriv (Fin.castAdd n) (Fin.natAdd m i) (by intro j h; have := congrArg Fin.val h; simp at this; omega),
    zero_mul, zero_add]

theorem tensor_herm (p p' : Sym m) (q q' : Sym n) :
    herm (tensor p q) (tensor p' q') = herm p p' * herm q q' := by
  induction p using MvPolynomial.induction_on generalizing p' with
  | C r =>
    induction q using MvPolynomial.induction_on generalizing q' with
    | C t =>
      rw [show tensor (C r : Sym m) (C t : Sym n) = C (r*t) by simp [tensor],
        herm_C, herm_C, herm_C]
      change conj (r*t) * constantCoeff (rename (Fin.castAdd n) p' * rename (Fin.natAdd m) q') =
        conj r * constantCoeff p' * (conj t * constantCoeff q')
      rw [map_mul, map_mul, constantCoeff_rename, constantCoeff_rename]
      ring
    | add p q hp hq =>
      rw [show tensor (C r : Sym m) (p+q) = tensor (C r) p + tensor (C r) q by simp [tensor,mul_add],
        herm_add, herm_add, hp, hq, mul_add]
    | mul_X p i hp =>
      rw [show tensor (C r : Sym m) (p * X i) = tensor (C r) p * X (Fin.natAdd m i) by
        simp [tensor, mul_assoc], herm_X, tensor_deriv_right, hp, herm_X]
  | add p r hp hr =>
    rw [show tensor (p+r) q = tensor p q + tensor r q by simp [tensor,add_mul],
      herm_add, herm_add, hp, hr, add_mul]
  | mul_X p i hp =>
    rw [show tensor (p * X i) q = tensor p q * X (Fin.castAdd n i) by
      simp [tensor, mul_right_comm], herm_X, tensor_deriv_left, hp, herm_X]

def directional (v : V n) (p : Sym n) : Sym n :=
  ∑ i, C (v i : ℂ) * pderiv i p

theorem directional_mul (v : V n) (p q : Sym n) :
    directional v (p*q) = directional v p * q + p * directional v q := by
  unfold directional
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul]
  ring

def col (f : V m →ₗᵢ[ℝ] V n) (i : Fin m) := f (EuclideanSpace.single i 1)

theorem push_X_deriv (f : V m →ₗᵢ[ℝ] V n) (i : Fin m) (j : Fin n) :
    pderiv j (push f (X i)) = C (col f i j : ℂ) := by
  simp only [push, aeval_X, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem directional_X (f : V m →ₗᵢ[ℝ] V n) (i k : Fin m) :
    directional (col f i) (push f (X k)) = push f (pderiv i (X k)) := by
  unfold directional
  simp_rw [push_X_deriv, ← map_mul, ← map_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have h : ∑ j, col f i j * col f k j = if k = i then (1 : ℝ) else 0 := by
    have e := f.inner_map_map (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
    rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at e
    simpa [col, Real.inner_apply, EuclideanSpace.single, Pi.single_apply, eq_comm] using e
  rw [h, pderiv_X, Pi.single_apply]
  split <;> simp

theorem directional_push (f : V m →ₗᵢ[ℝ] V n) (i : Fin m) (p : Sym m) :
    directional (col f i) (push f p) = push f (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [directional,push]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, ← hp, ← hq]
    simp [directional, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, directional_mul, hp, directional_X, pderiv_mul, map_add, map_mul, map_mul]

theorem herm_C_mul (p q : Sym n) (r : ℂ) :
    herm (C r * p) q = conj r * herm p q := by
  by_cases hr : r = 0
  · simp [hr,herm]
  have he : (C r * p).support = p.support := by
    ext d
    simp [mem_support_iff, hr]
  simp [herm, he, Finset.mul_sum, mul_assoc]

theorem herm_sum {α : Type} (s : Finset α) (p : α → Sym n) (q : Sym n) :
    herm (∑ i ∈ s, p i) q = ∑ i ∈ s, herm (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [herm]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, herm_add, ih]

theorem herm_directional (p q : Sym n) (v : V n) :
    herm (p * ∑ i, C (v i : ℂ) * X i) q = herm p (directional v q) := by
  rw [Finset.mul_sum, herm_sum]
  simp_rw [mul_left_comm p (C _) (X _), herm_C_mul, herm_X, Complex.conj_ofReal]
  unfold directional herm
  simp only [coeff_sum, coeff_C_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem push_constant (f : V m →ₗᵢ[ℝ] V n) (q : Sym m) :
    constantCoeff (push f q) = constantCoeff q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [push]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i _ => simp [push]

theorem push_herm (f : V m →ₗᵢ[ℝ] V n) (p q : Sym m) :
    herm (push f p) (push f q) = herm p q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r =>
    rw [show push f (C r) = C r by simp [push], herm_C, herm_C]
    exact congrArg (conj r * ·) (push_constant f q)
  | add p r hp hr => rw [map_add, herm_add, herm_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, show push f (X i) = ∑ j, C (col f i j : ℂ) * X j by simp [push,col],
      herm_directional, directional_push, hp, herm_X]

theorem herm_definite (p : Sym n) : herm p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp : 0 < (herm p p).re := by
      unfold herm
      rw [Complex.re_sum]
      apply Finset.sum_pos _ (support_nonempty.mpr hn)
      intro d hd
      have hc := mem_support_iff.mp hd
      have hw : 0 < ∏ i, (Nat.factorial (d i) : ℝ) :=
        Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      rw [mul_comm (conj _), Complex.mul_conj,
        show weight d = Complex.ofReal (∏ i, (Nat.factorial (d i) : ℝ)) by simp [weight],
        ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos (Complex.normSq_pos.mpr hc) hw
    simp [h] at hp
  · rintro rfl
    simp [herm]

theorem isometric : Isometric :=
  ⟨fun _ => herm_definite, fun _ _ => push_herm, fun m n => ⟨tensorEquiv m n, tensor_herm⟩⟩

theorem config_ext {a b : Config n} (h : atLabel a = atLabel b) : a = b := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound (show fiber a = fiber b from h)

def assemble (l : Fin k → OnePoint (V n)) (v : Fin k → Sym n)
    (h : ∀ i j, herm (v i) (v j) = if i = j then 1 else 0) : Raw n :=
  ⟨k, Finset.univ.biUnion (fun i => (v i).support), l, v,
    fun i _ hd => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hd⟩, h⟩

def move (p : Total m n) (a : Raw m) : Raw n :=
  assemble (fun i => translate p (a.2.2.label i)) (fun i => push p.emb (a.2.2.vec i))
    (fun i j => (push_herm _ _ _).trans (a.2.2.orth i j))

theorem move_fiber (p : Total m n) (a : Raw m) :
    fiber (move p a) = imageAt p (project a) := by
  funext y
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change translate p (a.2.2.label i) = OnePoint.some y at hi
    cases hx : a.2.2.label i using OnePoint.rec with
    | infty => simp [hx,translate] at hi
    | coe x =>
      simp [hx,translate] at hi
      apply Submodule.mem_iSup_of_mem x
      apply Submodule.mem_iSup_of_mem hi
      exact ⟨a.2.2.vec i, Submodule.subset_span ⟨i,hx,rfl⟩, rfl⟩
  · apply iSup_le
    intro x
    apply iSup_le
    intro h
    apply Submodule.map_le_iff_le_comap.mpr
    change fiber a x ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply Submodule.subset_span (s := {q | ∃ j, (move p a).2.2.label j = OnePoint.some y ∧
      (move p a).2.2.vec j = q})
    refine ⟨i, ?_, rfl⟩
    change translate p (a.2.2.label i) = _
    simp [hi,translate,h]

def act : Action
  | _, _, .infty, _ => empty _
  | _, _, .some p, a => Quotient.lift (fun b => project (move p b)) (by
      intro b c h
      apply config_ext
      change fiber (move p b) = fiber (move p c)
      rw [move_fiber, move_fiber, show project b = project c from Quotient.sound h]) a

theorem act_formula (p : Total m n) (a : Config m) :
    atLabel (act (OnePoint.some p) a) = imageAt p a := by
  induction a using Quotient.inductionOn with
  | _ b => exact move_fiber p b

open ConvolutionSpec (joinV)
def joinLabel : OnePoint (V m) → OnePoint (V n) → OnePoint (V (m+n))
  | .some x, .some y => OnePoint.some (joinV x y)
  | _, _ => ∞

def crossRaw (a : Raw m) (b : Raw n) : Raw (m+n) :=
  let e := (@finProdFinEquiv a.1 b.1).symm
  assemble (fun i => joinLabel (a.2.2.label (e i).1) (b.2.2.label (e i).2))
    (fun i => tensor (a.2.2.vec (e i).1) (b.2.2.vec (e i).2)) (by
      intro i j
      rw [tensor_herm, a.2.2.orth, b.2.2.orth]
      by_cases h : i = j
      · simp [h]
      · have he : e i ≠ e j := fun h1 => h (e.injective h1)
        rw [ne_eq, Prod.ext_iff] at he
        split_ifs <;> simp_all)

theorem joinLabel_eq (x : OnePoint (V m)) (y : OnePoint (V n)) (z : V (m+n)) :
    joinLabel x y = OnePoint.some z ↔
    x = OnePoint.some (split m n z).ofLp.1 ∧ y = OnePoint.some (split m n z).ofLp.2 := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> simp [joinLabel,joinV]
  rw [LinearIsometryEquiv.symm_apply_eq]
  rw [← (WithLp.equiv 2 _).injective.eq_iff, Prod.ext_iff]
  rfl

theorem tensor_span {S : Set (Sym m)} {T : Set (Sym n)} {U : Submodule ℂ (Sym (m+n))}
    (h : ∀ p ∈ S, ∀ q ∈ T, tensor p q ∈ U) :
    ∀ p ∈ Submodule.span ℂ S, ∀ q ∈ Submodule.span ℂ T, tensor p q ∈ U := by
  intro p hp q hq
  induction hp using Submodule.span_induction with
  | mem p hp =>
    induction hq using Submodule.span_induction with
    | mem q hq => exact h p hp q hq
    | zero => simp [tensor]
    | add a b _ _ ha hb => simpa [tensor,mul_add] using U.add_mem ha hb
    | smul r x _ hx => simpa [tensor,mul_smul_comm] using U.smul_mem r hx
  | zero => simp [tensor]
  | add a b _ _ ha hb => simpa [tensor,add_mul] using U.add_mem ha hb
  | smul r x _ hx => simpa [tensor,smul_mul_assoc] using U.smul_mem r hx

theorem cross_formula (a : Raw m) (b : Raw n) :
    fiber (crossRaw a b) = productAt (project a) (project b) := by
  let e := @finProdFinEquiv a.1 b.1
  funext z
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have h := (joinLabel_eq (a.2.2.label (e.symm i).1) (b.2.2.label (e.symm i).2) z).mp hi
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨_,h.1,rfl⟩,
      _, Submodule.subset_span ⟨_,h.2,rfl⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,q,hq,rfl⟩
    change p ∈ fiber a _ at hp
    change q ∈ fiber b _ at hq
    refine tensor_span ?_ p hp q hq
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    apply Submodule.subset_span
    refine ⟨e (i,j),?_,?_⟩
    · change joinLabel (a.2.2.label (e.symm (e (i,j))).1)
        (b.2.2.label (e.symm (e (i,j))).2) = _
      rw [e.symm_apply_apply]
      exact (joinLabel_eq _ _ _).mpr ⟨hi,hj⟩
    · change tensor (a.2.2.vec (e.symm (e (i,j))).1)
        (b.2.2.vec (e.symm (e (i,j))).2) = _
      rw [e.symm_apply_apply]

def mul (a : Config m) (b : Config n) : Config (m+n) :=
  Quotient.lift₂ (fun x y => project (crossRaw x y)) (by
    intro x y x' y' hx hy
    apply config_ext
    change fiber (crossRaw x y) = fiber (crossRaw x' y')
    rw [cross_formula, cross_formula, show project x = project x' from Quotient.sound hx,
      show project y = project y' from Quotient.sound hy]) a b

theorem mul_formula (a : Config m) (b : Config n) :
    atLabel (mul a b) = productAt a b := by
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y => exact cross_formula x y

theorem relabel {a b : Raw n} (e : Fin a.1 ≃ Fin b.1)
    (hl : ∀ i, a.2.2.label i = b.2.2.label (e i))
    (hv : ∀ i, a.2.2.vec i = b.2.2.vec (e i)) : project a = project b := by
  apply Quotient.sound
  change fiber a = fiber b
  funext x
  unfold fiber
  congr 1
  ext p
  constructor
  · rintro ⟨i,hi,hp⟩
    exact ⟨e i, (hl i).symm.trans hi, (hv i).symm.trans hp⟩
  · rintro ⟨j,hj,hp⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i, (hl i).trans hj, (hv i).trans hp⟩

def linearForm (x : V n) : Sym n := ∑ i, C (x i : ℂ) * X i

theorem push_form (f : V m →ₗᵢ[ℝ] V n) (x : V m) :
    push f (linearForm x) = linearForm (f x) := by
  have hx : ∑ i, x i • EuclideanSpace.single i (1 : ℝ) = x := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply, mul_ite]
  unfold linearForm push
  simp only [map_sum, map_mul, aeval_C, aeval_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have e := congrArg (fun y => f y j) hx
  simp at e
  rw [← e]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rfl

theorem push_var (f : V m →ₗᵢ[ℝ] V n) (i : Fin m) :
    push f (X i) = linearForm (f (EuclideanSpace.single i 1)) := by simp [push,linearForm]

theorem push_id (p : Sym n) : push LinearIsometry.id p = p := by
  have h : push (LinearIsometry.id : V n →ₗᵢ[ℝ] V n) = AlgHom.id ℂ (Sym n) := by
    ext i : 1
    simp [push_var, linearForm, EuclideanSpace.single, PiLp.single_apply, apply_ite, ite_mul]
  rw [h]
  rfl

theorem push_comp {l : ℕ} (g : V m →ₗᵢ[ℝ] V n) (f : V l →ₗᵢ[ℝ] V m) (p : Sym l) :
    push (g.comp f) p = push g (push f p) := by
  have h : push (g.comp f) = (push g).comp (push f) := by
    ext i
    rw [AlgHom.comp_apply, push_var, push_var, push_form]
    rfl
  exact DFunLike.congr_fun h p

theorem act_id (a : Config n) : act (unit n) a = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change project (move _ a) = project a
    refine relabel ?_ ?_ ?_
    · exact Equiv.refl (Fin a.1)
    · intro i
      change translate _ (a.2.2.label i) = a.2.2.label i
      cases a.2.2.label i using OnePoint.rec <;> simp [translate]
    · exact fun i => push_id _

theorem act_base (j : J m n) : act j (empty m) = empty n := by
  cases j using OnePoint.rec with
  | infty => rfl
  | coe p =>
    apply relabel (Equiv.refl (Fin 0)) <;> exact fun i => Fin.elim0 i

theorem act_comp {l : ℕ} (j : J m n) (i : J l m) (a : Config l) :
    act (compose j i) a = act j (act i a) := by
  cases j using OnePoint.rec with
  | infty => rfl
  | coe p =>
    cases i using OnePoint.rec with
    | infty => exact (act_base _).symm
    | coe q =>
      induction a using Quotient.inductionOn with
      | _ a =>
        refine relabel ?_ ?_ ?_
        · exact Equiv.refl (Fin a.1)
        · intro t
          change translate _ (a.2.2.label t) = translate p (translate q (a.2.2.label t))
          cases a.2.2.label t using OnePoint.rec <;> simp [translate,add_assoc]
        · exact fun _ => push_comp _ _ _

theorem act_eta (p : Total m n) (x : OnePoint (V m)) :
    act (OnePoint.some p) (eta x) = eta (translate p x) := by
  apply relabel (Equiv.refl (Fin 1))
  · exact fun _ => rfl
  · exact fun _ => map_one (push p.emb)

theorem herm_sub (p q r : Sym n) : herm p (q-r) = herm p q - herm p r := by
  simp [herm, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem herm_sum_right {α : Type} [Fintype α] (p : Sym n) (q : α → Sym n) :
    herm p (∑ i, q i) = ∑ i, herm p (q i) := by
  simp only [herm, coeff_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem herm_smul (p q : Sym n) (r : ℂ) : herm p (r • q) = r * herm p q := by
  simp [herm, Finset.mul_sum, mul_left_comm, mul_assoc]

structure Test (n : ℕ) where
  f : C(OnePoint (V n), ℝ)
  base : f ∞ = 0

def op (a : Raw n) (t : Test n) (p : Sym n) : Sym n :=
  ∑ i, ((t.f (a.2.2.label i) : ℂ) * herm (a.2.2.vec i) p) • a.2.2.vec i

theorem op_pair (a : Raw n) (t : Test n) (p : Sym n) (x : V n)
    (q : Sym n) (h : q ∈ fiber a x) :
    herm q (op a t p) = (t.f (OnePoint.some x) : ℂ) * herm q p := by
  induction h using Submodule.span_induction with
  | mem q h =>
    obtain ⟨i,hi,rfl⟩ := h
    simp [op, herm_sum_right, herm_smul, a.2.2.orth, mul_ite, hi]
  | zero => simp [herm]
  | add u v _ _ hu hv => rw [herm_add, herm_add, hu, hv, mul_add]
  | smul r u _ hu =>
    rw [← C_mul', herm_C_mul, herm_C_mul, hu, mul_left_comm]

theorem op_eq (a b : Raw n) (h : fiber a = fiber b) (t : Test n) (p : Sym n) :
    op a t p = op b t p := by
  let d := op a t p - op b t p
  have hd (x : V n) (q : Sym n) (hq : q ∈ fiber a x) : herm q d = 0 := by
    have hb : q ∈ fiber b x := h ▸ hq
    rw [show d = _ from rfl, herm_sub, op_pair a t p x q hq, op_pair b t p x q hb, sub_self]
  have hz (c : Raw n) (hc : fiber a = fiber c) : herm (op c t p) d = 0 := by
    rw [op, herm_sum]
    apply Finset.sum_eq_zero
    intro i _
    cases he : c.2.2.label i using OnePoint.rec with
    | infty => simp [t.base,herm]
    | coe x =>
      rw [← C_mul', herm_C_mul, hd x _ (by rw [hc]; exact Submodule.subset_span ⟨i,he,rfl⟩),
        mul_zero]
  have hzero : herm d d = 0 := by
    have he := herm_add d (op b t p) d
    rw [show d + op b t p = op a t p from sub_add_cancel _ _, hz a rfl, hz b h, add_zero] at he
    exact he.symm
  exact sub_eq_zero.mp ((herm_definite d).mp hzero)

def evaluate (t : Test n) (p : Sym n) (a : Config n) : Sym n :=
  Quotient.lift (fun x => op x t p) (fun a b h => op_eq a b h t p) a

theorem frame_label (i : Fin k) : Continuous (fun a : Frame n k s => a.label i) :=
  (continuous_apply i).comp (continuous_induced_dom (f := fun a : Frame n k s =>
    (a.label, fun j (d : s) => (a.vec j).coeff d.val))).fst

theorem frame_coeff (i : Fin k) (d : Exps n) :
    Continuous (fun a : Frame n k s => (a.vec i).coeff d) := by
  by_cases h : d ∈ s
  · exact (continuous_apply (⟨d,h⟩ : s)).comp ((continuous_apply i).comp
      (continuous_induced_dom (f := fun a : Frame n k s =>
        (a.label, fun j (d : s) => (a.vec j).coeff d.val))).snd)
  · have hz (a : Frame n k s) : (a.vec i).coeff d = 0 :=
      notMem_support_iff.mp (fun hd => h (a.bound i hd))
    simp_rw [hz]
    exact continuous_const

theorem eval_cont (t : Test n) (p : Sym n) (d : Exps n) :
    Continuous (fun a : Config n => (evaluate t p a).coeff d) := by
  apply (isQuotientMap_quotient_mk' (s := rel n)).continuous_iff.mpr
  apply continuous_sigma
  intro k
  apply continuous_sigma
  intro s
  change Continuous (fun a : Frame n k s => (op ⟨k,s,a⟩ t p).coeff d)
  simp only [op, coeff_sum, coeff_smul, smul_eq_mul]
  refine continuous_finsetSum (f := fun i (a : Frame n k s) => (t.f (a.label i) : ℂ) * herm (a.vec i) p * (a.vec i).coeff d) Finset.univ ?_
  intro i _
  refine ((Complex.continuous_ofReal.comp (t.f.continuous.comp (frame_label i))).mul ?_).mul
    (frame_coeff i d)
  simp_rw [fun a : Frame n k s => herm_extend _ p s (a.bound i)]
  refine continuous_finsetSum (f := fun j (a : Frame n k s) => conj ((a.vec i).coeff j) * p.coeff j * weight j) s ?_
  intro j _
  exact (((frame_coeff i j).star).mul continuous_const).mul continuous_const


theorem op_recovers (a b : Raw n) (h : ∀ t p, op a t p = op b t p) (x : V n) :
    fiber a x ≤ fiber b x := by
  let y := OnePoint.some x
  let S := insert (∞ : OnePoint (V n)) (Set.range b.2.2.label) \ {y}
  have hs : IsClosed S := (((Set.finite_range b.2.2.label).insert ∞).sdiff).isClosed
  obtain ⟨f,hf,h1,_⟩ := exists_continuous_zero_one_of_isClosed hs
    (isClosed_singleton (x := y)) (by simp [S])
  let t : Test n := ⟨f, hf (by simp [S,y])⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  have he : op a t (a.2.2.vec i) = a.2.2.vec i := by
    have ht : t.f (OnePoint.some x) = 1 := h1 (Set.mem_singleton y)
    simp [op, a.2.2.orth, mul_ite, ite_smul, hi, ht]
  rw [← he, h]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : b.2.2.label j = y
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  · have hz : t.f (b.2.2.label j) = 0 := hf ⟨Or.inr ⟨j,rfl⟩,hj⟩
    simp [hz]

theorem hausdorff (n : ℕ) : T2Space (Config n) := by
  let F : Config n → Test n → Sym n → Exps n → ℂ :=
    fun a t p d => (evaluate t p a).coeff d
  refine T2Space.of_injective_continuous (f := F) ?_
    (continuous_pi fun t => continuous_pi fun p => continuous_pi fun d => eval_cont t p d)
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      intro h
      have he (t : Test n) (p : Sym n) : op a t p = op b t p :=
        MvPolynomial.ext _ _ fun d => congrFun (congrFun (congrFun h t) p) d
      apply Quotient.sound
      change fiber a = fiber b
      exact funext fun x => le_antisymm (op_recovers a b he x)
        (op_recovers b a (fun t p => (he t p).symm) x)

open JointGeometry.Spectra.Specs
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 600000 in
theorem convenient (n : ℕ) : IsCGWH (level n) := by
  have := hausdorff n
  have : FirstCountableTopology (OnePoint (V n)) :=
    (onePointEquivSphereOfFinrankEq (V := V n) (ι := Fin (n+1))
      (by simp [V])).isInducing.firstCountableTopology
  have (k : ℕ) (s : Finset (Exps n)) : FirstCountableTopology (Frame n k s) :=
    (show Topology.IsInducing (fun a : Frame n k s =>
      (a.label, fun j (d : s) => (a.vec j).coeff d.val)) from ⟨rfl⟩).firstCountableTopology
  exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} (Config n)),
    weakHausdorff_of_t2 (A := Config n)⟩

open Convolution (sw re swReal reReal unitReal joinZero)
variable {a b c d : ℕ}

abbrev L (a b : ℕ) : Sym a →ₐ[ℂ] Sym (a+b) := rename (Fin.castAdd b)
abbrev R (a b : ℕ) : Sym b →ₐ[ℂ] Sym (a+b) := rename (Fin.natAdd a)

theorem form_single (i : Fin n) : linearForm (EuclideanSpace.single i 1) = X i := by
  simp [linearForm,EuclideanSpace.single,PiLp.single_apply,apply_ite,ite_mul]

theorem form_ext (f g : Sym a →ₐ[ℂ] Sym b)
    (h : ∀ x, f (linearForm x) = g (linearForm x)) (p : Sym a) : f p = g p := by
  suffices f = g by rw [this]
  ext i : 1
  simpa only [form_single] using h (EuclideanSpace.single i 1)

theorem form_join (x : V a) (y : V b) :
    linearForm (joinV x y) = L a b (linearForm x) + R a b (linearForm y) := by
  have hl (i : Fin a) : joinV x y (Fin.castAdd b i) = x i := by
    change (split a b (joinV x y)).ofLp.1 i = x i
    simp [joinV]
  have hr (i : Fin b) : joinV x y (Fin.natAdd a i) = y i := by
    change (split a b (joinV x y)).ofLp.2 i = y i
    simp [joinV]
  unfold linearForm L R
  rw [← Equiv.sum_comp (@finSumFinEquiv a b), Fintype.sum_sum_type]
  simp [hl,hr]

@[simp] theorem form_zero : linearForm (0 : V n) = 0 := by simp [linearForm]
@[simp] theorem join_zero : joinV (0 : V a) (0 : V b) = 0 := by
  change (split a b).symm 0 = _
  rw [map_zero]

theorem left_form (x : V a) : L a b (linearForm x) = linearForm (joinV x (0 : V b)) := by
  simp [form_join]
theorem right_form (x : V b) : R a b (linearForm x) = linearForm (joinV (0 : V a) x) := by
  simp [form_join]

theorem tensor_natural (f : V a →ₗᵢ[ℝ] V c) (g : V b →ₗᵢ[ℝ] V d)
    (h : V (a+b) →ₗᵢ[ℝ] V (c+d))
    (e : ∀ x y, h (joinV x y) = joinV (f x) (g y)) (p : Sym a) (q : Sym b) :
    push h (tensor p q) = tensor (push f p) (push g q) := by
  change push h (L a b p * R a b q) = L c d _ * R c d _
  rw [map_mul]
  congr 1
  · apply form_ext ((push h).comp (L a b)) ((L c d).comp (push f))
    intro x
    simp only [AlgHom.comp_apply, left_form, push_form, e, map_zero]
  · apply form_ext ((push h).comp (R a b)) ((R c d).comp (push g))
    intro x
    simp only [AlgHom.comp_apply, right_form, push_form, e, map_zero]

theorem tensor_swap (h : V (a+b) →ₗᵢ[ℝ] V (b+a))
    (e : ∀ x y, h (joinV x y) = joinV y x) (p : Sym a) (q : Sym b) :
    push h (tensor p q) = tensor q p := by
  change push h (L a b p * R a b q) = L b a q * R b a p
  rw [map_mul, mul_comm (L b a q)]
  congr 1
  · apply form_ext ((push h).comp (L a b)) (R b a)
    intro x
    simp only [AlgHom.comp_apply, left_form, right_form, push_form, e]
  · apply form_ext ((push h).comp (R a b)) (L b a)
    intro x
    simp only [AlgHom.comp_apply, left_form, right_form, push_form, e]

theorem tensor_assoc (h : V (a+(b+c)) →ₗᵢ[ℝ] V (a+b+c))
    (e : ∀ x y z, h (joinV x (joinV y z)) = joinV (joinV x y) z)
    (p : Sym a) (q : Sym b) (r : Sym c) :
    push h (tensor p (tensor q r)) = tensor (tensor p q) r := by
  change push h (L a (b+c) p * R a (b+c) (L b c q * R b c r)) =
    L (a+b) c (L a b p * R a b q) * R (a+b) c r
  simp only [map_mul, mul_assoc]
  congr 1
  · apply form_ext ((push h).comp (L a (b+c))) ((L (a+b) c).comp (L a b))
    intro x
    simp only [AlgHom.comp_apply,left_form,push_form]
    rw [← join_zero (a := b) (b := c), e]
  congr 1
  · apply form_ext ((push h).comp ((R a (b+c)).comp (L b c))) ((L (a+b) c).comp (R a b))
    intro x
    simp only [AlgHom.comp_apply,left_form,right_form,push_form,e]
  · apply form_ext ((push h).comp ((R a (b+c)).comp (R b c))) (R (a+b) c)
    intro x
    simp only [AlgHom.comp_apply,right_form,push_form,e,join_zero]

def occurs (u : Raw n) (P : OnePoint (V n) → Sym n → Prop) :=
  ∃ i, P (u.2.2.label i) (u.2.2.vec i)

theorem occurs_ext {u v : Raw n} (h : ∀ P, occurs u P ↔ occurs v P) :
    project u = project v := by
  apply Quotient.sound
  change fiber u = fiber v
  funext x
  unfold fiber
  congr 1
  exact Set.ext fun p => h (fun l q => l = OnePoint.some x ∧ q = p)

theorem occurs_cross (u : Raw a) (v : Raw b) (P) :
    occurs (crossRaw u v) P ↔ occurs u (fun x p => occurs v
      (fun y q => P (joinLabel x y) (tensor p q))) := by
  unfold occurs
  let e := @finProdFinEquiv u.1 v.1
  exact (e.symm.exists_congr_right (q := fun ij =>
    P (joinLabel (u.2.2.label ij.1) (v.2.2.label ij.2))
      (tensor (u.2.2.vec ij.1) (v.2.2.vec ij.2)))).trans Prod.exists

theorem occurs_move (p : Total m n) (u : Raw m) (P) :
    occurs (move p u) P ↔ occurs u (fun x r => P (translate p x) (push p.emb r)) := Iff.rfl

theorem occurs_congr {P Q : OnePoint (V n) → Sym n → Prop} {u : Raw n}
    (h : ∀ x p, P x p ↔ Q x p) : occurs u P ↔ occurs u Q :=
  exists_congr fun _ => h _ _

theorem mul_swap (u : Config a) (v : Config b) :
    mul u v = act (sw b a) (mul v u) := by
  obtain ⟨t,he,ht,_⟩ := swReal (0 : V b) (0 : V a)
  have h (y : V b) (x : V a) : t.emb (joinV y x) = joinV x y := by
    obtain ⟨w,hw,_,h⟩ := swReal y x
    rw [he] at hw
    cases OnePoint.coe_injective hw
    exact h
  rw [he]
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      change project (crossRaw u v) = project (move t (crossRaw v u))
      apply occurs_ext
      intro P
      rw [occurs_cross, occurs_move, occurs_cross]
      conv_rhs => unfold occurs; rw [exists_comm]
      apply exists_congr
      intro i
      apply exists_congr
      intro j
      dsimp only
      rw [tensor_swap _ h]
      cases u.2.2.label i using OnePoint.rec <;> cases v.2.2.label j using OnePoint.rec <;>
        simp [joinLabel,translate,h,ht]

theorem mul_assoc_law (u : Config a) (v : Config b) (w : Config c) :
    mul (mul u v) w = act (re a b c) (mul u (mul v w)) := by
  obtain ⟨t,he,ht,_⟩ := reReal (0 : V a) (0 : V b) (0 : V c)
  have h (x : V a) (y : V b) (z : V c) :
      t.emb (joinV x (joinV y z)) = joinV (joinV x y) z := by
    obtain ⟨r,hr,_,h⟩ := reReal x y z
    rw [he] at hr
    cases OnePoint.coe_injective hr
    exact h
  rw [he]
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      induction w using Quotient.inductionOn with
      | _ w =>
        change project (crossRaw (crossRaw u v) w) = project (move t (crossRaw u (crossRaw v w)))
        apply occurs_ext
        intro P
        rw [occurs_cross, occurs_cross, occurs_move, occurs_cross]
        apply occurs_congr
        intro x p
        rw [occurs_cross]
        apply occurs_congr
        intro y q
        apply occurs_congr
        intro z r
        rw [tensor_assoc _ h]
        cases x using OnePoint.rec <;> cases y using OnePoint.rec <;>
          cases z using OnePoint.rec <;> simp [joinLabel,translate,h,ht]

theorem right_unit (u : Config a) : mul u (eta (OnePoint.some (0 : V 0))) = u := by
  induction u using Quotient.inductionOn with
  | _ u =>
    change project (crossRaw u (single (OnePoint.some (0 : V 0)))) = project u
    apply occurs_ext
    intro P
    rw [occurs_cross]
    apply occurs_congr
    intro x p
    have e : tensor p (1 : Sym 0) = p := by
      change L a 0 p * R a 0 1 = p
      rw [map_one,mul_one]
      apply form_ext (L a 0) (AlgHom.id ℂ (Sym a))
      intro y
      rw [left_form]
      exact congrArg linearForm (joinZero y 0)
    change (∃ _ : Fin 1, P (joinLabel x (OnePoint.some (0 : V 0))) (tensor p (1 : Sym 0))) ↔ _
    rw [e, exists_const_iff]
    cases x using OnePoint.rec <;> simp [joinLabel,joinV,joinZero, show Nonempty (Fin 1) from ⟨0⟩]

theorem mul_base_left (v : Config b) : mul (empty a) v = empty (a+b) := by
  induction v using Quotient.inductionOn with
  | _ v =>
    apply occurs_ext
    intro P
    rw [occurs_cross]
    exact ⟨fun ⟨i,_⟩ => Fin.elim0 i, fun ⟨i,_⟩ => Fin.elim0 i⟩

theorem mul_base_right (u : Config a) : mul u (empty b) = empty (a+b) := by
  rw [mul_swap,mul_base_left,act_base]

theorem mul_nat (i : J a c) (j : J b d) (u : Config a) (v : Config b) :
    mul (act i u) (act j v) = act (directSum i j) (mul u v) := by
  cases i using OnePoint.rec with
  | infty => exact mul_base_left _
  | coe p =>
    cases j using OnePoint.rec with
    | infty => exact mul_base_right _
    | coe q =>
      let t : Total (a+b) (c+d) :=
        ⟨(split c d).symm.toLinearIsometry.comp
          ((block p.emb q.emb).comp (split a b).toLinearIsometry),
          joinV p.vec q.vec, by
            intro x
            unfold joinV
            change inner ℝ ((split c d).symm _) ((split c d).symm _) = _
            rw [LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
            exact (congrArg₂ (· + ·) (p.perp _) (q.perp _)).trans (add_zero _)⟩
      have he (x : V a) (y : V b) : t.emb (joinV x y) = joinV (p.emb x) (q.emb y) := by
        change (split c d).symm (block _ _ (split a b ((split a b).symm _))) = _
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl
      have ht (x : V a) (y : V b) : t.vec + t.emb (joinV x y) =
          joinV (p.vec + p.emb x) (q.vec + q.emb y) := by
        rw [he]
        change joinV _ _ + _ = _
        unfold joinV
        rw [← map_add]
        rfl
      induction u using Quotient.inductionOn with
      | _ u =>
        induction v using Quotient.inductionOn with
        | _ v =>
          change project (crossRaw (move p u) (move q v)) = project (move t (crossRaw u v))
          apply occurs_ext
          intro P
          rw [occurs_cross, occurs_move, occurs_move, occurs_cross]
          apply occurs_congr
          intro x r
          rw [occurs_move]
          apply occurs_congr
          intro y s
          rw [tensor_natural _ _ _ he]
          cases x using OnePoint.rec <;> cases y using OnePoint.rec <;>
            simp only [translate,joinLabel,ht]

section Families
open scoped Pointwise
variable {T : Type} [TopologicalSpace T]

structure Family (f : T → Sym n) : Prop where
  bound : ∃ s : Finset (Exps n), ∀ t, (f t).support ⊆ s
  coeff : ∀ d, Continuous (fun t => (f t).coeff d)

theorem Family.const (p : Sym n) : Family (fun _ : T => p) :=
  ⟨⟨_,fun _ => Finset.Subset.refl _⟩, fun _ => continuous_const⟩

theorem Family.scalar {f : T → ℂ} (h : Continuous f) :
    Family (n := n) (fun t => C (f t)) := by
  refine ⟨⟨{0},fun t d hd => ?_⟩, fun d => ?_⟩
  · simp [mem_support_iff, coeff_C] at hd
    exact Finset.mem_singleton.mpr hd.1.symm
  · by_cases e : 0 = d <;> simp [coeff_C,e,h,continuous_const]

theorem Family.add {p q : T → Sym n} (hp : Family p) (hq : Family q) :
    Family (fun t => p t + q t) := by
  obtain ⟨s,hs⟩ := hp.bound
  obtain ⟨r,hr⟩ := hq.bound
  refine ⟨⟨s ∪ r, fun t => support_add.trans (Finset.union_subset_union (hs t) (hr t))⟩,?_⟩
  intro d
  simp
  exact (hp.coeff d).add (hq.coeff d)

theorem Family.mul {p q : T → Sym n} (hp : Family p) (hq : Family q) :
    Family (fun t => p t * q t) := by
  obtain ⟨s,hs⟩ := hp.bound
  obtain ⟨r,hr⟩ := hq.bound
  refine ⟨⟨s + r, fun t => (support_mul _ _).trans (Finset.add_subset_add (hs t) (hr t))⟩,?_⟩
  intro d
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun i _ => (hp.coeff i.1).mul (hq.coeff i.2)

theorem Family.sum {ι : Type} (s : Finset ι) (p : ι → T → Sym n) (h : ∀ i, Family (p i)) :
    Family (fun t => ∑ i ∈ s, p i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Family.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Family.map {p : T → Sym m} (hp : Family p) (f : T → Sym m →ₐ[ℂ] Sym n)
    (h : ∀ i, Family (fun t => f t (X i))) : Family (fun t => f t (p t)) := by
  have fixed (q : Sym m) : Family (fun t => f t q) := by
    induction q using MvPolynomial.induction_on with
    | C r => simp only [algHom_C]; exact Family.const _
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul]; exact hp.mul (h i)
  obtain ⟨s,hs⟩ := hp.bound
  have he (t : T) : f t (p t) = ∑ d ∈ s, C ((p t).coeff d) * f t (monomial d 1) := by
    have e : p t = ∑ d ∈ s, C ((p t).coeff d) * monomial d 1 := by
      simp only [C_mul_monomial,mul_one]
      apply (as_sum _).trans
      apply Finset.sum_subset (hs t)
      intro d _ hd
      simp [notMem_support_iff.mp hd]
    conv_lhs => rw [e]
    simp only [map_sum, map_mul, algHom_C]
    rfl
  simp_rw [he]
  exact Family.sum s (fun d t => C ((p t).coeff d) * f t (monomial d 1))
    (fun d => (Family.scalar (hp.coeff d)).mul (fixed _))

theorem Family.vec {g : T → Frame n k s} (hg : Continuous g) (i : Fin k) :
    Family (fun t => (g t).vec i) :=
  ⟨⟨s,fun t => (g t).bound i⟩, fun d => (frame_coeff i d).comp hg⟩

theorem Family.push {p : T → Sym m} (hp : Family p) (f : T → V m →ₗᵢ[ℝ] V n)
    (h : ∀ x, Continuous (fun t => f t x)) :
    Family (fun t => ConfigurationSpec.push (f t) (p t)) := by
  apply hp.map (fun t => ConfigurationSpec.push (f t))
  intro i
  simp_rw [push_var, linearForm]
  apply Family.sum Finset.univ (fun j t =>
    C ((f t (EuclideanSpace.single i 1) j : ℝ) : ℂ) * X j)
  intro j
  exact (Family.scalar (Complex.continuous_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp (h _)))).mul (Family.const _)

theorem project_cont : Continuous (@project n) := continuous_quotient_mk'

theorem continuous_raw {u : T → Raw n} (r : ℕ) (l : T → Fin r → OnePoint (V n))
    (v : T → Fin r → Sym n) (hl : ∀ i, Continuous (fun t => l t i))
    (hv : ∀ i, Family (fun t => v t i))
    (ho : ∀ t i j, herm (v t i) (v t j) = if i = j then 1 else 0)
    (he : ∀ t, project (u t) = project (assemble (l t) (v t) (ho t))) :
    Continuous (fun t => project (u t)) := by
  choose b hb using fun i => (hv i).bound
  let S := Finset.univ.biUnion b
  let F (t : T) : Frame n r S :=
    ⟨l t, v t, fun i _ hd => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hb i t hd⟩, ho t⟩
  have hc : Continuous F := by
    apply continuous_induced_rng.mpr
    exact (continuous_pi hl).prodMk (continuous_pi fun i =>
      continuous_pi fun d => (hv i).coeff d.val)
  have e (t : T) : project (u t) = project ⟨r,S,F t⟩ :=
    (he t).trans (relabel (Equiv.refl (Fin r)) (fun _ => rfl) (fun _ => rfl))
  simp_rw [e]
  exact project_cont.comp (continuous_sigmaMk.comp (continuous_sigmaMk.comp hc))
end Families

open private total0 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched

def origin (n : ℕ) : V n ≃ₜ Total 0 n where
  toFun x := ⟨LinearMap.isometryOfInner (0 : V 0 →ₗ[ℝ] V n) (by
    intro u v; rw [Subsingleton.elim u 0]; simp), x, by
    intro u; rw [Subsingleton.elim u 0]; simp⟩
  invFun := Total.vec
  left_inv _ := rfl
  right_inv _ := total0 rfl
  continuous_toFun := continuous_induced_rng.mpr (continuous_const.prodMk continuous_id)
  continuous_invFun := closed_coords.continuous.snd

def sphereAct (j : J m n) (x : OnePoint (V m)) : OnePoint (V n) :=
  (origin n).onePointCongr.symm (compose j ((origin m).onePointCongr x))

theorem sphereAct_cont : Continuous (fun p : J m n × OnePoint (V m) => sphereAct p.1 p.2) :=
  (origin n).onePointCongr.symm.continuous.comp (Enriched.compC.comp
    (continuous_fst.prodMk ((origin m).onePointCongr.continuous.comp continuous_snd)))

theorem sphereAct_some (p : Total m n) (x : OnePoint (V m)) :
    sphereAct (OnePoint.some p) x = translate p x := by
  cases x using OnePoint.rec <;> rfl

theorem joinLabel_cont : Continuous (fun p : OnePoint (V a) × OnePoint (V b) =>
    joinLabel p.1 p.2) := by
  have he (p : OnePoint (V a) × OnePoint (V b)) :
      joinLabel p.1 p.2 = (origin (a+b)).onePointCongr.symm
        (directSum ((origin a).onePointCongr p.1) ((origin b).onePointCongr p.2)) := by
    obtain ⟨x,y⟩ := p
    cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> rfl
  simp_rw [he]
  exact (origin _).onePointCongr.symm.continuous.comp (Enriched.dsC.comp
    (((origin a).onePointCongr.continuous.comp continuous_fst).prodMk
      ((origin b).onePointCongr.continuous.comp continuous_snd)))

theorem stage_mul {l : ℕ} {r : Finset (Exps m)} :
    Continuous (fun p : Frame m l r × Frame n k s =>
      project (crossRaw ⟨l,r,p.1⟩ ⟨k,s,p.2⟩)) := by
  let e := (@finProdFinEquiv l k).symm
  refine continuous_raw (l*k)
    (fun p i => joinLabel (p.1.label (e i).1) (p.2.label (e i).2))
    (fun p i => tensor (p.1.vec (e i).1) (p.2.vec (e i).2)) ?_ ?_
    (fun p => (crossRaw ⟨l,r,p.1⟩ ⟨k,s,p.2⟩).2.2.orth) (fun p => rfl)
  · intro i
    exact joinLabel_cont.comp (((frame_label _).comp continuous_fst).prodMk
      ((frame_label _).comp continuous_snd))
  · intro i
    exact ((Family.vec continuous_fst (e i).1).map (fun _ => L m n)
      (fun _ => Family.const _)).mul ((Family.vec continuous_snd (e i).2).map
        (fun _ => R m n) (fun _ => Family.const _))

theorem raw_param {T Z : Type} [TopologicalSpace T] [TopologicalSpace Z]
    (f : Raw n × T → Z) (h : ∀ k s, Continuous (fun p : Frame n k s × T =>
      f (⟨k,s,p.1⟩,p.2))) : Continuous f := by
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro k
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  exact continuous_sigma (h k)

theorem raw_param_right {T Z : Type} [TopologicalSpace T] [TopologicalSpace Z]
    (f : T × Raw n → Z) (h : ∀ k s, Continuous (fun p : T × Frame n k s =>
      f (p.1,⟨k,s,p.2⟩))) : Continuous f := by
  have hc : Continuous (f ∘ Prod.swap) := raw_param _ (fun k s => (h k s).comp continuous_swap)
  exact hc.comp continuous_swap

theorem raw_mul : Continuous (fun p : Raw m × Raw n => project (crossRaw p.1 p.2)) :=
  raw_param _ fun k s => raw_param_right _ fun l r =>
    stage_mul (m := m) (n := n) (l := k) (r := s) (k := l) (s := r)

open private continuous_kprod_lift_left continuous_kprod_lift_right
  continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

set_option synthInstance.maxHeartbeats 150000 in
theorem raw_cg (n : ℕ) : UCompactlyGeneratedSpace.{0} (Raw n) := by
  have : FirstCountableTopology (OnePoint (V n)) :=
    (onePointEquivSphereOfFinrankEq (V := V n) (ι := Fin (n+1))
      (by simp [V])).isInducing.firstCountableTopology
  have (k : ℕ) (s : Finset (Exps n)) : FirstCountableTopology (Frame n k s) :=
    (show Topology.IsInducing (fun a : Frame n k s =>
      (a.label, fun j (d : s) => (a.vec j).coeff d.val)) from ⟨rfl⟩).firstCountableTopology
  infer_instance

theorem mul_cont (m n : ℕ) : Continuous (X := Spaces.product (level m) (level n))
    (fun p => mul (m := m) (n := n) p.1 p.2) := by
  have hm := raw_cg m
  have hn := raw_cg n
  change @Continuous (Config m × Config n) (Config (m+n)) (TopologicalSpace.compactlyGenerated.{0} (Config m × Config n)) inferInstance
    (fun p : Config m × Config n => mul p.1 p.2)
  apply continuous_kprod_lift_left (isQuotientMap_quotient_mk' (s := rel m))
  apply continuous_kprod_lift_right (isQuotientMap_quotient_mk' (s := rel n))
  exact @Continuous.comp _ _ _ (TopologicalSpace.compactlyGenerated.{0} (Raw m × Raw n)) _ _ id _ raw_mul continuous_from_kification_id

abbrev Disk (m n : ℕ) := {p : Total m n // ‖p.vec‖ ≤ 0}

def center (p : Total m n) : Disk m n :=
  ⟨⟨p.emb,0,by simp⟩, by simp⟩

theorem center_cont : Continuous (@center m n) := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  exact closed_coords.continuous.fst.prodMk continuous_const

def agrees (p : J m n × Disk m n) : Prop :=
  ∀ t : Total m n, p.1 = OnePoint.some t → p.2 = center t

theorem agrees_closed : IsClosed {p : J m n × Disk m n | agrees p} := by
  let e : Total m n × Disk m n → J m n × Disk m n := Prod.map OnePoint.some id
  have he : Topology.IsOpenEmbedding e :=
    OnePoint.isOpenEmbedding_coe.prodMap Topology.IsOpenEmbedding.id
  have ho : IsOpen {p : Total m n × Disk m n | p.2 ≠ center p.1} :=
    (isClosed_eq continuous_snd (center_cont.comp continuous_fst)).isOpen_compl
  apply isOpen_compl_iff.mp
  convert he.isOpenMap _ ho using 1
  ext ⟨j,d⟩
  cases j using OnePoint.rec <;> simp [e,agrees,Set.mem_image,Prod.map]

section Resolve
variable {T : Type} [TopologicalSpace T]

theorem resolve {Z : Type} [TopologicalSpace Z] (j : T → J m n) (hj : Continuous j)
    (f : T → Z) (g : T × Disk m n → Z) (hg : Continuous g)
    (he : ∀ t d, agrees (j t,d) → g (t,d) = f t)
    (z : Z) (hz : ∀ t, j t = ∞ → f t = z) : Continuous f := by
  by_cases h : Nonempty (Disk m n)
  · have : CompactSpace (Disk m n) := isCompact_iff_compactSpace.mp (compact_disk 0)
    let A : Set (T × Disk m n) := {p | agrees (j p.1,p.2)}
    have hA : IsClosed A := agrees_closed.preimage
      ((hj.comp continuous_fst).prodMk continuous_snd)
    apply continuous_iff_isClosed.mpr
    intro s hs
    have e : f ⁻¹' s = Prod.fst '' (A ∩ g ⁻¹' s) := by
      ext t
      constructor
      · intro ht
        have ex : ∃ d, agrees (j t,d) := by
          cases j t using OnePoint.rec with
          | infty => exact ⟨h.some,by simp [agrees]⟩
          | coe p => exact ⟨center p,by simp [agrees]⟩
        obtain ⟨d,hd⟩ := ex
        exact ⟨(t,d), ⟨hd, show g (t,d) ∈ s by rw [he _ _ hd]; exact ht⟩, rfl⟩
      · rintro ⟨⟨t,d⟩,⟨ha,hb⟩,rfl⟩
        change f t ∈ s
        rw [← he t d ha]
        exact hb
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ (hA.inter (hs.preimage hg))
  · have hf (t : T) : f t = z := by
      apply hz
      cases j t using OnePoint.rec with
      | infty => rfl
      | coe p => exact (h ⟨center p⟩).elim
    rw [show f = fun _ => z from funext hf]
    exact continuous_const
end Resolve

def lifted (j : J m n) (d : Disk m n) (u : Raw m) : Raw n :=
  assemble (fun i => sphereAct j (u.2.2.label i)) (fun i => push d.val.emb (u.2.2.vec i))
    (fun i l => (push_herm _ _ _).trans (u.2.2.orth i l))

theorem lifted_eq (j : J m n) (d : Disk m n) (u : Raw m) (h : agrees (j,d)) :
    project (lifted j d u) = act j (project u) := by
  cases j using OnePoint.rec with
  | infty =>
    change project _ = empty n
    apply Quotient.sound
    change fiber (lifted _ d u) = fiber _
    funext x
    rw [(fiber_bot _ _).mpr (by
      rintro ⟨i,hi⟩
      change sphereAct (∞ : J m n) (u.2.2.label i) = _ at hi
      cases u.2.2.label i using OnePoint.rec <;> contradiction),
      (fiber_bot _ _).mpr (by simp)]
  | coe p =>
    have he : d = center p := h p rfl
    subst d
    change project (lifted _ _ u) = project (move p u)
    refine relabel ?_ ?_ ?_
    · exact Equiv.refl (Fin u.1)
    · exact fun i => sphereAct_some p (u.2.2.label i)
    · exact fun _ => rfl

theorem stage_act {r : Finset (Exps m)} :
    Continuous (fun p : Frame m k r × J m n => act p.2 (project ⟨k,r,p.1⟩)) := by
  refine resolve Prod.snd continuous_snd _
    (fun p => project (lifted p.1.2 p.2 ⟨k,r,p.1.1⟩)) ?_
    (fun t d h => lifted_eq _ _ _ h) (empty n) ?_
  · refine continuous_raw k (fun p i => sphereAct p.1.2 (p.1.1.label i))
      (fun p i => push p.2.val.emb (p.1.1.vec i)) ?_ ?_
      (fun p => (lifted p.1.2 p.2 ⟨k,r,p.1.1⟩).2.2.orth) (fun _ => rfl)
    · intro i
      exact sphereAct_cont.comp (continuous_fst.snd.prodMk
        ((frame_label i).comp continuous_fst.fst))
    · intro i
      have hv : Family (fun p : (Frame m k r × J m n) × Disk m n => p.1.1.vec i) :=
        Family.vec (g := fun p : (Frame m k r × J m n) × Disk m n => p.1.1) continuous_fst.fst i
      refine hv.push (fun p => p.2.val.emb) ?_
      intro x
      exact (continuous_apply x).comp (closed_coords.continuous.fst.comp
        (continuous_subtype_val.comp continuous_snd))
  · rintro ⟨x,j⟩ hj
    change j = ∞ at hj
    subst j
    rfl

theorem act_cont (m n : ℕ) :
    Continuous (fun p : J m n × Config m => act p.1 p.2) := by
  apply (isQuotientMap_quotient_mk' (s := rel m)).continuous_lift_prod_right
  have hc : Continuous (fun p : Raw m × J m n => act p.2 (project p.1)) :=
    raw_param _ (fun _ _ => stage_act)
  exact hc.comp continuous_swap

theorem valid : IsSpectrum (diagram act) where
  convenient := convenient
  continuous := act_cont
  infinity := by intros; rfl
  based := act_base
  identity := fun _ => act_id
  composition := act_comp

def ku : OrthogonalSpectrum.{0} := ⟨diagram act, valid⟩

def multiplication : ConvolutionSpec.Pairing ku ku ku where
  pair := fun _ _ => mul
  cont := mul_cont
  left := fun _ _ => mul_base_left
  right := fun _ _ => mul_base_right
  nat := mul_nat

theorem ringExists : RingExists := by
  refine ⟨act,valid,fun _ _ => act_formula,fun _ => ⟨eta_cont,eta_infty⟩,
    fun _ _ => act_eta, multiplication, fun _ _ => mul_formula,
    fun a b c => ⟨re a b c, reReal, mul_assoc_law⟩,
    fun a b => ⟨sw b a, swReal, mul_swap⟩,
    fun a => ⟨sw a 0, unit a, unitReal, ?_⟩⟩
  intro x
  change Config a at x
  change mul (eta (OnePoint.some (0 : V 0))) x = act (sw a 0) x ∧
    mul x (eta (OnePoint.some (0 : V 0))) = act (unit a) x
  rw [mul_swap (eta _) x, right_unit, act_id]
  exact ⟨rfl,rfl⟩

end IndexGeometry.TOP05.Configuration
