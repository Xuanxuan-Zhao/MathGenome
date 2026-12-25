import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06_Candidates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_AlgebraicDefs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace JointGeometry.GEO02_C05_06_Candidates

open Polynomial
open JointGeometry.GEO02_C05_06_Candidates.Specs (decode)
open scoped BigOperators

noncomputable def addCandidate := Specs.addValue
noncomputable def mulCandidate := Specs.mulValue
noncomputable def negCandidate := Specs.negValue
noncomputable def invCandidate := Specs.invValue

private theorem addSecond_degree (g : ℚ[X]) :
    (Specs.addSecond g).natDegree ≤ g.natDegree := by
  unfold Specs.addSecond
  rw [← eval₂_map]
  change ((g.map C).comp (C X - X)).natDegree ≤ g.natDegree
  refine natDegree_comp_le.trans ?_
  have h : (C (X : ℚ[X]) - X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  simpa using Nat.mul_le_mul (natDegree_map_le (p := g) (f := C)) h

private theorem mulSecond_degree (g : ℚ[X]) :
    (Specs.mulSecond g).natDegree ≤ g.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp only [Specs.mulSecond, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  simp [coeff_monomial, show g.natDegree - i ≠ j by omega]

private theorem eval_addSecond {R : Type*} [CommRing R] (g : ℚ[X])
    (φ : ℚ[X] →+* R) (x : R) :
    ((Specs.addSecond g).map φ).eval x = g.eval₂ (φ.comp C) (φ X - x) := by
  rw [← eval₂_eq_eval_map]
  change eval₂RingHom φ x (g.eval₂ (C.comp C) (C X - X)) = _
  rw [hom_eval₂]
  rw [← RingHom.comp_assoc, eval₂RingHom_comp_C]
  simp

private theorem eval_mulSecond {R : Type*} [CommRing R] (g : ℚ[X])
    (φ : ℚ[X] →+* R) (x : R) :
    ((Specs.mulSecond g).map φ).eval x =
      ∑ i ∈ Finset.range (g.natDegree + 1),
        φ (C (g.coeff i)) * (φ X)^i * x^(g.natDegree - i) := by
  rw [← eval₂_eq_eval_map]
  simp only [Specs.mulSecond, eval₂_finsetSum, eval₂_monomial]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]

/-- After extending the constants, the split resultant formula is a product over
constant roots. The specified first degree stays exact under this extension. -/
private theorem resultant_nonzero (f : ℚ[X]) (q : ℚ[X][X]) (n : ℕ)
    (hf : f ≠ 0) (hq : q.natDegree ≤ n)
    (hnz : ∀ c : AlgebraicClosure ℚ,
      (q.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))).eval (C c) ≠ 0) :
    (f.map C).resultant q f.natDegree n ≠ 0 := by
  let K := AlgebraicClosure ℚ
  let i : ℚ →+* K := algebraMap ℚ K
  let φ : ℚ[X] →+* K[X] := mapRingHom i
  let F : K[X] := f.map i
  have hF : F.Splits := IsAlgClosed.splits F
  have hfmap : (f.map C).map φ = F.map C := by
    rw [map_map, map_map]
    congr 1
    ext a
    simp [φ]
  have hdeg : (F.map C : K[X][X]).natDegree = f.natDegree := by
    rw [natDegree_map_eq_of_injective C_injective, natDegree_map_eq_of_injective i.injective]
  intro h
  have hh := congrArg φ h
  rw [map_zero, ← resultant_map_map, hfmap, ← hdeg,
    resultant_eq_prod_eval _ _ _ (natDegree_map_le.trans hq) (hF.map _)] at hh
  have hleading : (F.map C : K[X][X]).leadingCoeff ≠ 0 := by
    exact leadingCoeff_ne_zero.mpr (map_ne_zero (map_ne_zero hf))
  refine (mul_ne_zero (pow_ne_zero _ hleading) ?_) hh
  rw [hF.roots_map_of_injective C_injective, Multiset.map_map]
  simp only [ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map, Function.comp_apply]
  rintro ⟨c, _, hc⟩
  exact hnz c hc

private theorem resultant_vanishes (f : ℚ[X]) (q : ℚ[X][X]) (n : ℕ)
    (hf : f ≠ 0) (hq : q.natDegree ≤ n) (a t : ℝ)
    (ha : f.eval₂ (algebraMap ℚ ℝ) a = 0)
    (ht : (q.map (eval₂RingHom (algebraMap ℚ ℝ) t)).eval a = 0) :
    ((f.map C).resultant q f.natDegree n).eval₂ (algebraMap ℚ ℝ) t = 0 := by
  let φ := eval₂RingHom (algebraMap ℚ ℝ) t
  let F := f.map (algebraMap ℚ ℝ)
  have hF : (f.map C).map φ = F := by
    rw [map_map, eval₂RingHom_comp_C]
  have hF0 : F ≠ 0 := map_ne_zero hf
  have hd : F.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective _
  have ha' : F.eval a = 0 := by simpa [F, eval₂_eq_eval_map] using ha
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr ha'
  have hp0 : p ≠ 0 := by
    intro h
    exact hF0 (by simp [hp, h])
  have hdeg : (X - C a).natDegree + p.natDegree = f.natDegree := by
    rw [← natDegree_mul (X_sub_C_ne_zero a) hp0, ← hp, hd]
  change φ ((f.map C).resultant q f.natDegree n) = 0
  rw [← resultant_map_map, hF, ← hdeg, hp,
    resultant_mul_left _ _ _ _ (natDegree_map_le.trans hq), natDegree_X_sub_C,
    resultant_X_sub_C_left _ _ a (natDegree_map_le.trans hq)]
  rw [show (q.map φ).eval a = 0 from ht, zero_mul]

private theorem degree_pos_ne_zero {p : ℚ[X]} (h : 0 < p.natDegree) : p ≠ 0 := by
  intro hz
  simp [hz] at h

theorem add_correct : Specs.addCorrect := by
  intro f g a b ha hb
  refine ⟨resultant_nonzero _ _ _ (degree_pos_ne_zero f.positive_degree)
    (addSecond_degree _) ?_, resultant_vanishes _ _ _
    (degree_pos_ne_zero f.positive_degree) (addSecond_degree _) _ _ ha.2.2 ?_⟩
  · intro c
    rw [eval_addSecond]
    let i := algebraMap ℚ (AlgebraicClosure ℚ)
    rw [show (mapRingHom i).comp C = C.comp i by ext q; simp,
      coe_mapRingHom, map_X, ← eval₂_map]
    change ((g.polynomial.map i).comp (X - C c)) ≠ 0
    have hd : ((g.polynomial.map i).comp (X - C c)).natDegree = g.polynomial.natDegree := by
      rw [natDegree_comp, natDegree_X_sub_C, mul_one, natDegree_map_eq_of_injective i.injective]
    intro hz
    have hpos := g.positive_degree
    simp [hz] at hd
    omega
  · rw [eval_addSecond]
    simpa [eval₂RingHom_comp_C] using hb.2.2

theorem mul_correct : Specs.mulCorrect := by
  intro f g a b ha hb
  refine ⟨resultant_nonzero _ _ _ (degree_pos_ne_zero f.positive_degree)
    (mulSecond_degree _) ?_, resultant_vanishes _ _ _
    (degree_pos_ne_zero f.positive_degree) (mulSecond_degree _) _ _ ha.2.2 ?_⟩
  · intro c
    rw [eval_mulSecond]
    intro hz
    have hc := congrArg (fun p : (AlgebraicClosure ℚ)[X] => p.coeff g.polynomial.natDegree) hz
    change _ = 0 at hc
    rw [finsetSum_coeff, Finset.sum_eq_single g.polynomial.natDegree] at hc
    · exact degree_pos_ne_zero g.positive_degree (by simpa using hc)
    · intro i hi hne
      rw [coe_mapRingHom, map_C, map_X, ← C_pow]
      rw [mul_assoc, mul_comm (X ^ i), ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
      simp [Ne.symm hne]
    · simp
  · rw [eval_mulSecond]
    have hb' := hb.2.2
    rw [eval₂_eq_sum_range] at hb'
    let d := g.polynomial.natDegree
    -- Clear powers in the expanded product without dividing by the input.
    calc
      _ = (a : ℝ)^d * ∑ i ∈ Finset.range (d + 1),
          algebraMap ℚ ℝ (g.polynomial.coeff i) * (b : ℝ)^i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hle : i ≤ d := by simpa using hi
        simp only [coe_eval₂RingHom, eval₂_C, eval₂_X, mul_pow]
        rw [← Nat.add_sub_of_le hle, pow_add]
        ring
      _ = 0 := by rw [hb', mul_zero]

theorem neg_correct : Specs.negCorrect := by
  intro f a ha
  refine ⟨fun h => degree_pos_ne_zero f.positive_degree (comp_neg_X_eq_zero_iff.mp h), ?_⟩
  rw [Specs.negValue, eval₂_comp]
  simpa using ha.2.2

theorem inv_correct : Specs.invCorrect := by
  intro f a ha hne
  let _ := invertibleOfNonzero hne
  exact ⟨fun h => degree_pos_ne_zero f.positive_degree (reverse_eq_zero.mp h),
    by simpa [Specs.invValue, invOf_eq_inv] using
      (eval₂_reverse_eq_zero_iff (algebraMap ℚ ℝ) (a : ℝ) f.polynomial).mpr ha.2.2⟩


section Coefficients

variable {A R : Type*} [CommRing R]

private def plus (add : A → A → A) : List A → List A → List A
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => add x y :: plus add xs ys

private def times (zero : A) (add mul : A → A → A) : List A → List A → List A
  | [], _ => []
  | x :: xs, ys => plus add (ys.map (mul x)) (zero :: times zero add mul xs ys)

private noncomputable def interpret (v : A → R) (t : R) : List A → R
  | [] => 0
  | a :: as => v a + t * interpret v t as

private theorem interpret_plus (v : A → R) (t : R) (add : A → A → A)
    (hadd : ∀ a b, v (add a b) = v a + v b) (xs ys : List A) :
    interpret v t (plus add xs ys) = interpret v t xs + interpret v t ys := by
  induction xs generalizing ys with
  | nil => simp [plus, interpret]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus, interpret]
    | cons y ys => simp only [plus, interpret, hadd, ih, mul_add]; ac_rfl

private theorem interpret_scale (v : A → R) (t : R) (u : R) (fn : A → A)
    (h : ∀ a, v (fn a) = u * v a) (xs : List A) :
    interpret v t (xs.map fn) = u * interpret v t xs := by
  induction xs with
  | nil => simp [interpret]
  | cons x xs ih => simp only [List.map_cons, interpret, h, ih]; ring

private theorem interpret_times (v : A → R) (t : R) (zero : A) (add mul : A → A → A)
    (hz : v zero = 0) (ha : ∀ a b, v (add a b) = v a + v b)
    (hm : ∀ a b, v (mul a b) = v a * v b) (xs ys : List A) :
    interpret v t (times zero add mul xs ys) = interpret v t xs * interpret v t ys := by
  induction xs with
  | nil => simp [times, interpret]
  | cons x xs ih =>
    simp only [times, interpret_plus v t add ha, interpret_scale v t (v x) (mul x) (hm x),
      interpret, hz, zero_add, ih]
    ring

private abbrev addCoeffs := plus (· + · : ℚ → ℚ → ℚ)
private abbrev mulCoeffs := times (0 : ℚ) (· + ·) (· * ·)

private theorem decode_eq_interpret (xs : List ℚ) : decode xs = interpret C X xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [decode, interpret, ih]

private theorem decode_add (xs ys : List ℚ) :
    decode (addCoeffs xs ys) = decode xs + decode ys := by
  simpa only [decode_eq_interpret] using interpret_plus C X (· + ·) (map_add C) xs ys

private theorem decode_mul (xs ys : List ℚ) :
    decode (mulCoeffs xs ys) = decode xs * decode ys := by
  simpa only [decode_eq_interpret] using
    interpret_times C X 0 (· + ·) (· * ·) (map_zero C) (map_add C) (map_mul C) xs ys

private theorem coeff_interpret (v : A → R) (xs : List A) (zero : A) (hz : v zero = 0) (k : ℕ) :
    (interpret (C ∘ v) X xs).coeff k = v (xs[k]?.getD zero) := by
  induction xs generalizing k with
  | nil => simp [interpret, hz]
  | cons x xs ih =>
    cases k with
    | zero => simp [interpret]
    | succ n => simp [interpret, coeff_add, coeff_X_mul, ih]

private theorem coeff_decode (xs : List ℚ) (k : ℕ) :
    (decode xs).coeff k = xs[k]?.getD 0 :=
  (decode_eq_interpret xs).symm ▸ coeff_interpret id xs 0 rfl k

/-- Every rational polynomial has a finite coefficient-list representation. -/
theorem decode_coefficients (f : ℚ[X]) :
    decode (List.ofFn (fun i : Fin (f.natDegree + 1) => f.coeff i.val)) = f := by
  ext k
  rw [coeff_decode, List.getElem?_ofFn]
  split_ifs with h
  · rfl
  · simpa using (coeff_eq_zero_of_natDegree_lt (p := f) (n := k) (by omega)).symm

private def allZero : List ℚ → Bool
  | [] => true
  | c :: cs => decide (c = 0) && allZero cs

private theorem allZero_iff (xs : List ℚ) : allZero xs = true ↔ decode xs = 0 := by
  induction xs with
  | nil => simp [allZero, decode]
  | cons c cs ih =>
    rw [allZero, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨rfl, h⟩
      simp [decode, h]
    · intro h
      have hc := congrArg (fun p : ℚ[X] => p.coeff 0) h
      have hc' : c = 0 := by simpa [decode] using hc
      refine ⟨hc', ?_⟩
      simpa [decode, hc', mul_eq_zero] using h

private def degreeCode : List ℚ → ℕ
  | [] => 0
  | _ :: cs => if allZero cs then 0 else degreeCode cs + 1

private theorem degreeCode_eq (xs : List ℚ) : degreeCode xs = (decode xs).natDegree := by
  induction xs with
  | nil => simp [degreeCode, decode]
  | cons c cs ih =>
    by_cases hz : allZero cs = true
    · simp [degreeCode, hz, decode, (allZero_iff cs).mp hz]
    · have hn : decode cs ≠ 0 := mt (allZero_iff cs).mpr hz
      simp [degreeCode, hz, decode, ih,
        natDegree_add_eq_right_of_natDegree_lt (show (C c).natDegree < (X * decode cs).natDegree by
          rw [natDegree_C, natDegree_X_mul hn]; omega), natDegree_X_mul hn]

end Coefficients


private def sumCode : (n : ℕ) → (Fin n → List ℚ) → List ℚ
  | 0, _ => []
  | n + 1, f => addCoeffs (f 0) (sumCode n (fun j => f j.succ))

private theorem decode_sumCode (n : ℕ) (f : Fin n → List ℚ) :
    decode (sumCode n f) = ∑ j, decode (f j) := by
  induction n with
  | zero => simp [sumCode, decode]
  | succ n ih => rw [sumCode, decode_add, ih, Fin.sum_univ_succ]

/-- Laplace expansion, using exact rational coefficient-list arithmetic. -/
private def determinantCode : (n : ℕ) → (Fin n → Fin n → List ℚ) → List ℚ
  | 0, _ => [1]
  | n + 1, a => sumCode (n + 1) fun j =>
    mulCoeffs (mulCoeffs [(-1 : ℚ) ^ (j : ℕ)] (a 0 j))
      (determinantCode n (fun i k => a i.succ (j.succAbove k)))

private theorem decode_determinantCode (n : ℕ) (a : Fin n → Fin n → List ℚ) :
    decode (determinantCode n a) = (Matrix.of (fun i j => decode (a i j))).det := by
  induction n with
  | zero => simp [determinantCode, decode]
  | succ n ih =>
    rw [determinantCode, decode_sumCode, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [decode_mul, decode_mul, ih]
    simp [decode, map_pow, Matrix.submatrix, Matrix.of_apply]

private def resultantCode (f : List ℚ) (n : ℕ) (q : ℕ → List ℚ) : List ℚ :=
  let m := degreeCode f
  determinantCode (m + n) fun i j => j.addCases
    (fun k => if k.val ≤ i.val ∧ i.val ≤ k.val + n then q (i.val - k.val) else [])
    (fun k => if k.val ≤ i.val ∧ i.val ≤ k.val + m then [f[i.val - k.val]?.getD 0] else [])

private theorem decode_resultantCode (f : List ℚ) (n : ℕ) (q : ℕ → List ℚ) (Q : ℚ[X][X])
    (hq : ∀ i ≤ n, decode (q i) = Q.coeff i) :
    decode (resultantCode f n q) = ((decode f).map C).resultant Q (decode f).natDegree n := by
  rw [resultantCode, decode_determinantCode, resultant, ← degreeCode_eq]
  congr 1
  apply Matrix.ext
  intro i j
  induction j using Fin.addCases with
  | left k =>
    simp only [Matrix.of_apply, sylvester, Fin.addCases_left, Set.mem_Icc]
    split_ifs with h
    · exact hq (i.val - k.val) (by omega)
    · rfl
  | right k =>
    simp only [Matrix.of_apply, sylvester, Fin.addCases_right, Set.mem_Icc]
    split_ifs
    · simp [decode, coeff_map, coeff_decode]
    · rfl

private def addArgument : List ℚ → List (List ℚ)
  | [] => []
  | c :: cs => plus addCoeffs [[c]] (times [] addCoeffs mulCoeffs [[0, 1], [-1]] (addArgument cs))

private theorem interpret_addArgument (g : List ℚ) :
    interpret (C ∘ decode) X (addArgument g) = Specs.addSecond (decode g) := by
  have hv0 : (C ∘ decode) [] = (0 : ℚ[X][X]) := by simp [decode]
  have hvadd : ∀ a b, (C ∘ decode) (addCoeffs a b) =
      (C ∘ decode) a + (C ∘ decode) b := by simp [decode_add]
  have hvmul : ∀ a b, (C ∘ decode) (mulCoeffs a b) =
      (C ∘ decode) a * (C ∘ decode) b := by simp [decode_mul]
  induction g with
  | nil => simp [addArgument, interpret, Specs.addSecond, decode]
  | cons c cs ih =>
    rw [addArgument, interpret_plus _ _ _ hvadd, interpret_times _ _ _ _ _ hv0 hvadd hvmul, ih]
    simp [interpret, decode, Specs.addSecond, eval₂_add, eval₂_mul, sub_eq_add_neg]
    left
    ring

private def monomialCode : ℕ → ℚ → List ℚ
  | 0, c => [c]
  | n + 1, c => 0 :: monomialCode n c

private theorem decode_monomialCode (n : ℕ) (c : ℚ) :
    decode (monomialCode n c) = monomial n c := by
  induction n with
  | zero => simp [monomialCode, decode]
  | succ n ih =>
    rw [monomialCode, decode, map_zero, zero_add, ih, ← C_mul_X_pow_eq_monomial,
      ← C_mul_X_pow_eq_monomial, pow_succ]
    ac_rfl

private theorem mulSecond_coeff (g : ℚ[X]) (k : ℕ) (hk : k ≤ g.natDegree) :
    (Specs.mulSecond g).coeff k =
      monomial (g.natDegree - k) (g.coeff (g.natDegree - k)) := by
  rw [Specs.mulSecond, finsetSum_coeff, Finset.sum_eq_single (g.natDegree - k)]
  · simp [Nat.sub_sub_self hk]
  · intro i hi hne
    simp only [Finset.mem_range] at hi
    simp [coeff_monomial, show g.natDegree - i ≠ k by omega]
  · simp

/-- Compute the addition candidate from finite lists of rational coefficients. -/
def addCode (f g : List ℚ) : List ℚ :=
  resultantCode f (degreeCode g) (fun i => (addArgument g)[i]?.getD [])

/-- Compute the multiplication candidate from finite lists of rational coefficients. -/
def mulCode (f g : List ℚ) : List ℚ :=
  let d := degreeCode g
  resultantCode f d (fun i => monomialCode (d - i) (g[d - i]?.getD 0))

/-- Substitute the negative of the variable by Horner evaluation. -/
def negCode : List ℚ → List ℚ
  | [] => []
  | c :: cs => addCoeffs [c] (mulCoeffs [0, -1] (negCode cs))

/-- Reverse through the actual degree, dropping any input padding. -/
def invCode (f : List ℚ) : List ℚ :=
  let d := degreeCode f
  List.ofFn (fun i : Fin (d + 1) => f[d - i.val]?.getD 0)

theorem decode_addCode (f g : List ℚ) : decode (addCode f g) = addCandidate (decode f) (decode g) := by
  unfold addCode addCandidate Specs.addValue
  rw [← degreeCode_eq g, decode_resultantCode]
  intro i _
  rw [← interpret_addArgument, coeff_interpret decode _ [] (by simp [decode])]

theorem decode_mulCode (f g : List ℚ) : decode (mulCode f g) = mulCandidate (decode f) (decode g) := by
  unfold mulCode mulCandidate Specs.mulValue
  rw [degreeCode_eq g, decode_resultantCode]
  intro i hi
  rw [mulSecond_coeff _ _ hi, decode_monomialCode, coeff_decode]

theorem decode_negCode (f : List ℚ) : decode (negCode f) = negCandidate (decode f) := by
  induction f with
  | nil => simp [negCode, decode, negCandidate, Specs.negValue]
  | cons c cs ih =>
    rw [negCode, decode_add, decode_mul, ih]
    simp [decode, negCandidate, Specs.negValue, comp, eval₂_add, eval₂_mul]

theorem decode_invCode (f : List ℚ) : decode (invCode f) = invCandidate (decode f) := by
  ext k
  rw [coeff_decode, invCode, degreeCode_eq, List.getElem?_ofFn]
  by_cases hk : k ≤ (decode f).natDegree
  · simp [invCandidate, Specs.invValue, coeff_reverse, revAt_le hk, coeff_decode, show
      k < (decode f).natDegree + 1 by omega]
  · have hlt : (decode f).reverse.natDegree < k :=
      (reverse_natDegree_le _).trans_lt (Nat.lt_of_not_ge hk)
    simp [invCandidate, Specs.invValue, coeff_eq_zero_of_natDegree_lt hlt, show
      ¬ k < (decode f).natDegree + 1 by omega]

theorem algorithms_correct : Specs.algorithmsCorrect :=
  ⟨addCode, mulCode, negCode, invCode, decode_addCode, decode_mulCode, decode_negCode, decode_invCode⟩

end JointGeometry.GEO02_C05_06_Candidates
