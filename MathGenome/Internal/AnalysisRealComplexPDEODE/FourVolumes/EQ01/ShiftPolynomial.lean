import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ShiftPolynomial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.MvPolynomial.Basic
noncomputable section
namespace FourVolumes.EQ01.ShiftPolynomial
open Spec Fundamental.Spec P102.U4 MvPolynomial
open scoped RealInnerProductSpace
variable {n : ℕ}
set_option maxHeartbeats 800000

def diff (a : MultiIndex n) : D n →ₗ[ℂ] D n where
  toFun := distributionPartial a
  map_add' := distributionPartial_add a
  map_smul' := by
    intro c T
    ext φ
    simp [distributionPartial, mul_left_comm]

def act (T : D n) : Poly n →ₗ[ℂ] D n where
  toFun P := Finsupp.linearCombination ℂ (fun a => diff (Finsupp.toMultiset a) T) P.coeff
  map_add' := by intros; simp
  map_smul' := by intros; simp

lemma act_eq (T : D n) (P : Poly n) : act T P = Operator P T := rfl

lemma act_mono (T : D n) (a : Fin n →₀ ℕ) (c : ℂ) :
    act T (monomial a c) = c • diff (Finsupp.toMultiset a) T := by
  change (monomial a c).coeff.sum (fun b r => r • diff (Finsupp.toMultiset b) T) = _
  apply sum_monomial_eq
  exact zero_smul ℂ (diff (Finsupp.toMultiset a) T)

@[simp] lemma act_C (T : D n) (c : ℂ) : act T (C c) = c • T := by
  change act T (monomial 0 c) = _
  rw [act_mono, map_zero]
  exact congrArg (c • ·) (derivative_zero n ℂ _ T)

lemma act_X (T : D n) (P : Poly n) (i : Fin n) :
    act T (P * X i) = diff {i} (act T P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, map_add]
  | monomial a c =>
    rw [← pow_one (X i : Poly n), ← monomial_add_single, act_mono, act_mono,
      map_smul, map_add, Finsupp.toMultiset_single, one_nsmul, add_comm]
    exact congrArg (c • ·) (derivative_add n ℂ _ _ _ T)

lemma act_mul_C (T : D n) (P : Poly n) (c : ℂ) :
    act T (P * C c) = c • act T P := by
  rw [mul_comm, C_mul', map_smul]

lemma weight_deriv (η : Space n) (t : ℝ) (i : Fin n) (x : Space n) :
    (coefficientPartial i (weight η t)).val x =
      ((t : ℂ) * η i) * (weight η t).val x := by
  let L := (t : ℂ) • Complex.ofRealCLM.comp (innerSL ℝ η)
  change fderiv ℝ (fun y => Complex.exp (L y)) x (coordinateVector n i) = _
  rw [(L.hasFDerivAt.cexp).fderiv]
  simp [L, weight, coordinateVector, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, mul_comm]

lemma weight_rule (η : Space n) (t : ℝ) (i : Fin n) (T : D n) :
    diff {i} (distributionMultiplier (weight η t) T) =
    ((t : ℂ) * η i) • distributionMultiplier (weight η t) T +
      distributionMultiplier (weight η t) (diff {i} T) := by
  refine (distributionMultiplier_productRule _ _ _).trans (congrArg (· + _) ?_)
  ext φ
  simp only [distributionMultiplier_apply, smul_apply, ← map_smul]
  congr 1
  ext x
  change (coefficientPartial i (weight η t)).val x * φ x =
    ((t : ℂ) * η i) * ((weight η t).val x * φ x)
  rw [weight_deriv, mul_assoc]

lemma shift_X (η : Space n) (s b : ℂ) (P : Poly n) (i : Fin n) (T : D n) :
    act T (shift η s b (P * X i)) =
    s • diff {i} (act T (shift η s b P)) + (b * η i) • act T (shift η s b P) := by
  unfold shift
  rw [map_mul, aeval_X, mul_add, ← mul_assoc, map_add, act_X, act_mul_C, act_mul_C, map_smul]

lemma intertwine (η : Space n) (t : ℝ) (s b : ℂ) (P : Poly n) (T : D n) :
    distributionMultiplier (weight η t) (act T (shift η s b P)) =
    act (distributionMultiplier (weight η t) T) (shift η s (b - s*t) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    unfold shift
    rw [aeval_C, aeval_C]
    change distributionMultiplier _ (act T (C c)) = act _ (C c)
    rw [act_C, act_C, map_smul]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [shift_X, shift_X, map_add, map_smul, map_smul, ← hp, weight_rule]
    module

lemma fix_delta (η : Space n) (t : ℝ) :
    distributionMultiplier (weight η t) (deltaZero n ℂ) = deltaZero n ℂ := by
  ext φ
  change (weight η t).val 0 * φ 0 = φ 0
  simp [weight]

theorem conjugation : conjugationType := by
  intro n P Q η t U h
  have hid : shift η 1 0 = AlgHom.id ℂ (Poly n) := by
    ext i
    simp [shift]
  change act U (shift η 1 t P) = act (deltaZero n ℂ) (shift η (-1) t Q) at h
  have e := congrArg (distributionMultiplier (weight η t)) h
  rw [intertwine, intertwine, one_mul, sub_self, hid, AlgHom.id_apply, fix_delta,
      show (t : ℂ) - -1 * t = 2 * t by ring] at e
  exact e

private def size (a : Fin n →₀ ℕ) := a.sum fun _ k => k

private lemma mono_lift (η : Space n) (a : Fin n →₀ ℕ) (c : ℂ) :
    ∃ R : Polynomial (Poly n), R.natDegree ≤ size a ∧
      R.coeff (size a) = C (2 ^ size a * eval (fun i => (η i : ℂ)) (monomial a c)) ∧
      ∀ t : ℂ, R.eval (C t) = shift η (-1) (2 * t) (monomial a c) := by
  induction a using Finsupp.induction₂ with
  | zero =>
    refine ⟨Polynomial.C (C c), ?_, ?_, ?_⟩
    · simp
    · simp [size, monomial_zero']
    · intro t
      change Polynomial.eval _ _ = shift _ _ _ (C c)
      rw [Polynomial.eval_C, shift, aeval_C, algebraMap_eq]
  | add_single i k a _ _ ih =>
    clear * - η i k a c ih
    induction k with
    | zero => simpa using ih
    | succ k hk =>
      let b := a + Finsupp.single i k
      have he : a + Finsupp.single i (k+1) = b + Finsupp.single i 1 := by
        rw [Finsupp.single_add, ← add_assoc]
      have hs : size (b + Finsupp.single i 1) = size b + 1 := by
        unfold size
        rw [Finsupp.sum_add_index' (by simp) (by simp)]
        simp
      rw [he, hs, monomial_add_single, pow_one]
      obtain ⟨R,hR,hc,ht⟩ := hk
      let B : Polynomial (Poly n) := Polynomial.C (C (-1) * X i) +
        Polynomial.C (C (2 * (η i : ℂ))) * Polynomial.X
      have hb : B.natDegree ≤ 1 := by
        exact Polynomial.natDegree_add_le_of_degree_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      refine ⟨R * B, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hR hb), ?_, ?_⟩
      · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hR hb, hc]
        simp [B, pow_succ, map_mul, b]
        ring
      · intro t
        rw [Polynomial.eval_mul, ht, map_mul]
        simp [B, shift, map_mul]
        ring

theorem polynomial : polynomialType := by
  intro n Q η m hQ
  choose R hR hc he using fun a => mono_lift η a (Q.coeff a)
  let B := ∑ a ∈ Q.support, R a
  have hsize : ∀ a ∈ Q.support, size a ≤ m := fun _ ha => (le_totalDegree ha).trans hQ
  have hb : B.natDegree ≤ m :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a ha => (hR a).trans (hsize a ha))
  have hm : B.coeff m = C (2 ^ m * topPart Q η m) := by
    unfold B topPart
    rw [Polynomial.finsetSum_coeff, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : (a.sum fun _ k => k) = m
    · rw [ite_eq_left h, ← h]
      exact hc a
    · rw [ite_eq_right h, mul_zero, map_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hR a).trans_lt (lt_of_le_of_ne (hsize a ha) h))
  refine ⟨fun k => act (deltaZero n ℂ) (B.coeff k), ?_, ?_⟩
  · simp only [hm, act_C]
  · intro t
    have ht : B.eval (C (t : ℂ)) = shift η (-1) (2 * t) Q := by
      unfold B
      rw [Polynomial.eval_finsetSum]
      simp only [he, ← map_sum, ← Q.as_sum]
    rw [← act_eq, ← ht, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hb),
      ← Fin.sum_univ_eq_sum_range, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_pow, act_mul_C]

lemma act_linear (P : Poly n) :
    ∃ L : D n →ₗ[ℂ] D n, ∀ T, L T = act T P := by
  refine ⟨∑ a ∈ P.support, P.coeff a • diff (Finsupp.toMultiset a), ?_⟩
  intro T
  rw [LinearMap.sum_apply]
  rfl

theorem extraction : extractionType := by
  intro n P Q η m hQ hn t inj U hu
  obtain ⟨A,hm,ha⟩ := polynomial Q η m hQ
  let z := 2 ^ m * topPart Q η m
  have hz : z ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hn
  let v : Fin (m+1) → ℂ := fun j => t j
  have hv : Function.Injective v := Complex.ofReal_injective.comp inj
  have hmat : IsUnit (Matrix.vandermonde v) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
  obtain ⟨c,hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hmat
    (fun k => if k = Fin.last m then z⁻¹ else 0)
  have hck (k : Fin (m+1)) : ∑ j, c j * (t j : ℂ) ^ k.val =
      if k = Fin.last m then z⁻¹ else 0 := by
    simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, v] using congrFun hc k
  obtain ⟨L,hL⟩ := act_linear P
  have hj (j : Fin (m+1)) :
      L (distributionMultiplier (weight η (t j)) (U j)) =
        ∑ k : Fin (m+1), (t j : ℂ) ^ k.val • A k.val := by
    rw [hL, act_eq, conjugation P Q η _ _ (hu j), ha]
  refine ⟨c, ?_⟩
  unfold IsFundamentalSolution
  rw [← act_eq, ← hL, map_sum]
  simp only [map_smul, hj, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hck, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fin.val_last, hm]
  exact inv_smul_smul₀ hz _

end FourVolumes.EQ01.ShiftPolynomial
