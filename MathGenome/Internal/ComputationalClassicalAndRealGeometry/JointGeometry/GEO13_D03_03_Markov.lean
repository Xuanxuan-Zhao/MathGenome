import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_03_Markov
import MathGenome.Internal.FourierSobolev.P102.Approximation.MarkovDerivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Algebra.MvPolynomial

namespace JointGeometry.MarkovBox

open Set
open scoped BigOperators

private theorem zero_mem_interval {b : ℝ} (hb : 0 ≤ b) : (0 : ℝ) ∈ Icc (-b) b :=
  ⟨neg_nonpos.mpr hb, hb⟩

private theorem intervalValues_bddAbove (b : ℝ) (p : Polynomial ℝ) :
    BddAbove ((fun x => |p.eval x|) '' Icc (-b) b) :=
  isCompact_Icc.bddAbove_image p.continuous.abs.continuousOn

theorem abs_eval_le_intervalSupNorm {b x : ℝ} (p : Polynomial ℝ)
    (hx : x ∈ Icc (-b) b) : |p.eval x| ≤ intervalSupNorm b p :=
  le_csSup (intervalValues_bddAbove b p) ⟨x, hx, rfl⟩

theorem intervalSupNorm_le {b M : ℝ} (hb : 0 ≤ b) (p : Polynomial ℝ)
    (h : ∀ x ∈ Icc (-b) b, |p.eval x| ≤ M) : intervalSupNorm b p ≤ M := by
  unfold intervalSupNorm
  apply csSup_le ((show (Icc (-b) b).Nonempty from ⟨0, zero_mem_interval hb⟩).image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem polynomialOnInterval_norm_eq {b : ℝ} (hb : 0 ≤ b) (p : Polynomial ℝ) :
    ‖P102.Approximation.polynomialOnInterval (-b) b p‖ = intervalSupNorm b p := by
  let F := P102.Approximation.polynomialOnInterval (-b) b p
  change ‖F‖ = _
  have hEval (x : Icc (-b) b) : ‖F x‖ = |p.eval (x : ℝ)| := by
    simp [F, Real.norm_eq_abs]
  apply le_antisymm
  · have hNonneg := (abs_nonneg _).trans
      (abs_eval_le_intervalSupNorm p (zero_mem_interval hb))
    apply (F.norm_le hNonneg).mpr
    intro x
    rw [hEval]
    exact abs_eval_le_intervalSupNorm p x.property
  · apply intervalSupNorm_le hb p
    intro x hx
    simpa only [hEval (⟨x, hx⟩ : Icc (-b) b)] using F.norm_coe_le_norm ⟨x, hx⟩

theorem intervalMarkov (b : ℝ) (hb : 0 < b) (r : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ r) :
    intervalSupNorm b p.derivative ≤ (r : ℝ) ^ 2 / b * intervalSupNorm b p := by
  have h := P102.Approximation.markov_real (-b) b (by linarith) r p hp
  rw [polynomialOnInterval_norm_eq hb.le, polynomialOnInterval_norm_eq hb.le] at h
  have hFactor : 2 * (r : ℝ) ^ 2 / (b - -b) = (r : ℝ) ^ 2 / b := by
    field_simp
    ring
  simpa only [hFactor] using h

theorem abs_derivative_eval_le {b : ℝ} (hb : 0 < b) {r : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ r) {M : ℝ} (hM : ∀ x ∈ Icc (-b) b, |p.eval x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (-b) b) :
    |p.derivative.eval x| ≤ (r : ℝ) ^ 2 / b * M :=
  (abs_eval_le_intervalSupNorm p.derivative hx).trans <|
    (intervalMarkov b hb r p hp).trans <|
      mul_le_mul_of_nonneg_left (intervalSupNorm_le hb.le p hM) (by positivity)

theorem eval_coordinateSlice (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2)
    (x : Fin 2 → ℝ) (t : ℝ) :
    (coordinateSlice i x P).eval t = MvPolynomial.eval (Function.update x i t) P := by
  change Polynomial.evalRingHom t (coordinateSlice i x P) = _
  rw [coordinateSlice, MvPolynomial.hom_eval₂]
  have hCoeffs : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext c
    simp
  rw [hCoeffs, MvPolynomial.eval₂_id]
  refine congrArg (fun g => MvPolynomial.eval g P) ?_
  funext j
  by_cases h : j = i <;> simp [h]

theorem coordinateSliceDegree (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2)
    (x : Fin 2 → ℝ) : (coordinateSlice i x P).natDegree ≤ P.totalDegree := by
  let f := fun j : Fin 2 => if j = i then Polynomial.X else Polynomial.C (x j)
  change (P.eval₂ Polynomial.C f).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval₂_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [MvPolynomial.eval₂_monomial]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply le_trans _ (MvPolynomial.le_totalDegree hd)
  apply Finset.sum_le_sum
  intro j hj
  by_cases heq : j = i <;> simp [f, heq]

theorem coordinateSliceDerivative (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2)
    (x : Fin 2 → ℝ) :
    (coordinateSlice i x P).derivative = coordinateSlice i x (MvPolynomial.pderiv i P) := by
  let f := fun j : Fin 2 => if j = i then Polynomial.X else Polynomial.C (x j)
  let S := MvPolynomial.eval₂Hom Polynomial.C f
  change (S P).derivative = S (MvPolynomial.pderiv i P)
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp [S]
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p j hp =>
      have hX : (S (MvPolynomial.X j)).derivative = S (MvPolynomial.pderiv i
          (MvPolynomial.X j : MvPolynomial (Fin 2) ℝ)) := by
        by_cases heq : j = i
        · subst j
          simp [S, f]
        · rw [MvPolynomial.pderiv_X_of_ne heq]
          simp [S, f, heq]
      rw [map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul,
        map_add, map_mul, map_mul, hp, hX]

theorem partialDerivativeDegree (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro d hd
  have hSource : d + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hd)
  apply le_trans _ (MvPolynomial.le_totalDegree hSource)
  simp only [Finsupp.sum_fintype _ (fun _ (e : ℕ) => e) (fun _ => rfl)]
  exact Finset.sum_le_sum fun j _ => by simp

theorem mem_square_iff {b : ℝ} {x : Fin 2 → ℝ} :
    x ∈ square b ↔ ∀ i, x i ∈ Icc (-b) b := by
  exact Set.mem_univ_pi

private theorem squareValues_bddAbove (b : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    BddAbove ((fun x => |MvPolynomial.eval x P|) '' square b) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).bddAbove_image P.continuous_eval.abs.continuousOn

theorem abs_eval_le_squareSupNorm {b : ℝ} (P : MvPolynomial (Fin 2) ℝ)
    {x : Fin 2 → ℝ} (hx : x ∈ square b) : |MvPolynomial.eval x P| ≤ squareSupNorm b P :=
  le_csSup (squareValues_bddAbove b P) ⟨x, hx, rfl⟩

theorem squareSupNorm_le {b M : ℝ} (hb : 0 ≤ b) (P : MvPolynomial (Fin 2) ℝ)
    (h : ∀ x ∈ square b, |MvPolynomial.eval x P| ≤ M) : squareSupNorm b P ≤ M := by
  have hz : (fun _ => 0) ∈ square b := mem_square_iff.mpr fun _ => zero_mem_interval hb
  unfold squareSupNorm
  apply csSup_le ((show (square b).Nonempty from ⟨_, hz⟩).image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem firstPartialMarkov (b : ℝ) (hb : 0 < b) (r : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (hP : P.totalDegree ≤ r) (i : Fin 2) :
    squareSupNorm b (MvPolynomial.pderiv i P) ≤ (r : ℝ) ^ 2 / b * squareSupNorm b P := by
  apply squareSupNorm_le hb.le
  intro x hx
  have hx' := mem_square_iff.mp hx
  have hSlice : ∀ t ∈ Icc (-b) b, |(coordinateSlice i x P).eval t| ≤ squareSupNorm b P := by
    intro t ht
    rw [eval_coordinateSlice]
    apply abs_eval_le_squareSupNorm
    apply mem_square_iff.mpr
    intro j
    by_cases heq : j = i <;> simp [heq, ht, hx' j]
  have h := abs_derivative_eval_le hb ((coordinateSliceDegree P i x).trans hP) hSlice (hx' i)
  simpa [coordinateSliceDerivative, eval_coordinateSlice] using h

theorem secondPartialMarkov (b : ℝ) (hb : 0 < b) (r : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (hP : P.totalDegree ≤ r) (i j : Fin 2) :
    squareSupNorm b (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) ≤
      (r : ℝ) ^ 4 / b ^ 2 * squareSupNorm b P := by
  let k := (r : ℝ) ^ 2 / b
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    _ ≤ k * squareSupNorm b (MvPolynomial.pderiv j P) :=
      firstPartialMarkov b hb r _ ((partialDerivativeDegree P j).trans hP) i
    _ ≤ k * (k * squareSupNorm b P) :=
      mul_le_mul_of_nonneg_left (firstPartialMarkov b hb r P hP j) hk
    _ = _ := by dsimp [k]; ring

end JointGeometry.MarkovBox
