import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KernelFormula
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.OrthogonalFamily
import MathGenome.Internal.NumericalAnalysis.NumAnalysis206.Quadrature.OrthonormalRecurrence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Polynomial NumAnalysis206.Quadrature
namespace JointExpansions.AN13
open private pair_add pair_comm pair_smul from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.OrthogonalFamily

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {p : ℕ → ℝ[X]}
  (hm : ∀ k, FiniteMoment ν k) (hp : IsOrthogonalFamily ν p)

include hm hp in
private lemma finiteFamily (n : ℕ) : IsOrthonormalPolynomialFamily ν n p := by
  constructor
  · intro k _
    refine ⟨?_, hp.positive k, ?_⟩
    · have h := hp.degree_eq k
      rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (hp.positive k).ne'), Nat.cast_inj] at h
      exact h
    intro q hq
    let s : Polynomial.Sequence ℝ := ⟨p, hp.degree_eq⟩
    have hmem : q ∈ Submodule.span ℝ (p '' Set.Iio k) := by
      change q ∈ Submodule.span ℝ (s '' Set.Iio k)
      rw [s.span_degreeLT (fun i _ => isUnit_iff_ne_zero.mpr (hp.positive i).ne'),
        mem_degreeLT]
      exact hq
    change polyPair ν (p k) q = 0
    rw [pair_comm]
    clear hq
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      exact (hp.orthonormal i k).trans (ite_eq_right (ne_of_lt hi))
    | zero => simp [polyPair]
    | add a b _ _ ha hb => rw [pair_add ν hm, ha, hb, add_zero]
    | smul c a _ ha => rw [pair_smul, ha, mul_zero]
  · intro i _ j _
    exact ⟨polynomial_products ν ((p i).natDegree + (p j).natDegree) (hm _) _ _ (by omega),
      hp.orthonormal i j⟩

include hm hp in
private lemma reproduceReal (n : ℕ) (x : ℝ) (q : ℝ[X]) (hq : q.degree ≤ n) :
    Integrable (fun y => cdKernel p n x y * q.eval y) ν ∧
    (∫ y, cdKernel p n x y * q.eval y ∂ν) = q.eval x := by
  have hi (j : ℕ) (_ : j ∈ Finset.range (n+1)) :=
    (polynomial_products ν ((p j).natDegree + q.natDegree) (hm _) (p j) q
      (by omega)).const_mul ((p j).eval x)
  simp only [cdKernel, Finset.sum_mul, mul_assoc]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  have he := congrArg (Polynomial.eval x)
    (orthonormal_polynomial_expansion ν n (hm _) (finiteFamily hm hp n) n le_rfl q
      (natDegree_le_iff_degree_le.mpr hq))
  simp only [eval_finsetSum, eval_smul, smul_eq_mul] at he
  rw [← Fin.sum_univ_eq_sum_range]
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro j _
  rw [integral_const_mul, mul_comm]
  exact congrArg (· * (p j).eval x) (pair_comm ν (p j) q)

include hm hp in
private lemma reproduceComplex (n : ℕ) (x : ℝ) (q : ℂ[X]) (hq : q.degree ≤ n) :
    Integrable (fun y : ℝ => (cdKernel p n x y : ℂ) * q.eval (y : ℂ)) ν ∧
    (∫ y, (cdKernel p n x y : ℂ) * q.eval (y : ℂ) ∂ν) = q.eval (x : ℂ) := by
  have hmem := (mem_degreeLE.mpr hq)
  rw [← hp.complex_span] at hmem
  clear hq
  induction hmem using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    have he (t : ℝ) : ((p i).map Complex.ofRealHom).eval (t : ℂ) =
        Complex.ofReal ((p i).eval t) := eval_map_apply Complex.ofRealHom t
    obtain ⟨hint,hr⟩ := reproduceReal hm hp n x (p i) (by
      rw [hp.degree_eq, Nat.cast_le]; exact hi)
    simp only [he, ← Complex.ofReal_mul, integral_complex_ofReal, hr]
    exact ⟨hint.ofReal, trivial⟩
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [eval_add, mul_add]
    exact ⟨ha.1.add hb.1, (integral_add ha.1 hb.1).trans (congrArg₂ (· + ·) ha.2 hb.2)⟩
  | smul c a _ ha =>
    simp only [eval_smul, smul_eq_mul, mul_left_comm (↑(cdKernel p n x _) : ℂ) c]
    exact ⟨ha.1.const_mul c, (integral_const_mul _ _).trans (congrArg (c * ·) ha.2)⟩

theorem kernelFormula : kernelFormulaSpec := by
  intro I hI μ _ hs
  intro ν
  intro p hp
  obtain ⟨hm, hpts, _⟩ := orthogonalFamily I hI μ hs
  have recAt (j : ℕ) := three_term_recurrence ν (j+1) (by omega) (hm _)
    ((gram_support ν _ (hm _)).mpr (hpts _)) p (finiteFamily hm hp _)
  have recEq (j : ℕ) := ((recAt j).2.2 j (by omega)).2.2
  refine ⟨(recAt 0).1, fun j => (recAt j).2.1 _ (by omega) le_rfl, recEq,
    fun n x q h => (reproduceReal hm hp n x q h).2,
    fun n x q h => (reproduceComplex hm hp n x q h).2, ?_⟩
  intro n x y
  have ev (j : ℕ) (t : ℝ) :
      t * (p j).eval t = recurrenceBeta p (j+1) * (p (j+1)).eval t +
        recurrenceAlpha ν p j * (p j).eval t +
        recurrenceBeta p j * (p (j-1)).eval t := by
    have h := congrArg (Polynomial.eval t) (recEq j)
    by_cases hj : j = 0
    · subst j
      simpa only [eval_mul, eval_X, eval_add, eval_smul, smul_eq_mul,
        (recAt 0).1, zero_mul] using h
    · simpa only [eval_mul, eval_X, eval_add, eval_smul, smul_eq_mul,
        ite_eq_right hj] using h
  let w (j : ℕ) := recurrenceBeta p j *
    ((p j).eval x * (p (j-1)).eval y - (p (j-1)).eval x * (p j).eval y)
  have step (j : ℕ) :
      (x-y) * ((p j).eval x * (p j).eval y) = w (j+1) - w j := by
    simp only [w, Nat.add_sub_cancel]
    linear_combination (p j).eval y * ev j x - (p j).eval x * ev j y
  unfold cdKernel
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => step j),
    Finset.sum_range_sub w, show w 0 = 0 by unfold w; rw [(recAt 0).1, zero_mul], sub_zero]
  rfl

end JointExpansions.AN13
