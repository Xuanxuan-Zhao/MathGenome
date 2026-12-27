import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Attainment
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SignLaw
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open Real Finset
namespace JointAnalysis.AN08
open SignLaw
variable {k n : ℕ}

private theorem sign_mgf (a : Fin k → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) (t : ℝ) :
    (𝔼 ω, exp (t * ∑ i, sign i ω * a i)) ≤ exp (t ^ 2 / 2) := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  have h := independent (fun i s => exp (t * (s * a i)))
  unfold expectation at h
  rw [h]
  simp only [one_mul, neg_mul, mul_neg, ← Real.cosh_eq]
  calc
    _ ≤ ∏ i, exp ((t * a i) ^ 2 / 2) :=
      prod_le_prod₀ (fun i _ => (cosh_pos _).le) (fun i _ => cosh_le_exp_half_sq _)
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      simp_rw [mul_pow]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) ha) (by norm_num)

private theorem cube_estimate (a : Fin n → Fin k → ℝ)
    (ha : ∀ j, ∑ i, a j i ^ 2 ≤ 1) (t : ℝ) (ht : 0 < t)
    (cover : ∀ ω, ∃ j, t ≤ |∑ i, sign i ω * a j i|) :
    t ^ 2 / 2 ≤ log (2 * (n : ℝ)) := by
  let Z (ω : Fin k → Bool) (j : Fin n) := ∑ i, sign i ω * a j i
  let f (ω : Fin k → Bool) (j : Fin n) :=
    exp (t * Z ω j) + exp (-t * Z ω j)
  have h : exp (t ^ 2) ≤ (𝔼 ω, ∑ j, f ω j) := by
    apply Finset.le_expect univ_nonempty
    intro ω _
    obtain ⟨j,hj⟩ := cover ω
    change t ≤ |Z ω j| at hj
    refine le_trans ?_ (single_le_sum (f := f ω) (fun i _ => by unfold f; positivity)
      (mem_univ j))
    unfold f
    rcases le_abs.mp hj with hp | hn
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by rw [sq]; gcongr)) (exp_pos _).le
    · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr
        (by rw [sq, neg_mul, ← mul_neg]; gcongr))
  rw [expect_sum_comm] at h
  have b : exp (t ^ 2) ≤ ∑ _j : Fin n, (exp (t ^ 2 / 2) + exp (t ^ 2 / 2)) := by
    refine h.trans (sum_le_sum fun j _ => ?_)
    unfold f Z
    rw [expect_add_distrib]
    exact add_le_add (sign_mgf _ (ha j) t) (by simpa only [neg_sq] using sign_mgf _ (ha j) (-t))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  have c : exp (t ^ 2 / 2) ≤ 2 * (n : ℝ) := by
    apply le_of_mul_le_mul_right _ (exp_pos (t ^ 2 / 2))
    rw [← exp_add, add_halves]
    exact b.trans_eq (by ring)
  exact (le_log_iff_exp_le ((exp_pos _).trans_le c)).mpr c

private theorem cube_rows (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin n → ℝ))
    (hL : ∀ x, ‖L x‖ ≤ ‖x‖) :
    ∃ a : Fin n → Fin k → ℝ, (∀ j, ∑ i, a j i ^ 2 ≤ 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin k), ∀ j, L x j = ∑ i, x i * a j i := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let a (j : Fin n) (i : Fin k) := L (b i) j
  have rep (x : EuclideanSpace ℝ (Fin k)) (j : Fin n) :
      L x j = ∑ i, x i * a j i := by
    have e := congrArg (fun y => L y j) (b.sum_repr x)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    exact e.symm
  refine ⟨a, ?_, rep⟩
  intro j
  let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (a j)
  have he : ‖x‖ ^ 2 = ∑ i, a j i ^ 2 := EuclideanSpace.real_norm_sq_eq x
  have h := (norm_le_pi_norm (L x) j).trans (hL x)
  rw [Real.norm_eq_abs, rep] at h
  have hu := (le_abs_self _).trans h
  change ∑ i, a j i * a j i ≤ ‖x‖ at hu
  simp_rw [← sq] at hu
  nlinarith [sq_nonneg (‖x‖ - 1)]

private theorem reverse_distance (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    BM.distance ℝ E F = BM.distance ℝ F E := by
  unfold BM.distance
  apply congrArg sInf
  ext r
  constructor <;> rintro ⟨T, rfl⟩ <;> exact ⟨T.symm, mul_comm _ _⟩

theorem cubeUpper {n k : ℕ} (E : Submodule ℝ (Fin n → ℝ)) {D : ℝ}
    (hk : 1 ≤ k) (hd : Module.finrank ℝ E = k)
    (h : BM.distance ℝ E (EuclideanSpace ℝ (Fin k)) ≤ D) :
    (k : ℝ) ≤ 2 * D ^ 2 * Real.log (2 * (n : ℝ)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.finrank_pos_iff.mp (hd.symm ▸ hk : 0 < Module.finrank ℝ E)
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.finrank_pos_iff.mp (by rw [dim]; exact hk : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))
  rw [reverse_distance] at h
  obtain ⟨hone,T,hT,hi⟩ := BM.attainment (dim.trans hd.symm)
  have hD : 0 < D := zero_lt_one.trans_le (hone.trans h)
  have bounds := BM.bounds T hT.le (hi.le.trans h)
  let L := E.subtype.comp T.toLinearEquiv.toLinearMap
  obtain ⟨a,ha,rep⟩ := cube_rows L (fun x => (bounds x).1)
  have ht : 0 < √(k : ℝ) / D := by positivity
  have est : (√(k : ℝ) / D) ^ 2 / 2 ≤ log (2 * (n : ℝ)) := by
    apply cube_estimate a ha _ ht
    intro ω
    let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => sign i ω)
    have hx : ‖x‖ = √(k : ℝ) := by
      have hs (i : Fin k) : x i ^ 2 = 1 := by
        change sign i ω ^ 2 = 1
        unfold sign
        split <;> norm_num
      rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq]
      simp [hs]
    have lo : √(k : ℝ) / D ≤ ‖L x‖ := by
      rw [div_le_iff₀ hD, mul_comm, ← hx]
      exact (bounds x).2
    have hn := mt (pi_norm_lt_iff ht).mpr (not_lt.mpr lo)
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    rw [Real.norm_eq_abs, rep] at hj
    exact ⟨j,hj⟩
  rw [div_pow, Real.sq_sqrt hk'.le] at est
  field_simp at est
  linarith

end JointAnalysis.AN08
