import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RoundChartCutoff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Conformal

open MeasureTheory
open scoped ContDiff
open IndexGeometry.GEO12.Conformal
namespace IndexGeometry.GEO12.RoundChartCutoff

variable {n : ℕ}

private lemma compact_unit (n : ℕ) : IsCompact {x : E n | x ⬝ᵥ x ≤ 1} := by
  apply (isCompact_closedBall (0 : E n) 1).of_isClosed_subset
  · exact isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  intro x hx
  change x ⬝ᵥ x ≤ 1 at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

private lemma omega_cts : Continuous (@omega n) :=
  continuous_iff_continuousAt.mpr fun x => (omega_derivative x).1.continuousAt

private lemma energy {u : E n → ℝ} {D : E n → E n} (hu : chartH1 u D) :
    IntegrableOn (fun x => (a n * (D x ⬝ᵥ D x) / omega x ^ 2 +
        (n : ℝ) * (n - 1 : ℝ) * u x ^ 2) * omega x ^ n)
      {x : E n | x ⬝ᵥ x ≤ 1} volume := by
  have hc := compact_unit n
  have hd : IntegrableOn (fun x => D x ⬝ᵥ D x) {x : E n | x ⬝ᵥ x ≤ 1} volume := by
    unfold dotProduct
    apply integrable_finsetSum
    intro i _
    simpa only [sq] using! ((hu.2 i).1 _ hc).integrable_sq
  simp only [div_eq_mul_inv]
  apply IntegrableOn.mul_continuousOn _ (omega_cts.pow n).continuousOn hc
  apply Integrable.add
  · exact IntegrableOn.mul_continuousOn (Integrable.const_mul hd _)
      ((omega_cts.pow 2).inv₀ (fun x => pow_ne_zero _ (omega_pos x).ne')).continuousOn hc
  · exact (hu.1 _ hc).integrable_sq.const_mul _

private lemma mass {b u : E n → ℝ} (h1 : ∀ x, x ⬝ᵥ x ≤ 1 → b x = 1)
    (hi : Integrable (fun x => |b x * u x| ^ p n) volume) :
    let S := {x : E n | x ⬝ᵥ x ≤ 1}
    let F := fun x => |u x| ^ p n * omega x ^ n
    IntegrableOn F S volume ∧
      (∫ x in S, F x) ≤ (2 : ℝ)^n * ∫ x, |b x * u x| ^ p n := by
  intro S F
  have hc := compact_unit n
  have hf : IntegrableOn F S volume := by
    apply IntegrableOn.mul_continuousOn _ (omega_cts.pow n).continuousOn hc
    apply hi.integrableOn.congr_fun _ hc.measurableSet
    intro x hx
    simp [h1 x hx]
  refine ⟨hf, ?_⟩
  rw [← integral_const_mul]
  have hj := hi.const_mul ((2 : ℝ)^n)
  refine le_trans (setIntegral_mono_on hf hj.integrableOn hc.measurableSet ?_)
    (setIntegral_le_integral hj (Filter.Eventually.of_forall fun x => by dsimp; positivity))
  intro x hx
  dsimp [F]
  rw [h1 x hx, one_mul, mul_comm ((2 : ℝ)^n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (omega_pos x).le
  rw [omega, div_le_iff₀ (denom_pos x)]
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

private lemma compact_ratio {s : Set (E n)} (hs : IsCompact s)
    {f g : E n → ℝ} (hf : Continuous f) (hg : Continuous g) (hp : ∀ x, 0 < g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, f x ≤ C * g x := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn
    (hf.div hg (fun x => (hp x).ne')).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => (div_le_iff₀ (hp x)).mp ?_⟩
  exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))

private lemma product_sq (b u : ℝ) (d v : E n) :
    let t := fun i => b * d i + v i * u
    t ⬝ᵥ t ≤ 2 * b^2 * (d ⬝ᵥ d) + 2 * (v ⬝ᵥ v) * u^2 := by
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (b * d i - v i * u)]

theorem estimates : Specs.IndexGeometry.GEO12.RoundChartCutoff.estimates := by
  intro n hn b hb hc h1
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a n := by
    unfold a
    exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hr : 0 < (n : ℝ) * (n - 1 : ℝ) := mul_pos (by linarith) (by linarith)
  let A := fun x : E n => a n / omega x ^ 2 * omega x ^ n
  let B := fun x : E n => (n : ℝ) * (n - 1 : ℝ) * omega x ^ n
  have hA : Continuous A :=
    (continuous_const.div (omega_cts.pow 2) (fun x => pow_ne_zero _ (omega_pos x).ne')).mul
      (omega_cts.pow n)
  have hB : Continuous B := continuous_const.mul (omega_cts.pow n)
  have hAp : ∀ x, 0 < A x := fun x =>
    mul_pos (div_pos ha (pow_pos (omega_pos x) _)) (pow_pos (omega_pos x) _)
  have hBp : ∀ x, 0 < B x := fun x => mul_pos hr (pow_pos (omega_pos x) _)
  let v := fun (x : E n) (i : Fin n) => fderiv ℝ b x (Pi.single i 1)
  have hv (i : Fin n) : Continuous (fun x => v x i) :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hvv : Continuous (fun x => v x ⬝ᵥ v x) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ => (hv i).mul (hv i)
  obtain ⟨C,hC,hcA⟩ := compact_ratio (s := tsupport b) hc
    ((hb.continuous.pow 2).const_mul (2 : ℝ)) hA hAp
  obtain ⟨L,hL,hcB⟩ := compact_ratio (s := tsupport b) hc
    (hvv.const_mul (2 : ℝ)) hB hBp
  refine ⟨C + L, add_nonneg hC hL, fun u D hu => ⟨energy hu, mass h1, ?_⟩⟩
  intro x
  have hca : 2 * b x ^ 2 ≤ (C + L) * A x := by
    by_cases hx : x ∈ tsupport b
    · exact (hcA x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (hAp x).le)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (add_nonneg hC hL) (hAp x).le
  have hcb : 2 * (v x ⬝ᵥ v x) ≤ (C + L) * B x := by
    by_cases hx : x ∈ tsupport b
    · exact (hcB x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (hBp x).le)
    · have hz : v x = 0 := by ext i; simp [v, fderiv_of_notMem_tsupport ℝ hx]
      rw [hz, zero_dotProduct, mul_zero]
      exact mul_nonneg (add_nonneg hC hL) (hBp x).le
  have hd : 0 ≤ D x ⬝ᵥ D x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine (product_sq (b x) (u x) (D x) (v x)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hca hd)
    (mul_le_mul_of_nonneg_right hcb (sq_nonneg (u x)))).trans_eq ?_
  dsimp [A,B]
  ring

end IndexGeometry.GEO12.RoundChartCutoff
