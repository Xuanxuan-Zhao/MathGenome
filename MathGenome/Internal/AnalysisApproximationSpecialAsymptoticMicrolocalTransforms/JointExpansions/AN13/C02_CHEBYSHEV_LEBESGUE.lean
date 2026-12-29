import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_LEBESGUE
import MathGenome.Internal.NumericalAnalysis.NumAnalysis206.Approximation.ChebyshevLebesgue
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_CHEBYSHEV_LEBESGUE

noncomputable section
namespace JointExpansions.AN13
open NumAnalysis206.Approximation NumAnalysis206.Approximation.ChebyshevLebesgue
open Real

private theorem norm_eq_constant (K : Type*) [RCLike K] {a b : ℝ} (hab : a < b)
    {n : ℕ} (x : Fin (n+1) → Set.Icc a b) (hx : Function.Injective x) :
    ‖interpolationCLM K x‖ = lebesgueConstant x := by
  have h := (lebesgueInterpolation K x hx).2.2.1
  have e (t : Set.Icc a b) : ∑ j, ‖cardinalFun K x j t‖ = lebesgueFunction x t := by
    apply Finset.sum_congr rfl
    intro j _
    rw [cardinalFun_product, norm_prod]
    simp only [Specs.NumAnalysis206.Approximation.cardinalValue, Polynomial.eval_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro k _
    rw [norm_div, ← RCLike.ofReal_sub, ← RCLike.ofReal_sub,
      RCLike.norm_ofReal, RCLike.norm_ofReal, abs_mul, abs_inv, div_eq_mul_inv, mul_comm]
  obtain ⟨t, ht, ht'⟩ := lebesgue_maximum x hab
  obtain ⟨u, hu⟩ := h.1
  apply le_antisymm
  · exact hu ▸ (e u).le.trans (ht' u)
  · exact (ht.trans (e t).symm).le.trans (h.2 (Set.mem_range_self t))

private def endpointTerm (m j : ℕ) : ℝ :=
  |(cardinal (Finset.range m) (Chebyshev.node m) j).eval 1|

private lemma endpoint_identity (m j : ℕ) (hj : j < m) :
    endpointTerm m j * m * sin (angle m j / 2) = cos (angle m j / 2) := by
  have hp := angle_mem m j hj
  have hlt : cos (angle m j) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.2.le hp.1
  have hn : cos 0 ≠ Chebyshev.node m j := by
    rw [cos_zero, node_cos_angle]
    exact hlt.ne'
  have hc := congrArg abs (cardinal_mul_derivative m j hj (cos 0) hn)
  rw [abs_mul, abs_mul, Chebyshev.cosine, mul_zero, cos_zero, abs_one,
    node_cos_angle, abs_of_pos (sub_pos.mpr hlt)] at hc
  have hd := abs_derivative_at_root m j hj
  have he : endpointTerm m j * m * (1 - cos (angle m j)) = sin (angle m j) := by
    calc
      _ = (endpointTerm m j * |(Chebyshev.t m).derivative.eval (Chebyshev.node m j)| *
          (1 - cos (angle m j))) * sin (angle m j) := by rw [← hd]; ring
      _ = _ := (congrArg (· * sin (angle m j)) hc).trans (one_mul _)
  let t := angle m j / 2
  have ht : 0 < sin t := sin_pos_of_mem_Ioo (by unfold t; constructor <;> linarith [hp.1,hp.2])
  have h₂ : 2 * t = angle m j := by unfold t; ring
  have hcos : 1 - cos (angle m j) = 2 * sin t ^ 2 := by
    rw [← h₂, cos_two_mul]
    linarith [sin_sq_add_cos_sq t]
  rw [hcos, ← h₂, sin_two_mul] at he
  apply (mul_right_cancel₀ (show 2 * sin t ≠ 0 by positivity))
  change endpointTerm m j * m * sin t * _ = cos t * _
  linear_combination he

private lemma reciprocal_bound (m j : ℕ) (hj : j < m) :
    ((j : ℝ) + 1)⁻¹ ≤ π / 2 * endpointTerm m j + (m : ℝ)⁻¹ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have ha : 0 ≤ endpointTerm m j := abs_nonneg _
  obtain ⟨hp,hq⟩ := angle_mem m j hj
  have h := one_sub_mul_le_cos (show 0 ≤ angle m j / 2 by linarith)
    (show angle m j / 2 ≤ π / 2 by linarith)
  rw [← endpoint_identity m j hj] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (sin_le (by linarith : 0 ≤ angle m j / 2))
    (mul_nonneg ha hm.le))
  have h1 : 1 ≤ (π / 2 * endpointTerm m j + (m : ℝ)⁻¹) * (j + (1:ℝ)/2) := by
    unfold angle at h'
    have hpi := pi_pos
    field_simp at h' ⊢
    linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ) < j + 1)]
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma harmonic_endpoint (m : ℕ) (hm : 0 < m) :
    log m ≤ π / 2 * (∑ j ∈ Finset.range m, endpointTerm m j) + 1 := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Finset.sum_le_sum (s := Finset.range m)
    (fun j hj => reciprocal_bound m j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_inv_cancel₀ hp.ne'] at h
  have hl := log_add_one_le_harmonic m
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Rat.cast_add, Rat.cast_one, Nat.cast_add,
    Nat.cast_one] at hl
  exact (log_le_log hp (by linarith : (m : ℝ) ≤ m + 1)).trans (hl.trans h)

private lemma lower_bound (n : ℕ) :
    (π / 2 + 2)⁻¹ * (1 + log (n + 1)) ≤ lebesgueConstant (standardNodes n) := by
  let t : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have he : lebesgueFunction (standardNodes n) t =
      ∑ j ∈ Finset.range (n + 1), endpointTerm (n + 1) j := by
    change (∑ i : Fin (n + 1),
      |(cardinal Finset.univ (fun j : Fin (n + 1) => Chebyshev.node (n + 1) j) i).eval 1|) = _
    simp_rw [cardinal_fin_eq_range]
    exact Fin.sum_univ_eq_sum_range (endpointTerm (n + 1)) (n + 1)
  have h := harmonic_endpoint (n+1) (Nat.succ_pos _)
  rw [← he, Nat.cast_add, Nat.cast_one] at h
  have hu := h.trans (add_le_add (mul_le_mul_of_nonneg_left (lebesgueFunction_le (standardNodes n) t) (by positivity)) le_rfl)
  have h1 := lebesgueFunction_le (standardNodes n) (standardNodes n 0)
  rw [at_nodes] at h1
  rw [inv_mul_le_iff₀ (by positivity : 0 < π / 2 + 2)]
  linarith

theorem chebyshevLebesgue : Expected.chebyshevLebesgue := by
  obtain ⟨C,hC,h⟩ := logarithmic_bound
  refine ⟨(π / 2 + 2)⁻¹, C, by positivity, hC, ?_⟩
  intro K _ n
  change _ ≤ ‖interpolationCLM K (standardNodes n)‖ ∧
    ‖interpolationCLM K (standardNodes n)‖ ≤ _ ∧ _
  rw [norm_eq_constant K (by norm_num) _ (standardNodes_injective n)]
  refine ⟨lower_bound n, (h n).1, ?_⟩
  intro a b hab
  change _ ≤ ‖interpolationCLM K (affineNodes a b hab n)‖ ∧
    ‖interpolationCLM K (affineNodes a b hab n)‖ ≤ _
  rw [norm_eq_constant K hab _ (affineNodes_injective a b hab n), affine_constant]
  exact ⟨lower_bound n, (h n).1⟩

end JointExpansions.AN13
