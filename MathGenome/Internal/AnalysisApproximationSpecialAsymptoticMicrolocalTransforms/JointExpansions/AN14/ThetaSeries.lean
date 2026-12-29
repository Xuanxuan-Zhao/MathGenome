import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ThetaSeries

noncomputable section
open Complex
open scoped Real
namespace JointExpansions.AN14

private lemma term3 (τ z : ℂ) (j : ℤ) :
    theta3Term τ z j = jacobiTheta₂_term j (z / π) τ := by
  rw [theta3Term, nome, ← exp_int_mul, ← exp_add, jacobiTheta₂_term, Int.cast_pow]
  congr 1
  field_simp
  ring

private lemma term1 (τ z : ℂ) (j : ℤ) :
    theta1Term τ z j = (quarterNome τ * exp (I * z)) *
      jacobiTheta₂_term j ((z + π * τ / 2 + π / 2) / π) τ := by
  rw [theta1Term, quarterNome, jacobiTheta₂_term, ← exp_pi_mul_I, ← exp_int_mul]
  simp only [← exp_add]
  congr 1
  field_simp
  ring

private lemma normal_aux (f : ℂ → ℂ → ℤ → ℂ) (c w : ℂ × ℂ → ℂ)
    (hc : Continuous c) (hw : Continuous w)
    (he : ∀ (p : ℂ × ℂ) j, f p.1 p.2 j = c p * jacobiTheta₂_term j (w p) p.1) :
    ThetaNormal f := by
  intro K hK hpos
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨0, summable_zero, by simp⟩
  obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn hn
    (f := fun p => p.1.im) (by fun_prop)
  obtain ⟨S, hS⟩ := hK.bddAbove_image (f := fun p => |(w p).im|) (by fun_prop)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.norm.continuousOn
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound S (hpos t ht) 0).mul_left C
  simp only [pow_zero, one_mul] at hs
  refine ⟨_, hs, ?_⟩
  intro p hp j
  rw [he, norm_mul]
  exact mul_le_mul (hC (Set.mem_image_of_mem _ hp))
    (norm_jacobiTheta₂_term_le (hpos t ht) (z := w p) (τ := p.1)
      (hS (Set.mem_image_of_mem _ hp)) (hmin hp) j)
    (norm_nonneg _) ((norm_nonneg _).trans (hC (Set.mem_image_of_mem _ hp)))

private lemma shifted {f : ℂ → ℂ → ℤ → ℂ} (h : ThetaNormal f) :
    ThetaNormal (fun τ z => f τ (z + π / 2)) := by
  intro K hK hp
  let g : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, p.2 + π / 2)
  obtain ⟨b, hb, hbound⟩ := h (g '' K) (hK.image (by unfold g; fun_prop))
    (by rintro _ ⟨p, h, rfl⟩; exact hp p h)
  exact ⟨b, hb, fun p h => hbound (g p) (Set.mem_image_of_mem _ h)⟩

theorem theta_normal : Specs.normal := by
  have a := normal_aux theta1Term (fun p => quarterNome p.1 * exp (I * p.2))
    (fun p => (p.2 + π * p.1 / 2 + π / 2) / π)
    (by unfold quarterNome; fun_prop) (by fun_prop) (fun p => term1 _ _)
  have b := normal_aux theta3Term (fun _ => 1) (fun p => p.2 / π)
    continuous_const (by fun_prop) (by intro p j; rw [one_mul, term3])
  exact ⟨a, shifted a, b, shifted b⟩

lemma theta3_jacobi (τ z : ℂ) : theta3 τ z = jacobiTheta₂ (z / π) τ :=
  tsum_congr (term3 τ z)

lemma theta1_shifted (τ z : ℂ) :
    theta1 τ z = -I * (exp (π * I * τ / 4 + I * z) * theta4 τ (z + π * τ / 2)) := by
  simp only [theta1, term1, tsum_mul_left, theta4, theta3_jacobi, jacobiTheta₂, exp_add, quarterNome]

private lemma even3 (τ z : ℂ) : theta3 τ (-z) = theta3 τ z := by
  rw [theta3_jacobi, neg_div, jacobiTheta₂_neg_left, theta3_jacobi]

private lemma period3 (τ z : ℂ) : theta3 τ (z + π) = theta3 τ z := by
  rw [theta3_jacobi, add_div, div_self (ofReal_ne_zero.mpr Real.pi_ne_zero),
    jacobiTheta₂_add_left, theta3_jacobi]

private lemma quasi3 (τ z : ℂ) :
    theta3 τ (z + π * τ) = exp (-(π * I * τ) + -2 * I * z) * theta3 τ z := by
  rw [theta3_jacobi, add_div, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr Real.pi_ne_zero),
    jacobiTheta₂_add_left', theta3_jacobi]
  congr 2
  field_simp
  ring

private lemma even4 (τ z : ℂ) : theta4 τ (-z) = theta4 τ z := by
  unfold theta4
  rw [show -z + (π : ℂ) / 2 = -(z + π / 2) + π by ring, period3, even3]

private lemma quasi4 (τ z : ℂ) :
    theta4 τ (z + π * τ) = -exp (-(π * I * τ) + -2 * I * z) * theta4 τ z := by
  unfold theta4
  rw [add_right_comm, quasi3, show -(π * I * τ) + -2 * I * (z + π / 2) =
    -(π * I * τ) + -2 * I * z - π * I by ring, exp_sub, exp_pi_mul_I, div_neg, div_one]

private lemma half1 (τ z : ℂ) :
    theta1 τ (z + π * τ / 2) = I * (exp (-(π * I * τ / 4) + -I * z) * theta4 τ z) := by
  rw [theta1_shifted, show z + π * τ / 2 + π * τ / 2 = z + π * τ by ring, quasi4,
    ← mul_assoc (exp _) (-exp _) _, mul_neg, ← exp_add,
    show π * I * τ / 4 + I * (z + π * τ / 2) + (-(π * I * τ) + -2 * I * z) =
      -(π * I * τ / 4) + -I * z by ring]
  ring

theorem theta_halfShift : Specs.halfShift := by
  intro τ _ z
  dsimp only [quarterNome]
  rw [← exp_neg, mul_assoc I, ← exp_add]
  constructor
  · rw [half1, mul_assoc I (exp _)]
  · rw [theta1_shifted, mul_mul_mul_comm I _ (-I) _, mul_neg, I_mul_I, neg_neg,
      one_mul, ← mul_assoc, ← exp_add,
      show -(π * I * τ / 4) + -I * z + (π * I * τ / 4 + I * z) = 0 by ring,
      exp_zero, one_mul]

private lemma odd1 (τ z : ℂ) : theta1 τ (-z) = -theta1 τ z := by
  have h := half1 τ (-(z + π * τ / 2))
  rw [show -(z + π * τ / 2) + π * τ / 2 = -z by ring, even4,
    show -(π * I * τ / 4) + -I * -(z + π * τ / 2) = π * I * τ / 4 + I * z by ring] at h
  rw [h, theta1_shifted, neg_mul, neg_neg]

private lemma period1 (τ z : ℂ) : theta1 τ (z + π) = -theta1 τ z := by
  rw [theta1_shifted, theta1_shifted, show z + (π : ℂ) + π * τ / 2 =
    z + π * τ / 2 + π by ring, theta4, theta4, add_right_comm (z + π * τ / 2),
    period3, show π * I * τ / 4 + I * (z + π) = π * I * τ / 4 + I * z + π * I by ring,
    exp_add_pi_mul_I]
  ring

theorem theta_realPeriod : Specs.realPeriod := by
  intro τ _ z
  refine ⟨period1 τ z, ?_, period3 τ z, ?_⟩
  · unfold theta2
    rw [add_right_comm, period1]
  · unfold theta4
    rw [add_right_comm, period3]

theorem theta_parity : Specs.parity := by
  intro τ _ z
  refine ⟨odd1 τ z, ?_, even3 τ z, even4 τ z⟩
  unfold theta2
  rw [show -z + (π : ℂ) / 2 = -(z + π / 2) + π by ring, period1, odd1, neg_neg]

private lemma quasi1 (τ z : ℂ) :
    theta1 τ (z + π * τ) = -exp (-(π * I * τ) + -2 * I * z) * theta1 τ z := by
  rw [theta1_shifted, theta1_shifted, add_right_comm z (π * τ), quasi4,
    ← mul_assoc (exp _) (-exp _) _, mul_neg, ← exp_add,
    show π * I * τ / 4 + I * (z + π * τ) + (-(π * I * τ) + -2 * I * (z + π * τ / 2)) =
      (-(π * I * τ) + -2 * I * z) + (π * I * τ / 4 + I * z) by ring,
    exp_add (-(π * I * τ) + -2 * I * z)]
  ring

theorem theta_tauPeriod : Specs.tauPeriod := by
  intro τ _ z
  dsimp only [nome]
  rw [← exp_neg, ← exp_add]
  refine ⟨quasi1 τ z, ?_, quasi3 τ z, quasi4 τ z⟩
  unfold theta2
  rw [add_right_comm, quasi1, show -(π * I * τ) + -2 * I * (z + π / 2) =
    -(π * I * τ) + -2 * I * z - π * I by ring, exp_sub, exp_pi_mul_I, div_neg, div_one, neg_neg]

end JointExpansions.AN14
