import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_AIRY
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate
namespace JointExpansions.AN15.Airy

theorem canonicalAi : Differentiable ℂ Ai ∧ ∀ z : ℂ, deriv (deriv Ai) z = z * Ai z :=
  ⟨differentiable_Ai, Ai_ode⟩

theorem omega_cube : omega ^ 3 = 1 := by
  unfold omega
  rw [← exp_nat_mul, show (↑(3 : ℕ) : ℂ) * (2 * Real.pi * I / 3) =
    2 * Real.pi * I by push_cast; ring, exp_two_pi_mul_I]

private lemma omega_sq_cube : (omega ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, omega_cube, one_pow]

private def ray (u z : ℂ) := ∫ r : ℝ in Set.Ioi 0, rayMoment u 0 z r

private lemma ray_rotate (u z c : ℂ) (h : c ^ 3 = 1) :
    c * ray u (c * z) = ray (c * u) z := by
  unfold ray
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp only [rayMoment, pow_zero, mul_one, kernel]
  rw [show (r : ℂ) * (c * u) = c * (r * u) by ring, mul_pow c, h, one_mul,
    show z * (c * (r * u)) = c * z * (r * u) by ring, mul_assoc c u]

private lemma Ai_rays (z : ℂ) :
    Ai z = (ray uPlus z - ray uMinus z) / (2 * Real.pi * I) := by
  rw [← contourMoment_zero]
  unfold contourMoment ray
  rw [integral_sub (rayMoment_integrable _ (.inl rfl) 0 z)
    (rayMoment_integrable _ (.inr rfl) 0 z)]

private lemma rotate_Ai (z c : ℂ) (h : c ^ 3 = 1) :
    c * Ai (c * z) = (ray (c * uPlus) z - ray (c * uMinus) z) / (2 * Real.pi * I) := by
  rw [Ai_rays, ← mul_div_assoc, mul_sub, ray_rotate _ _ _ h, ray_rotate _ _ _ h]

theorem Ai_rotation (z : ℂ) :
    Ai z + omega * Ai (omega * z) + omega ^ 2 * Ai (omega ^ 2 * z) = 0 := by
  have h : omega * uMinus = uPlus := by
    unfold omega uMinus uPlus
    rw [← exp_add]
    congr 1
    ring
  have h₂ : omega ^ 2 * uMinus = omega * uPlus := by rw [sq, mul_assoc, h]
  have h₃ : omega ^ 2 * uPlus = uMinus := by
    rw [← h, ← mul_assoc, ← pow_succ, omega_cube, one_mul]
  rw [rotate_Ai _ _ omega_cube, rotate_Ai _ _ omega_sq_cube, Ai_rays, h, h₂, h₃]
  ring

private lemma conj_ray (u z : ℂ) : conj (ray u z) = ray (conj u) (conj z) := by
  unfold ray
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with r
  simp [rayMoment, kernel, ← exp_conj, map_ofNat]

theorem Ai_conj (z : ℂ) : Ai (conj z) = conj (Ai z) := by
  have hp : conj uPlus = uMinus := by simp [uPlus, uMinus, ← exp_conj, map_ofNat]
  have hm : conj uMinus = uPlus := by rw [← hp, starRingEnd_self_apply]
  rw [Ai_rays, Ai_rays, map_div₀, map_sub, conj_ray, conj_ray, hp, hm]
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I, mul_neg, div_neg, ← neg_div, neg_sub]

theorem conj_omega : conj omega = omega ^ 2 := by
  have h : conj omega * omega = 1 := by
    unfold omega
    rw [← exp_conj, ← exp_add]
    simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]
    ring_nf
    exact exp_zero
  calc
    conj omega = conj omega * omega ^ 3 := by rw [omega_cube, mul_one]
    _ = omega ^ 2 := by rw [pow_succ', ← mul_assoc, h, one_mul]

theorem Bi_conj (z : ℂ) : Bi (conj z) = conj (Bi z) := by
  have h : conj (omega ^ 2) = omega := by rw [← conj_omega, starRingEnd_self_apply]
  unfold Bi
  rw [map_add, map_mul, map_mul, ← Ai_conj, ← Ai_conj, map_mul, map_mul, h, conj_omega]
  simp [← exp_conj, map_ofNat, add_comm]

private lemma rotated_deriv (a c z : ℂ) :
    HasDerivAt (fun w => a * Ai (c * w)) (a * (deriv Ai (c * z) * c)) z :=
  (((differentiable_Ai (c * z)).hasDerivAt.comp z
    (show HasDerivAt (fun w => c * w) c z by
      simpa using (hasDerivAt_id' z).const_mul c))).const_mul a

private lemma rotated_second (a c z : ℂ) (hc : c ^ 3 = 1) :
    HasDerivAt (fun w => a * (deriv Ai (c * w) * c)) (z * (a * Ai (c * z))) z := by
  have h := ((((differentiable_Ai.deriv (c * z)).hasDerivAt.comp z
    (show HasDerivAt (fun w => c * w) c z by
      simpa using (hasDerivAt_id' z).const_mul c)).mul_const c).const_mul a)
  rw [Ai_ode, show a * (c * z * Ai (c * z) * c * c) =
    z * (a * Ai (c * z)) * c ^ 3 by ring, hc, mul_one] at h
  exact h

theorem canonicalBi : Differentiable ℂ Bi ∧ ∀ z : ℂ, deriv (deriv Bi) z = z * Bi z := by
  let a := exp (-I * Real.pi / 6)
  let b := exp (I * Real.pi / 6)
  let D := fun z => a * (deriv Ai (omega ^ 2 * z) * omega ^ 2) +
    b * (deriv Ai (omega * z) * omega)
  have h (z : ℂ) : HasDerivAt Bi (D z) z :=
    (rotated_deriv a (omega ^ 2) z).add (rotated_deriv b omega z)
  refine ⟨fun z => (h z).differentiableAt, fun z => ?_⟩
  rw [show deriv Bi = D from funext fun w => (h w).deriv]
  unfold Bi
  rw [mul_add]
  exact ((rotated_second a _ z omega_sq_cube).add (rotated_second b _ z omega_cube)).deriv

private lemma real_derivs (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hc : ∀ z, f (conj z) = conj (f z)) (g : ℝ → ℝ) (hg : ∀ x : ℝ, g x = (f x).re)
    (n : ℕ) (x : ℝ) :
    (↑(iteratedDeriv n g x) : ℂ) = iteratedDeriv n f x ∧
    HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n+1) g x) x := by
  have hd (k : ℕ) : Differentiable ℂ (iteratedDeriv k f) := by
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have step (k : ℕ) (e : ∀ y : ℝ, (↑(iteratedDeriv k g y) : ℂ) = iteratedDeriv k f y)
      (y : ℝ) : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k+1) g y) y := by
    have h := ((hd k y).hasDerivAt.real_of_complex)
    simp only [← e, ofReal_re] at h
    rw [iteratedDeriv_succ, h.deriv]
    exact h
  have agree (k : ℕ) (y : ℝ) : (↑(iteratedDeriv k g y) : ℂ) = iteratedDeriv k f y := by
    induction k generalizing y with
    | zero =>
      simp only [iteratedDeriv_zero, hg]
      exact conj_eq_iff_re.mp (by rw [← hc, conj_ofReal])
    | succ k ih =>
      have h := (step k ih y).ofReal_comp
      change HasDerivAt (fun t : ℝ => (↑(iteratedDeriv k g t) : ℂ))
        (↑(iteratedDeriv (k+1) g y) : ℂ) y at h
      simp only [ih] at h
      rw [iteratedDeriv_succ (n := k) (f := f)]
      exact h.unique (hd k y).hasDerivAt.comp_ofReal
  exact ⟨agree n x, step n (agree n) x⟩

theorem Ai_real_derivs (n : ℕ) (x : ℝ) :
    (↑(iteratedDeriv n AiReal x) : ℂ) = iteratedDeriv n Ai x ∧
    HasDerivAt (iteratedDeriv n AiReal) (iteratedDeriv (n+1) AiReal x) x :=
  real_derivs Ai differentiable_Ai Ai_conj AiReal (fun _ => rfl) n x

theorem Bi_real_derivs (n : ℕ) (x : ℝ) :
    (↑(iteratedDeriv n BiReal x) : ℂ) = iteratedDeriv n Bi x ∧
    HasDerivAt (iteratedDeriv n BiReal) (iteratedDeriv (n+1) BiReal x) x :=
  real_derivs Bi canonicalBi.1 Bi_conj BiReal (fun _ => rfl) n x

end JointExpansions.AN15.Airy
