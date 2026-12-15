import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.GramBound
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalizedPrimes
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gram
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalizedPrimes
open scoped BigOperators
open LocalUniformity (primesUpTo)
open DirichletCharacter

open private finite_bessel separated_half_row
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gram

namespace OrdinaryV89.GramBound

noncomputable section

private def primitivePair {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Σ d : ℕ, DirichletCharacter ℂ d :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

private theorem primitivePair_injective {q : ℕ} :
    Function.Injective (primitivePair (q := q)) := by
  let induce (pair : Σ d : ℕ, DirichletCharacter ℂ d) : DirichletCharacter ℂ q :=
    if h : pair.1 ∣ q then changeLevel h pair.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : induce (primitivePair χ) = χ := by
    simpa only [induce, primitivePair, dite_eq_left χ.conductor_dvd_level] using
      χ.changeLevel_primitiveCharacter
  intro χ ψ h
  rw [← hleft χ, ← hleft ψ, h]

private def inverseSquareMass : ℝ :=
  ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

/-- A one-separated list of real frequencies has bounded inverse-square mass
about every center. Split at the center and use the estimate on each half. -/
private theorem separated_mass {ι : Type*} (s : Finset ι)
    (t : ι → ℝ) (v : ℝ)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 1 ≤ |t j - t k|) :
    (∑ j ∈ s, 1 / (1 + |t j - v|) ^ 2) ≤ 2 * inverseSquareMass := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => v ≤ t j), two_mul]
  apply add_le_add
  · calc
      _ = ∑ j ∈ s.filter (fun j => v ≤ t j), 1 / (1 + (t j - v)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2)]
      _ ≤ inverseSquareMass := by
        apply separated_half_row
        · exact fun j hj => sub_nonneg.mpr (Finset.mem_filter.mp hj).2
        · intro j hj k hk hne
          rw [show (t j - v) - (t k - v) = t j - t k by ring]
          exact hsep j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hne
  · calc
      _ = ∑ j ∈ s.filter (fun j => ¬ v ≤ t j), 1 / (1 + (v - t j)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (Finset.mem_filter.mp hj).2)),
          neg_sub]
      _ ≤ inverseSquareMass := by
        apply separated_half_row
        · exact fun j hj => sub_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hj).2)
        · intro j hj k hk hne
          rw [show (v - t j) - (v - t k) = t k - t j by ring]
          exact hsep k (Finset.mem_filter.mp hk).1 j (Finset.mem_filter.mp hj).1 hne.symm

private theorem exceptional_mass {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ) {V : ℝ}
    (hlist : TwistList V χ t) (i : Fin J) :
    letI := Classical.propDecidable
    (∑ j, (if primitivePair ((χ i)⁻¹ * χ j) ∈ sexticExceptionalCharacters
       then (1 : ℝ) else 0) / (1 + |t j - t i|) ^ 2) ≤ 4 * inverseSquareMass := by
  classical
  let pair j := primitivePair ((χ i)⁻¹ * χ j)
  let decay j := 1 / (1 + |t j - t i|) ^ 2
  let principal : Σ d : ℕ, DirichletCharacter ℂ d := ⟨1, 1⟩
  let quadratic : Σ d : ℕ, DirichletCharacter ℂ d := ⟨3, epsilonThree⟩
  have hfiber (ψ : Σ d : ℕ, DirichletCharacter ℂ d) :
      (∑ j, if pair j = ψ then decay j else 0) ≤ 2 * inverseSquareMass := by
    rw [← Finset.sum_filter]
    apply separated_mass
    intro j hj k hk hne
    have heq : pair j = pair k := ((Finset.mem_filter.mp hj).2).trans
      ((Finset.mem_filter.mp hk).2).symm
    have hdiff := primitivePair_injective heq
    exact hlist.2.2 j k hne (mul_left_cancel hdiff)
  calc
    _ ≤ ∑ j, ((if pair j = principal then decay j else 0) +
        (if pair j = quadratic then decay j else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      have hmem : pair j ∈ sexticExceptionalCharacters ↔
          pair j = principal ∨ pair j = quadratic := by
        simp [sexticExceptionalCharacters, principal, quadratic]
      have hdecay : 0 ≤ decay j := by dsimp [decay]; positivity
      change (if pair j ∈ sexticExceptionalCharacters then (1 : ℝ) else 0) /
        (1 + |t j - t i|) ^ 2 ≤ _
      rw [hmem, ite_div, zero_div]
      rw [show 1 / (1 + |t j - t i|) ^ 2 = decay j from rfl]
      split_ifs <;> first | tauto | linarith only [hdecay]
    _ ≤ 4 * inverseSquareMass := by
      rw [Finset.sum_add_distrib]
      linarith only [hfiber principal, hfiber quadratic]

/-- The unrestricted list estimate, conditional on the localized prime sum bound. -/
theorem prime_gram_conditional
    (hkernel : LocalizedPrimesSpec.localizedPrimeBoundStatement) :
    GramBoundSpec.primeGramStatement := by
  classical
  intro Φ hΦ
  let F (x : ℝ) : ℂ := Φ x
  obtain ⟨C, hC, hbound⟩ := hkernel F (gramCutoff_to_kernel Φ hΦ) 2 (by norm_num)
  let R : ℝ := 4 * inverseSquareMass
  have hR : 0 ≤ R :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  let D := C * (R + 1)
  have hD : 0 < D := mul_pos hC (by linarith)
  refine ⟨D, hD, ?_⟩
  intro q inst P V J χ t a hP hlist
  have hPpos : 0 < P := by linarith
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hV := hlist.1
  let E := kernelError P q V
  have hE : 0 ≤ E := by
    unfold E kernelError kernelLog
    apply mul_nonneg (Real.rpow_nonneg hPpos.le _)
    apply Real.log_nonneg
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hV]
  let w j := primeVector Φ P (χ j) (t j)
  simp_rw [primeInner_conj P, norm_star]
  change _ ≤ (D * (P + (J : ℝ) * E)) * _
  apply finite_bessel _ w _
    (mul_nonneg hD.le (add_nonneg hPpos.le (mul_nonneg (Nat.cast_nonneg _) hE)))
  intro i
  let weight (j : Fin J) : ℝ :=
    (if primitivePair ((χ i)⁻¹ * χ j) ∈ sexticExceptionalCharacters then 1 else 0) /
      (1 + |t j - t i|) ^ 2
  have hweight : (∑ j, weight j) ≤ R := exceptional_mass χ t hlist i
  have hj (j : Fin J) :
      ‖∑ p ∈ primesUpTo (3 * P), w i p * star (w j p)‖ ≤
        C * (P * weight j + E) := by
    let η := (χ i)⁻¹ * χ j
    let u := t j - t i
    have hentry : (∑ p ∈ primesUpTo (3 * P), w i p * star (w j p)) =
        primeKernel F η P u := by
      simpa only [primeInner, mul_comm (star _)] using
        gram_entry Φ hΦ (χ i) (χ j) P (t i) (t j) hP
    rw [hentry]
    let : NeZero η.conductor := ⟨η.conductor_ne_zero⟩
    have hk := hbound P hP η η.primitiveCharacter η.primitiveCharacter_isPrimitive
      η.conductor_dvd_level η.changeLevel_primitiveCharacter u
    have hu : |u| ≤ 2 * V := (abs_sub _ _).trans (by linarith [hlist.2.1 i, hlist.2.1 j])
    have harg : 0 < 2 * (q : ℝ) * (3 + |u|) :=
      mul_pos (by linarith) (by linarith [abs_nonneg u])
    have hlog := Real.log_le_log harg (by gcongr :
      2 * (q : ℝ) * (3 + |u|) ≤ 2 * (q : ℝ) * (3 + 2 * V))
    have hk' : ‖primeKernel F η P u‖ / P ≤
        C * (weight j + P ^ (-(8 * rho0)) * Real.log (2 * (q : ℝ) * (3 + |u|))) := by
      by_cases hx : (⟨η.conductor, η.primitiveCharacter⟩ : Σ d : ℕ, DirichletCharacter ℂ d)
          ∈ sexticExceptionalCharacters
      · rw [ite_eq_left hx, Real.rpow_two] at hk
        dsimp only [weight]
        rw [primitivePair, ite_eq_left hx]
        exact hk
      · rw [ite_eq_right hx, Real.rpow_two] at hk
        dsimp only [weight]
        rw [primitivePair, ite_eq_right hx]
        exact hk
    calc
      _ ≤ (C * (weight j +
            P ^ (-(8 * rho0)) * Real.log (2 * (q : ℝ) * (3 + |u|)))) * P :=
        (div_le_iff₀ hPpos).mp hk'
      _ ≤ (C * (weight j + P ^ (-(8 * rho0)) * kernelLog q V)) * P := by
        unfold kernelLog
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hPpos.le _)) _)
            hC.le) hPpos.le
      _ = C * (P * weight j + E) := by
        have hpower : P * P ^ (-(8 * rho0)) = P ^ (1 - 8 * rho0) := by
          conv_lhs => arg 1; rw [← Real.rpow_one P]
          rw [← Real.rpow_add hPpos, sub_eq_add_neg]
        unfold E kernelError
        rw [← hpower]
        ring
  calc
    _ ≤ ∑ j, C * (P * weight j + E) := Finset.sum_le_sum fun j _ => hj j
    _ = C * (P * (∑ j, weight j) + (J : ℝ) * E) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ C * (P * R + (J : ℝ) * E) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hweight hPpos.le) _) hC.le
    _ ≤ D * (P + (J : ℝ) * E) := by
      apply le_trans ?_ (show C * ((R + 1) * (P + (J : ℝ) * E)) = _ by dsimp [D]; ring).le
      apply mul_le_mul_of_nonneg_left _ hC.le
      nlinarith only [hPpos, mul_nonneg hR (mul_nonneg (Nat.cast_nonneg J) hE)]

end
end OrdinaryV89.GramBound

theorem _root_.«OrdinaryV89».«GramBound».«prime_gram» : _root_.«OrdinaryV89».«GramBoundSpec».«primeGramStatement» :=
  @_root_.«OrdinaryV89».«GramBound».«prime_gram_conditional» (@_root_.«OrdinaryV89».«LocalizedPrimes».«localized_prime_bound»)
