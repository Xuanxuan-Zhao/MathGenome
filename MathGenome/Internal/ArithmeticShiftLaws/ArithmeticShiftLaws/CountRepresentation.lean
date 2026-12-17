import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RepresentationClosure
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountRepresentation
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FinCases

open scoped DualNumber

namespace ArithmeticShiftLaws

noncomputable section

abbrev logDivisorCount := CountRepresentationSpec.logDivisorCount
abbrev normalizedDivisorSum := CountRepresentationSpec.normalizedDivisorSum
abbrev nonBandCountRow := CountRepresentationSpec.nonBandCountRow
abbrev omegaDualMap := CountRepresentationSpec.omegaDualMap

theorem logDivisorCount_additive : IsAdditive logDivisorCount := by
  intro m n hm hn hc
  have hcount (k : ℕ) (hk : 0 < k) : (divisorCount k : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩ :
      k.divisors.card ≠ 0)
  have hmul : divisorCount (m * n) = divisorCount m * divisorCount n := hc.card_divisors_mul
  change Real.logb 2 (divisorCount (m * n) : ℝ) =
    Real.logb 2 (divisorCount m : ℝ) + Real.logb 2 (divisorCount n : ℝ)
  rw [hmul, Nat.cast_mul, Real.logb_mul (hcount m hm) (hcount n hn)]

theorem normalizedDivisorSum_multiplicative : IsMultiplicative normalizedDivisorSum := by
  refine ⟨by simp [normalizedDivisorSum, CountRepresentationSpec.normalizedDivisorSum,
    CountRowsSpec.divisorSum], ?_⟩
  intro m n _ _ hc
  have hmul : divisorSum (m * n) = divisorSum m * divisorSum n := hc.sum_divisors_mul
  change (divisorSum (m * n) : ℝ) / (↑(m * n) : ℝ) =
    ((divisorSum m : ℝ) / m) * ((divisorSum n : ℝ) / n)
  rw [hmul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

open private dualCoordinates from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RepresentationClosure

private local instance : FiniteDimensional ℂ ℂ[ε] :=
  Module.Finite.of_surjective dualCoordinates.symm.toLinearMap dualCoordinates.symm.surjective

private theorem dualMap_multiplicative {f : ℕ → ℂ} (hf : IsAdditive f) :
    IsMultiplicative (E := ℂ[ε]) (fun n => (1, f n)) := by
  refine ⟨?_, ?_⟩
  · apply TrivSqZeroExt.ext
    · rfl
    · exact additive_one f hf
  · intro m n hm hn hc
    apply TrivSqZeroExt.ext
    · exact (one_mul (1 : ℂ)).symm
    · change f (m * n) = 1 * f n + f m * 1
      rw [one_mul, mul_one, add_comm]
      exact hf m n hm hn hc

private theorem omegaCast_additive : IsAdditive (fun n => (omega n : ℂ)) := by
  intro m n hm hn hc
  change (omega (m * n) : ℂ) = (omega m : ℂ) + (omega n : ℂ)
  exact_mod_cast omega_additive m n hm hn hc

private theorem bigOmegaCast_additive : IsAdditive (fun n => (bigOmega n : ℂ)) := by
  intro m n hm hn _
  change (bigOmega (m * n) : ℂ) = (bigOmega m : ℂ) + (bigOmega n : ℂ)
  exact_mod_cast bigOmega_mul m n hm hn

private theorem logDivisorCountCast_additive : IsAdditive (fun n => (logDivisorCount n : ℂ)) := by
  intro m n hm hn hc
  change (logDivisorCount (m * n) : ℂ) = (logDivisorCount m : ℂ) + (logDivisorCount n : ℂ)
  exact_mod_cast logDivisorCount_additive m n hm hn hc

private def dualConstant : ℂ[ε] →ₗ[ℂ] ℂ :=
  (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toLinearMap

private def normalizeCount (N : ℕ) : ℂ[ε] →ₗ[ℂ] ℂ :=
  ((Real.sqrt (countPrimeReciprocalSum N) : ℂ)⁻¹) •
    (TrivSqZeroExt.sndHom ℂ ℂ - (countPrimeReciprocalSum N : ℂ) • dualConstant)

private theorem normalizeCount_apply (N : ℕ) (x : ℝ) :
    normalizeCount N (1, (x : ℂ)) =
      (((x - countPrimeReciprocalSum N) / Real.sqrt (countPrimeReciprocalSum N) : ℝ) : ℂ) := by
  change (Real.sqrt (countPrimeReciprocalSum N) : ℂ)⁻¹ *
    ((x : ℂ) - (countPrimeReciprocalSum N : ℂ) * 1) = _
  push_cast
  rw [mul_one, div_eq_mul_inv, mul_comm]

private theorem centeredOmega_eq_normalizeCount (N n : ℕ) (hn : 0 < n) :
    (centeredOmega N n : ℂ) = normalizeCount N (omegaDualMap n) := by
  change (centeredOmega N n : ℂ) = normalizeCount N (1, (omega n : ℂ))
  simpa [centeredOmega, CountRowsSpec.centeredOmega, hn.ne'] using
    (normalizeCount_apply N (omega n : ℝ)).symm

theorem centeredOmega_dualRepresentation :
    CountRepresentationSpec.centeredOmega_dualRepresentationStatement := by
  refine ⟨?_, dualMap_multiplicative omegaCast_additive, normalizeCount, ?_⟩
  · rw [dualCoordinates.finrank_eq, Module.finrank_prod]
    simp
  · exact centeredOmega_eq_normalizeCount

private abbrev CountAlgebra := (Fin 3 → ℂ[ε]) × ℂ

private def countMap (n : ℕ) : CountAlgebra :=
  (![omegaDualMap n, (1, (bigOmega n : ℂ)), (1, (logDivisorCount n : ℂ))],
    (normalizedDivisorSum n : ℂ))

private theorem countMap_multiplicative : IsMultiplicative countMap := by
  have hω := dualMap_multiplicative omegaCast_additive
  have hΩ := dualMap_multiplicative bigOmegaCast_additive
  have hτ := dualMap_multiplicative logDivisorCountCast_additive
  have hσ := normalizedDivisorSum_multiplicative
  refine ⟨Prod.ext (funext ?_) ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hω.1
    · exact hΩ.1
    · exact hτ.1
  · change (normalizedDivisorSum 1 : ℂ) = 1
    exact_mod_cast hσ.1
  · intro m n hm hn hc
    refine Prod.ext (funext ?_) ?_
    · intro i
      fin_cases i
      · exact hω.2 m n hm hn hc
      · exact hΩ.2 m n hm hn hc
      · exact hτ.2 m n hm hn hc
    · change (normalizedDivisorSum (m * n) : ℂ) =
        (normalizedDivisorSum m : ℂ) * (normalizedDivisorSum n : ℂ)
      exact_mod_cast hσ.2 m n hm hn hc

private def countProjection (i : Fin 3) : CountAlgebra →ₗ[ℂ] ℂ[ε] :=
  (LinearMap.proj i).comp (LinearMap.fst ℂ (Fin 3 → ℂ[ε]) ℂ)

private def countCoefficient (i : Fin 3) : CountAlgebra →ₗ[ℂ] ℂ :=
  (TrivSqZeroExt.sndHom ℂ ℂ).comp (countProjection i)

private def observeCounts (N : ℕ) : CountAlgebra →ₗ[ℂ] (Fin 6 → ℂ) :=
  LinearMap.pi
    ![(normalizeCount N).comp (countProjection 0),
      (normalizeCount N).comp (countProjection 1),
      (normalizeCount N).comp (countProjection 2),
      countCoefficient 1 - countCoefficient 0,
      countCoefficient 2 - countCoefficient 0,
      LinearMap.snd ℂ (Fin 3 → ℂ[ε]) ℂ]

theorem nonBandCountRow_fixedRepresentation :
    CountRepresentationSpec.nonBandCountRow_fixedRepresentationStatement := by
  refine ⟨CountAlgebra, inferInstance, inferInstance, inferInstance, countMap,
    countMap_multiplicative, observeCounts, ?_⟩
  intro N n hn
  funext i
  change nonBandCountRow N n i = observeCounts N (countMap n) i
  rw [observeCounts, LinearMap.pi_apply]
  simp only [nonBandCountRow, CountRepresentationSpec.nonBandCountRow, ite_eq_right hn.ne']
  fin_cases i
  · exact centeredOmega_eq_normalizeCount N n hn
  · exact (normalizeCount_apply N (bigOmega n : ℝ)).symm
  · exact (normalizeCount_apply N (logDivisorCount n)).symm
  · exact Complex.ofReal_sub (bigOmega n : ℝ) (omega n : ℝ)
  · exact Complex.ofReal_sub (logDivisorCount n) (omega n : ℝ)
  · rfl

end

end ArithmeticShiftLaws
