import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TwoScaleAverage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePhaseAverage

open MeasureTheory

namespace ComplexShiftLimits.Companion.TwoScaleAverage

open OrdinaryV89.AffinePhaseAverageSpec (Arrays error primeFamily)

theorem phaseAverage : TwoScaleAverageSpec.phaseAverageStatement := by
  classical
  intro k v A d₀ B hB Aux _ P J ν C F M hP hJ hSupport hRate large hBound
  let G (n : ℕ) : Arrays (C n) (J n) :=
    { value := fun m x p i =>
        if p ∈ primeFamily B (P n) large then (F n).value m x p i else 0
      measurable_value := by
        intro m p i
        by_cases hp : p ∈ primeFamily B (P n) large
        · simpa only [hp, ite_true] using (F n).measurable_value m p i
        · simpa only [hp, ite_false] using
            (measurable_const : Measurable[(C n).background] (fun _ => (0 : ℂ))) }
  have hG : ∃ R : ℝ, ∀ n, ∀ᵐ x ∂TwoScaleDataSpec.law A (P n) (ν n), ∀ p i,
      ‖(G n).value ((C n).message x) x p i‖ ≤ R := by
    obtain ⟨R, hR⟩ := hBound
    refine ⟨max R 0, fun n => ?_⟩
    filter_upwards [hR n] with x hx
    intro p i
    by_cases hp : p ∈ primeFamily B (P n) large
    · simpa only [G, hp, ite_true] using (hx p hp i).trans (le_max_left R 0)
    · simpa only [G, hp, ite_false, norm_zero] using le_max_right R 0
  have hEq (n : ℕ) : error (C n) (G n) large = error (C n) (F n) large := by
    unfold error
    apply integral_congr_ae
    filter_upwards [] with x
    apply congrArg norm
    unfold OrdinaryV89.AffinePredictionSpec.primeMean
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    simp only [G, hp, ite_true]
  have h := OrdinaryV89.AffinePhaseAverage.phaseAverage A d₀ B hB Aux P J ν C G M
    hP hJ hSupport hRate hG large
  simp only [hEq] at h
  exact h

end ComplexShiftLimits.Companion.TwoScaleAverage
