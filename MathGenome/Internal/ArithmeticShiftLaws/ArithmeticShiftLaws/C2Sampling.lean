import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.C2Sampling
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WeightedSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RowOperations
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory OrdinaryV89
open scoped MeasureTheory
open CodingModelSpec CodingDescentSpec CodingSampleSpec CodingRowsSpec
open CodingTransportSpec (withObservation)

namespace ArithmeticShiftLaws.C2Sampling

open C2SamplingSpecs
open ComplexShiftLimits.Companion

noncomputable section

theorem primeWeightMean : primeWeightMeanStatement := RowOperations.primeWeightMean

theorem primeWeightSecondMoment : primeWeightSecondMomentStatement :=
  RowOperations.primeWeightSecondMoment

theorem primeWeightsIndependent : primeWeightsIndependentStatement :=
  RowOperations.primeWeightsIndependent

theorem phases : phasesStatement := WeightedSampling.phases

open private originalHits_disintegrates real_version
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSample

theorem slotHitLaw : slotHitLawStatement := originalHits_disintegrates

private theorem offset_at_position {Ω : Type*} [MeasurableSpace Ω]
    (A : PrefixModel Ω) (N P s : ℕ+) (x : Ω) (j : Fin (N.val * P.val))
    [NeZero s.val] (hj : j ∈ CRowDataSpecs.rowIndicesValue (N.val * P.val) s.val (A.z x))
    (hslot : j.val / s.val < N.val) :
    offset A s ⟨j.val / s.val, hslot⟩ x = j.val := by
  rw [CRowData.rowIndicesAtPhase] at hj
  have hmod : j.val % s.val = (CRowDataSpecs.phaseValue s.val (A.z x)).val := by
    simpa [CRowDataSpecs.phaseIndicesValue] using hj
  change (CRowDataSpecs.phaseValue s.val (A.z x)).val + s.val * (j.val / s.val) = j.val
  rw [← hmod, Nat.mod_add_div]

private theorem rowAverage_hits {Ω : Type*} [MeasurableSpace Ω]
    (A : PrefixModel Ω) (N P s : ℕ+) (x : Ω) (F : Finset Nat.Primes)
    (g : Fin (N.val * P.val) → Fin N.val → (F → Bool) → ℝ)
    [NeZero s.val] [NeZero (N.val * P.val)] :
    CRowDataSpecs.rowAverageValue ℝ (N.val * P.val) s.val (A.z x) (fun j =>
      if hj : j.val / s.val < N.val then
        g j ⟨j.val / s.val, hj⟩ (positionHits F (A.z x) j.val) else 0) =
    rowAverage ℝ (N.val * P.val) s.val (A.z x) (fun j =>
      if hj : j.val / s.val < N.val then
        g j ⟨j.val / s.val, hj⟩ (hits A s F ⟨j.val / s.val, hj⟩ x) else 0) := by
  unfold CRowDataSpecs.rowAverageValue rowAverage
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hslot : j.val / s.val < N.val
  · simp only [dite_eq_left hslot]
    congr 1
    change positionHits F (A.z x) j.val =
      positionHits F (A.z x) (offset A s ⟨j.val / s.val, hslot⟩ x)
    rw [offset_at_position A N P s x j hj hslot]
  · simp [hslot]

private theorem decoder_version {X Ω : Type*} [MeasurableSpace X] {k : ℕ}
    (ν : Measure X) (G : MeasurableSpace Ω) (y : X → Ω) (C : X → Fin k) (f : X → ℝ)
    (hf : EventuallyMeasurable (withObservation (G.comap y) C) (ae ν) f) :
    ∃ dec : Fin k → Ω → ℝ, (∀ v, Measurable[G] (dec v)) ∧
      ∀ᵐ x ∂ν, f x = dec (C x) (y x) := by
  obtain ⟨f₀, hf₀, heq⟩ := real_version ν _ f hf
  let pair (x : X) := (y x, C x)
  let m : MeasurableSpace (Ω × Fin k) := G.prod inferInstance
  have hm : m.comap pair = withObservation (G.comap y) C := by
    exact MeasurableSpace.comap_prodMk y C
  obtain ⟨dec, hdec, hd⟩ :=
    @Measurable.exists_eq_measurable_comp X (Ω × Fin k) ℝ m pair f₀ _ _ _ (hm.symm ▸ hf₀)
  refine ⟨fun v a => dec (a, v), fun v => hdec.comp measurable_prodMk_right, ?_⟩
  filter_upwards [heq] with x hx
  exact hx.trans (congrFun hd x)

set_option maxHeartbeats 800000 in
theorem sampling : C2SamplingSpecs.samplingStatement := by
  classical
  intro Ω X mΩ mX A N B P s C₁ F hF hPs hs hpr ν hν y hy D w hw k C hC f hf hfBound K' hK
  let : NeZero s.val := ⟨s.ne_zero⟩
  let : NeZero (N.val * P.val) := ⟨Nat.mul_ne_zero N.ne_zero P.ne_zero⟩
  choose dec hdec hEq using fun i => decoder_version ν (background A N s) y C (f i) (hf i)
  have hEqAll := ae_all_iff.mpr hEq
  have hBound : ∀ᵐ x ∂ν, ∀ i, offset A s i (y x) < N.val * P.val →
      |dec i (C x) (y x)| ≤ 2 := by
    filter_upwards [hfBound, hEqAll] with x hx he i hi
    rw [← he i]
    exact hx i hi
  have h := WeightedSampling.sampling B P s C₁ F hF hPs hs hpr ν y hy D w hw C hC dec
    (fun i v => (hdec i v).eventuallyMeasurable) hBound K' hK
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards [hEqAll] with x he
  apply congrArg abs
  simp only [he]
  exact rowAverage_hits A N P s (y x) F fun j i b =>
    BCodingDataSpecs.blockWeightValue B (A.z (y x) + (j.val : ProfiniteInt)) *
      (w i (y x) b - 1) * dec i (C x) (y x)

set_option maxHeartbeats 800000 in
theorem pairedSampling : pairedSamplingStatement := by
  classical
  intro Ω X mΩ mX A N B O P s C₁ F hF hPs hs hpr ν hν y₁ y₂ hy₁ hy₂ hshare D w hw
  let : NeZero s.val := ⟨s.ne_zero⟩
  let : NeZero (N.val * P.val) := ⟨Nat.mul_ne_zero N.ne_zero P.ne_zero⟩
  have h := WeightedSampling.pairedSampling B O P s C₁ F hF hPs hs hpr
    ν y₁ y₂ hy₁ hy₂ hshare D w hw
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  apply congrArg abs
  exact rowAverage_hits A N P s (y₁ x) F fun j i b =>
    BCodingDataSpecs.blockWeightValue B (A.z (y₁ x) + (j.val : ProfiniteInt)) *
      (w i (y₁ x) b - 1) * |rowWord B O P s (y₁ x) j - rowWord B O P s (y₂ x) j|

end
end ArithmeticShiftLaws.C2Sampling
