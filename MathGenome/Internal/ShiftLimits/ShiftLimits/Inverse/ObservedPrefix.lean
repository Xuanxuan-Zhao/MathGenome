import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Inverse.ObservedPrefix
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShifts

open Filter MeasureTheory
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

namespace ShiftLimits.ObservedPrefix

open OrdinaryV89
open AffineRecords AffineModelSpec AffineBandSpec AffineLogBridgeSpec
open AffinePredictionSpec CodingModelSpec
open ObservedPrefixSpec

noncomputable section

open private integral_finiteLaw from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions
open private continuous_observable observable_sample from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLogBridge
open private shortNormMean_eq from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShifts

private def normTest {s : ℕ} (v : Factors s) (m : ℕ) : Record s →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨observable v s m,
    continuous_observable v (by have := v.two_le; omega)⟩

private theorem integral_finiteLaw_norm {s : ℕ} (v : Factors s) (m B N : ℕ) :
    ∫ y, normTest v m y ∂finiteLaw v (N : ℝ) (B : ℝ) =
      (∑ n ∈ Finset.Icc 1 (4 * B * N), A s m (v.seq (first v)) n) /
        ((4 * B * N : ℕ) : ℝ) := by
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) v.two_le
  have hcut : (4 : ℝ) * (B : ℝ) * (N : ℝ) = ((4 * B * N : ℕ) : ℝ) := by
    push_cast
    rfl
  change (∫ y, observable v s m y ∂finiteLaw v (N : ℝ) (B : ℝ)) = _
  rw [integral_finiteLaw v _ _ _ (continuous_observable v hs), hcut, Nat.floor_natCast]
  simp only [prefixIndices, LocalUniformity.initialSegment, Nat.floor_natCast, div_eq_inv_mul]
  simp [observable_sample v hs, measureReal_def]

private theorem tendsto_shortNormMean {s : ℕ} {v : Factors s} (M : Model v)
    (N : ℕ → ℕ) (hM : Realizes M (fun l ↦ (N l : ℝ)))
    (m B : ℕ) (hB : AdmissibleB B) :
    Tendsto (fun l ↦ (∑ n ∈ Finset.Icc 1 (4 * B * N l), A s m (v.seq (first v)) n) /
      ((4 * B * N l : ℕ) : ℝ)) atTop (𝓝 (shortNormMean M v.two_le B hB m)) := by
  let t : Cutoff := ⟨(B : ℝ), Nat.cast_pos.mpr (by have := hB.1; omega)⟩
  have h := hM.2 t (normTest v m)
  rw [compactLaw, integral_map measurable_subtype_coe.aemeasurable
    (normTest v m).continuous.measurable.aestronglyMeasurable] at h
  change Tendsto (fun l ↦ ∫ y, normTest v m y ∂finiteLaw v (N l : ℝ) (B : ℝ))
    atTop (𝓝 (M.prefixModel.toPrefixData.expectation t (fun y ↦ observable v s m y.val))) at h
  simp only [integral_finiteLaw_norm] at h
  rw [shortNormMean_eq]
  exact h

theorem prefix_estimate : prefixEstimate := by
  classical
  intro s hs v h N γ hdist hzero hN hNt hγne hγ
  let w : Factors s :=
    { two_le := hs
      seq := fun j ↦ (v j).toArithmeticSequence
      completelyMultiplicative := fun j ↦ (Phase.arithmeticSequence_properties (v j)).1
      unit := fun j ↦ (Phase.arithmeticSequence_properties (v j)).2.2 }
  let d : CorrelationData s :=
    { shifts := h
      distinct := hdist
      first_zero := fun j hj ↦ (congrArg h (Fin.ext hj)).trans hzero
      weight := fun _ ↦ 1
      oneBounded := by simp [OneBounded, LocalUniformity.OneBounded]
      period := 1
      periodic := fun _ _ ↦ rfl }
  -- This realization supplies one subsequence for every cutoff.
  obtain ⟨φ, M, hφ, hM, _⟩ := AffineRealize.realization w N hN hNt
  have hcorr : correlation M d = γ := by
    apply AffineRealize.correlation_eq M d N φ γ hN hφ hM
    simpa [d, w, prefixAverage, prefixIndices, LocalUniformity.initialSegment,
      Phase.mixedShiftAverage, Phase.mean, Phase.zeroExtend] using hγ
  obtain ⟨K₁, K₂, hK₁, hK₂, hband⟩ := AffineBand.band s hs
  obtain ⟨c, hc, hbound, _⟩ := hband M d γ hcorr hγne
  let L (m B : ℕ) : ℝ :=
    if hB : AdmissibleB B then shortNormMean M hs B hB m else 0
  refine ⟨φ, L, c, K₁, K₂, hφ, hc, hK₁, hK₂, ?_⟩
  intro m B hm hB hd
  have hvalid : AdmissibleB B := ⟨hB, hd⟩
  simp only [L, dite_eq_left hvalid]
  exact ⟨tendsto_shortNormMean M (N ∘ φ) hM m B hvalid, hbound B hvalid m hm⟩

end
end ShiftLimits.ObservedPrefix
