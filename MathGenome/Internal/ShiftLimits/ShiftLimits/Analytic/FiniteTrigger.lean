import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.FiniteTrigger
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTrigger

namespace ShiftLimits.Analytic.FiniteTrigger

open OrdinaryV89
open OrdinaryV89.SexticDyadicWeights.Spec (scale weight twist StarredIdeal)
open LocalUniformity.Eisenstein

/-- The coefficient estimate follows from the normalized truncations
`P = [A_ψ]_{≤2N}/A_ψ(0)` and `Q = A_ψ(0)[C[U]_{<N}]_{≤2N}` used in
the upstream polynomial test. -/
theorem largeInverseCoefficient : Spec.largeInverseCoefficientStatement := by
  obtain ⟨m₀, hm₀, hwindow⟩ := SexticLargeInverseCoefficient.largeInverseCoefficient
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm q _ ψ v hψ hv hheight hlarge
  obtain ⟨N₀, hN₀⟩ := hwindow m hm ψ v hψ hv hheight hlarge
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨k, hk, hk', hcoeff⟩ := hN₀ N hN
  exact ⟨k, hk, hk', by simpa only [SexticInverseSeriesSpec.mobiusSeries,
    PowerSeries.coeff_mk] using hcoeff⟩

/-- The dyadic partition extracts a weight at a retained scale, with
the norm of the discarded tails smaller than the forced coefficient. -/
theorem weightedIdealSum : Spec.weightedIdealSumStatement := by
  obtain ⟨C, hC, m₀, hm₀, hextract⟩ := SexticTrigger.trigger
  refine ⟨C, hC, m₀, hm₀, ?_⟩
  intro m hm q _ ψ v hψ hv hheight hlarge
  obtain ⟨N₀, hN₀⟩ := hextract m hm ψ v hψ hv hheight hlarge
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨k, l, _, _, _, hlo, hhi, hsmooth, hsupp, hderiv, hsum⟩ := hN₀ N hN
  have hD : 0 < scale l := (Real.exp_pos _).trans_le hlo
  have hfinite := (ZCount.ideals_up_to_finite (2 * scale l)).preimage
    (f := fun I : StarredIdeal ψ => I.val) Subtype.val_injective.injOn
  have hsum_support : (Function.support (fun I : StarredIdeal ψ =>
      twist ψ v I * (weight (scale l) k ((idealNorm I.val : ℝ) / scale l) : ℂ))).Finite := by
    apply hfinite.subset
    intro I hI
    have hw : (idealNorm I.val : ℝ) / scale l ∈ Function.support (weight (scale l) k) := by
      intro hz
      exact hI (by simp [hz])
    exact (div_le_iff₀ hD).mp (hsupp hw).2
  exact ⟨l, weight (scale l) k, hlo, hhi, hsmooth,
    closure_minimal hsupp isClosed_Icc, hderiv, hsum_support, hsum⟩

end ShiftLimits.Analytic.FiniteTrigger
