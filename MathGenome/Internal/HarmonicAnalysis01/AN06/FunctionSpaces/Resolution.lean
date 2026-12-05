import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.DyadicPieces
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.Resolution
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.FourierHilbertScale

/-! # Reconstruction by the inhomogeneous dyadic resolution -/

open Filter
open scoped BigOperators Topology

namespace AN06.FunctionSpaces

open AN06.Fourier

variable {d : ℕ}

private theorem sum_dyadicSymbol (χ : DyadicCutoff d) (J : ℕ) (ξ : Euclidean d) :
    (∑ j ∈ Finset.range (J + 1), (dyadicSymbol χ j ξ : ℂ)) =
      (χ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, dyadicSymbol_succ, Complex.ofReal_sub, add_sub_cancel]

/-- The consecutive partial sum from zero through J is the multiplier of the dilated cutoff. -/
theorem sum_dyadicPiece_eq_multiplier (χ : DyadicCutoff d) (J : ℕ)
    (f : Tempered.Distribution d) :
    (∑ j ∈ Finset.range (J + 1), dyadicPiece χ j f) =
      Tempered.multiplier (fun ξ : Euclidean d => (χ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ)) f := by
  have h := TemperedDistribution.fourierMultiplierCLM_sum ℂ
    (s := Finset.range (J + 1)) (fun j _ => dyadicSymbol_temperate χ j)
  have hsymbol : (fun ξ => ∑ j ∈ Finset.range (J + 1), (dyadicSymbol χ j ξ : ℂ)) =
      (fun ξ => (χ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ)) :=
    funext (sum_dyadicSymbol χ J)
  rw [hsymbol] at h
  simpa only [sum_apply, dyadicPiece, Specs.AN06.FunctionSpaces.dyadicPiece,
    Tempered.multiplier, Specs.AN06.Fourier.Tempered.multiplier] using
    congrArg (fun T : Tempered.Distribution d →L[ℂ] Tempered.Distribution d => T f) h.symm

/-- The cutoff tends to the identity on a fixed Schwartz test in the Schwartz topology. -/
theorem dyadicCutoff_schwartz_tendsto (χ : DyadicCutoff d) (ψ : Schwartz d) :
    Tendsto (fun J : ℕ =>
      SchwartzMap.smulLeftCLM ℂ (fun ξ : Euclidean d => (χ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ)) ψ)
      atTop (𝓝 ψ) := by
  have hone (ξ : Euclidean d) (hξ : ‖ξ‖ ≤ 1) : dyadicSymbolSchwartz χ 0 ξ = 1 := by
    rw [dyadicSymbolSchwartz_apply, dyadicSymbol_zero, χ.eq_one ξ hξ, Complex.ofReal_one]
  have h := ExpandedFA.Sobolev.FourierScale.cutoffSchwartz_tendsto
    (dyadicSymbolSchwartz χ 0) ψ hone
  simpa only [Function.comp_def, ExpandedFA.Sobolev.FourierScale.cutoffSchwartz,
    dyadicSymbolSchwartz_apply, dyadicSymbol_zero] using
    h.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))

/-- The dyadic resolution reconstructs every tempered distribution on Schwartz tests. -/
theorem sum_dyadicPiece_tendsto (χ : DyadicCutoff d) (f : Tempered.Distribution d) :
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.range (J + 1), dyadicPiece χ j f) atTop (𝓝 f) := by
  apply Tempered.tendsto_iff.mpr
  intro φ
  simp only [sum_dyadicPiece_eq_multiplier, Tempered.multiplier_apply,
    Tempered.fourierInv_apply, Tempered.multiply_apply, Tempered.fourier_apply]
  have hcont : Continuous (fun ψ : Schwartz d => f (schwartzFourier d ψ)) :=
    f.continuous.comp (schwartzFourier d).continuous
  have h := hcont.continuousAt.tendsto.comp
    (dyadicCutoff_schwartz_tendsto χ ((schwartzFourier d).symm φ))
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h

end AN06.FunctionSpaces
