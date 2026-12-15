import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSingleRow
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRows
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CompletedSquare
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Reflect
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticSingleRow

open LocalUniformity LocalUniformity.Eisenstein
open CompletedSpec ReflectSpec

open private exists_quotient_with_lower_entry
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Theta

theorem theta_exists : Spec.thetaExists := by
  obtain ⟨π, H, hGeometry, hInvariance, ⟨frame⟩, _⟩ := exists_quotient_with_lower_entry
  exact CompletedSquare.thetaData_of_construction Theta.construction
    ZRecursion.coefficient_support π H hGeometry hInvariance frame

/-- The mask period, reference expansions, and scalar bound are uniform in
the input row, while the scalar itself is chosen before the test and scale. -/
theorem reflection : Spec.reflects SexticRows.T := by
  obtain ⟨h₀, θ, hθ⟩ := theta_exists
  refine ⟨h₀, θ, hθ, ?_⟩
  intro moduli S D
  obtain ⟨L, hL, hSupported, hLevel, hGenerator, hRows⟩ :=
    CompletedSquare.rows_of_masks ZMask.factorization ZMask.mask D h₀ hθ.1
  have hFinite : Finite (Integer ⧸ principal L) :=
    Nat.finite_of_card_ne_zero (ZCount.ideal_norm_pos (ZMaskSpec.elementIdeal L hL)).ne'
  obtain ⟨C, G, B, aF, cF, g₀, t, d, hC, hReduced, hReferences, hTransform⟩ :=
    Reflect.transform h₀ θ hθ D L hL hSupported hLevel hGenerator
  refine ⟨L, hL, hSupported, hLevel, hGenerator, hFinite,
    C, G, B, aF, cF, g₀, t, d, hC, hReduced, hReferences, ?_⟩
  intro ξ f k
  obtain ⟨row, hRow⟩ := hRows ξ f
  let A := row k
  obtain ⟨hk, hf, hξ⟩ := hRow k
  have : Finite (Moving A) := ZMask.moving_primes_finite S _ A.hw
  obtain ⟨scalar, hScalar, hDenominator, hFormula⟩ := hTransform A
  refine ⟨A, hk, hf, hξ, inferInstance, scalar, hScalar, hDenominator, ?_⟩
  intro R V Y
  obtain ⟨hSummable, hEquality⟩ := hFormula R V Y
  refine ⟨hSummable, ?_⟩
  change tValue D ξ k f V Y = _
  change A.k = k at hk
  change A.f = f at hf
  change A.ξ = ξ at hξ
  simpa only [hk, hf, hξ] using hEquality

theorem sharp_estimate : Spec.sharpEstimateStatement := by
  intro R
  obtain ⟨C, hC, hSharp⟩ := ZGamma.sharpEstimate R.lower R.upper R.lower_pos R.lower_le_upper
  refine ⟨C, hC, ?_⟩
  intro V hV
  have hSupport : tsupport V.val ⊆ Set.Icc R.lower R.upper :=
    closure_minimal V.property.2 isClosed_Icc
  have hMellin : GinvSpec.IsMellinTest V.val :=
    ⟨V.property.1, isCompact_Icc.of_isClosed_subset isClosed_closure hSupport,
      fun _ hx => R.lower_pos.trans_le (hSupport hx).1⟩
  have hDerivatives := (SexticRows.testBound_iff_iteratedDeriv V).mp hV
  simpa only [mul_one] using hSharp V.val hMellin hSupport 1 zero_le_one hDerivatives

end OrdinaryV89.SexticSingleRow
