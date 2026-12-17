import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.E1Dyadic
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.NilsequenceBias
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalInverse
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules

open Filter LocalUniformity

namespace ArithmeticShiftLaws.E1Dyadic

/-- Apply the NT-LU inverse estimate on the extraction supplied by the fixed
nilsequence criterion, retaining that test when passing to a tail. -/
theorem subsequence : E1DyadicSpec.subsequenceStatement := by
  classical
  intro s hs f X H hX hH hwindow hfail
  obtain ⟨k, hk, N, M, d, B, F, hF, η, hη, ι, hι, hbias⟩ :=
    ComplexShiftLimits.Companion.NilsequenceBias.subsequence s hs f X H hX hH hwindow hfail
  obtain ⟨X₀, H₀, Q, D, C, _, _, _, hQ, hD, hC, _, hinverse⟩ :=
    OrdinaryV89.LocalInverse.originalTwist B F hF η hη
  have htwists : ∀ᶠ j in atTop, ∃ (χ : ModelCharacter) (τ : ℝ),
      χ.character.conductor ≤ Q ∧
      |τ| ≤ C * (X (ι j) / H (ι j)) ^ s ∧
      CharacterPhaseSpec.primeDistanceAt (X (ι j)) (fun n => f (ι j) n)
        (fun n => (CharacterPhaseSpec.characterStar χ.character *
          CharacterPhaseSpec.twist τ) n) ≤ 4 * D := by
    filter_upwards [(hX.comp hι.tendsto_atTop).eventually_ge_atTop X₀,
      (hH.comp hι.tendsto_atTop).eventually_ge_atTop H₀] with j hjX hjH
    obtain ⟨hscale, hlarge⟩ := hbias j
    obtain ⟨hmul, hbound, _⟩ := ShiftLimits.Phase.arithmeticSequence_properties (f (ι j))
    obtain ⟨χ, τ, hχ, hdist, hτ, _, _⟩ :=
      hinverse (X (ι j)) (H (ι j)) (f (ι j)).toArithmeticSequence
        hjX hjH hscale.2 hbound (fun m n hm hn _ => hmul.2 m n hm hn)
        (by simpa only [mul_assoc] using hlarge)
    have hratio : 1 ≤ X (ι j) / H (ι j) :=
      (le_div_iff₀ hscale.1).2 (by simpa only [one_mul] using hscale.2)
    have hk' : k + 1 ≤ s := by omega
    refine ⟨χ, τ, hχ, hτ.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hratio hk') hC.le), ?_⟩
    -- The distance comparison includes the primes at which completion changes the character.
    have hfloor : (Nat.floor (X (ι j)) : ℝ) ≤ X (ι j) :=
      Nat.floor_le (hscale.1.trans_le hscale.2).le
    exact (ShiftLimits.Phase.delta_le_pretentiousDistanceSq
      (Nat.floor (X (ι j))) (f (ι j)) χ τ (X (ι j)) hfloor).trans
        (mul_le_mul_of_nonneg_left hdist (by norm_num))
  obtain ⟨σ, hσ, hall⟩ := extraction_of_frequently_atTop htwists.frequently
  choose χ τ hχ using hall
  refine ⟨k, hk, N, M, d, B, F, hF, η, hη, ι ∘ σ, hι.comp hσ, Q, C, 4 * D, hQ, hC,
    by positivity, χ, τ, fun j => ?_⟩
  exact ⟨(hbias (σ j)).1, (hbias (σ j)).2, hχ j⟩

end ArithmeticShiftLaws.E1Dyadic
