import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DyadicInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.NilsequenceBias
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalInverse
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules

open Filter LocalUniformity

namespace ComplexShiftLimits.Companion.DyadicInverse

theorem subsequence : DyadicInverseSpec.subsequenceStatement := by
  classical
  intro s hs f X H hX hH hwindow hnonvanishing
  obtain ⟨k, hk, N, M, d, B, F, hF, η, hη, ι, hι, hbias⟩ :=
    NilsequenceBias.subsequence s hs f X H hX hH hwindow hnonvanishing
  obtain ⟨X₀, H₀, Q, D, C, c, _, _, hQ, hD, hC, _, hinverse⟩ :=
    OrdinaryV89.LocalInverse.originalTwist B F hF η hη
  have hXι := (hX.comp hι.tendsto_atTop).eventually_ge_atTop X₀
  have hHι := (hH.comp hι.tendsto_atTop).eventually_ge_atTop H₀
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hXι.and hHι)
  let tail (j : ℕ) := ι (J + j)
  have htail : StrictMono tail := hι.comp (strictMono_nat_of_lt_succ fun _ => by omega)
  have htwists (j : ℕ) : ∃ (χ : ResidueSpec.ModelCharacter) (τ : ℝ),
      χ.character.conductor ≤ Q ∧
      |τ| ≤ C * (X (tail j) / H (tail j)) ^ s ∧
      AnalyticDataSpec.primeDistance (X (tail j)) (f (tail j))
        (AnalyticDataSpec.twistPhase χ τ) ≤ 4 * D := by
    obtain ⟨hjX, hjH⟩ := hJ (J + j) (Nat.le_add_right J j)
    obtain ⟨hscale, hlarge⟩ := hbias (J + j)
    obtain ⟨hmul, hbound, _⟩ := ShiftLimits.Phase.arithmeticSequence_properties (f (tail j))
    obtain ⟨χ, τ, hχ, hdist, hτ, _, _⟩ :=
      hinverse (X (tail j)) (H (tail j)) (f (tail j)).toArithmeticSequence
        hjX hjH hscale.2 hbound (fun m n hm hn _ => hmul.2 m n hm hn)
        (by simpa only [mul_assoc] using hlarge)
    have hratio : 1 ≤ X (tail j) / H (tail j) :=
      (le_div_iff₀ hscale.1).2 (by simpa only [one_mul] using hscale.2)
    refine ⟨χ, τ, hχ, hτ.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio (by omega)) hC.le
    · exact (ShiftLimits.Phase.delta_le_pretentiousDistanceSq
        (Nat.floor (X (tail j))) (f (tail j)) χ τ (X (tail j))
        (Nat.floor_le (hscale.1.trans_le hscale.2).le)).trans
          (mul_le_mul_of_nonneg_left hdist (by norm_num))
  choose χ τ hχ using htwists
  exact ⟨tail, htail, Q, C, 4 * D, hQ, hC, by positivity, χ, τ, hχ⟩

end ComplexShiftLimits.Companion.DyadicInverse
