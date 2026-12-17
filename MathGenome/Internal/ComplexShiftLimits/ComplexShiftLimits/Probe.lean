import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Probe

open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section

abbrev phaseHarmonic := ProbeSpec.phaseHarmonic
abbrev IsProbeTest := ProbeSpec.IsProbeTest
abbrev probeScore := ProbeSpec.probeScore
abbrev harmonicProbe := ProbeSpec.harmonicProbe

private theorem norm_phaseHarmonic_le_one (b : ℤ) (z : ℂ) :
    ‖phaseHarmonic b z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [phaseHarmonic, ProbeSpec.phaseHarmonic, hz]
  · simp only [phaseHarmonic, ProbeSpec.phaseHarmonic, hz, ite_false]
    rw [Complex.norm_zpow, norm_div]
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz), one_zpow]

private theorem probeScore_le_one {b : ℤ} {f : ShiftSpec.Positive → ℂ}
    {J N : ShiftSpec.Positive} {t : ℝ} {ψ : ℕ → ℂ} (h : IsProbeTest J N t ψ) :
    probeScore b f N t ψ ≤ 1 := by
  unfold probeScore ProbeSpec.probeScore
  rw [norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_one₀ (by exact_mod_cast N.pos)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range (N : ℕ), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (norm_phaseHarmonic_le_one b (f k.succPNat))).trans (h.2.2 (k + 1))
    _ = ((N : ℕ) : ℝ) := by simp

private theorem probeScores_nonempty (b : ℤ) (J N : ShiftSpec.Positive)
    (f : ShiftSpec.Positive → ℂ) :
    {x | ∃ t ψ, IsProbeTest J N t ψ ∧ x = probeScore b f N t ψ}.Nonempty := by
  refine ⟨_, 0, fun _ => 0, ⟨?_, fun _ => rfl, ?_⟩, rfl⟩
  · simpa only [abs_zero] using (pow_nonneg (Nat.cast_nonneg (N : ℕ)) (J : ℕ))
  · simp

theorem harmonicProbeLeOne : ProbeSpec.harmonicProbeLeOneStatement := by
  intro b J f N
  unfold ProbeSpec.harmonicProbe
  refine csSup_le (probeScores_nonempty b J N f) ?_
  rintro x ⟨t, ψ, ht, rfl⟩
  exact probeScore_le_one ht

theorem harmonicProbeMonotone : ProbeSpec.harmonicProbeMonotoneStatement := by
  intro b f N J K hJK
  have hJK' : (J : ℕ) ≤ (K : ℕ) := hJK
  have hN : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  unfold ProbeSpec.harmonicProbe
  refine csSup_le_csSup ⟨1, ?_⟩ (probeScores_nonempty b J N f) ?_
  · rintro x ⟨t, ψ, ht, rfl⟩
    exact probeScore_le_one ht
  · rintro x ⟨t, ψ, ⟨ht, hψ, hnorm⟩, rfl⟩
    refine ⟨t, ψ, ⟨ht.trans (pow_le_pow_right₀ hN hJK'), ?_, hnorm⟩, rfl⟩
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hJK'
    rw [hk, Nat.mul_comm]
    exact hψ.nat_mul k

end
end ComplexShiftLimits
