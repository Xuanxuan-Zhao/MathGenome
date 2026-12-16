import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Positions
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PositionalMixing
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CongruenceExpansion
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TranslatedWindows

open Filter Set
open scoped Topology

namespace ShiftLimits.Analytic.Positions

theorem bandlimitedMajorant : PositionsSpec.bandlimitedMajorant :=
  LocalUniformity.PositionalSquare.bandlimitedMajorant

theorem positionalMeanSquare : PositionsSpec.positionalMeanSquare :=
  LocalUniformity.PositionalSquare.positionalMeanSquare

private theorem companionKappa (N T : ℝ) :
    LocalUniformity.GramSpec.kappa OrdinaryV89.delta0 N T = PositionsSpec.kappa N T := by
  rw [LocalUniformity.GramSpec.kappa, OrdinaryV89.width_rho]
  rfl

theorem positionalMixing : PositionsSpec.positionalMixing :=
  OrdinaryV89.PositionalMixing.positional_mixing

private theorem mem_endpointBand {T : ℝ} {left right : Bool} {p : ℕ} :
    p ∈ LocalUniformity.GramSpec.primeBand T left right ↔
      p.Prime ∧ (if left then T ≤ (p : ℝ) else T < (p : ℝ)) ∧
        (if right then (p : ℝ) ≤ 2 * T else (p : ℝ) < 2 * T) := by
  rw [LocalUniformity.GramSpec.primeBand, Finset.mem_filter, LocalUniformity.mem_primesUpTo]
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.le⟩, h.2⟩⟩
  · exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2⟩⟩

private theorem halfOpenBand_eq (T : ℝ) :
    LocalUniformity.PositionalMixingSpec.primeBand T =
      LocalUniformity.GramSpec.primeBand T true false := by
  ext p
  rw [LocalUniformity.PositionalMixingSpec.primeBand, Finset.mem_filter,
    LocalUniformity.mem_primesUpTo, mem_endpointBand]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.le⟩, h.2⟩⟩

private theorem leftEndpoint_irrelevant {T : ℝ}
    (noPrime : ∀ p : ℕ, p.Prime → (p : ℝ) ≠ T) (left right : Bool) :
    LocalUniformity.GramSpec.primeBand T left right =
      LocalUniformity.GramSpec.primeBand T true right := by
  cases left
  · ext p
    simp only [mem_endpointBand, Bool.false_eq_true, ite_false, ite_true]
    refine and_congr_right fun hp => and_congr_left' ?_
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (noPrime p hp).symm⟩
  · rfl

private theorem rightEndpoint_irrelevant {T : ℝ}
    (noPrime : ∀ p : ℕ, p.Prime → (p : ℝ) ≠ 2 * T) (left right : Bool) :
    LocalUniformity.GramSpec.primeBand T left right =
      LocalUniformity.GramSpec.primeBand T left false := by
  cases right
  · rfl
  · ext p
    simp only [mem_endpointBand, Bool.false_eq_true, ite_false, ite_true]
    refine and_congr_right fun hp => and_congr_right fun _ => ?_
    exact ⟨fun h => lt_of_le_of_ne h (noPrime p hp), le_of_lt⟩

/-- The two endpoints cannot both be prime, so the endpoint choices
always give one of the two half-open bands. -/
private theorem primeBand_endpoint_cases (T : ℝ) (left right : Bool) :
    LocalUniformity.GramSpec.primeBand T left right =
      LocalUniformity.GramSpec.primeBand T true false ∨
    LocalUniformity.GramSpec.primeBand T left right =
      LocalUniformity.GramSpec.primeBand T false true := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ (p : ℝ) = T
  · obtain ⟨p, hp, rfl⟩ := h
    have hright (q : ℕ) (hq : q.Prime) : (q : ℝ) ≠ 2 * (p : ℝ) := by
      intro heq
      have heq' : q = 2 * p := by exact_mod_cast heq
      rw [heq', Nat.prime_mul_iff] at hq
      exact hq.elim (fun h => hp.ne_one h.2) (fun h => by omega)
    rw [rightEndpoint_irrelevant hright left right]
    cases left
    · exact Or.inr (rightEndpoint_irrelevant hright false true).symm
    · exact Or.inl rfl
  · have hleft (p : ℕ) (hp : p.Prime) : (p : ℝ) ≠ T :=
      fun heq => h ⟨p, hp, heq⟩
    rw [leftEndpoint_irrelevant hleft left right]
    cases right
    · exact Or.inl rfl
    · exact Or.inr (leftEndpoint_irrelevant hleft false true).symm

/-- A sufficiently small move to the right changes the half-open band from
including the left endpoint to including the right endpoint. -/
private theorem endpointBand_eventually {T : ℝ} (hT : 1 ≤ T) :
    ∀ᶠ U in 𝓝[>] T, LocalUniformity.PositionalMixingSpec.primeBand U =
      LocalUniformity.GramSpec.primeBand T false true := by
  let upper : ℝ := min (⌊T⌋₊ + 1) ((⌊2 * T⌋₊ + 1) / 2)
  have hupper : T < upper := lt_min (Nat.lt_floor_add_one T)
    ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
      simpa only [mul_comm T] using Nat.lt_floor_add_one (2 * T)))
  filter_upwards [Ioo_mem_nhdsGT hupper] with U hU
  have hU₁ : U < (⌊T⌋₊ : ℝ) + 1 := hU.2.trans_le (min_le_left ..)
  have hU₂ : 2 * U < (⌊2 * T⌋₊ : ℝ) + 1 := by
    have h : U < ((⌊2 * T⌋₊ : ℝ) + 1) / 2 := hU.2.trans_le (min_le_right ..)
    linarith
  rw [halfOpenBand_eq]
  ext p
  simp only [mem_endpointBand, ite_true, Bool.false_eq_true, ite_false]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine ⟨fun hp => hU.1.trans_le hp, fun hp => ?_⟩
    have hfloor : ⌊T⌋₊ < p := (Nat.floor_lt (by linarith)).mpr hp
    have hcast : (⌊T⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hfloor
    exact hU₁.le.trans hcast
  · refine ⟨fun hp => ?_, fun hp => hp.trans_lt (by linarith [hU.1])⟩
    by_contra! h
    have hfloor : ⌊2 * T⌋₊ < p := (Nat.floor_lt (by linarith)).mpr h
    have hcast : (⌊2 * T⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hfloor
    exact (hp.trans hU₂).not_ge hcast

private theorem closeQuadruples_subset {ι : Type*} (A B : Finset ι) (x : ι → ℝ)
    {T U C₀ : ℝ} (hTU : T ≤ U) (hC₀ : 0 ≤ C₀) (left right : Bool)
    (hband : LocalUniformity.PositionalMixingSpec.primeBand U =
      LocalUniformity.GramSpec.primeBand T left right) :
    PositionsSpec.closeQuadruples A B x T C₀ left right ⊆
      LocalUniformity.PositionalMixingSpec.closeQuadruples A B x U C₀ := by
  classical
  intro z hz
  simp only [PositionsSpec.closeQuadruples, Finset.mem_filter] at hz
  simp only [LocalUniformity.PositionalMixingSpec.closeQuadruples, hband, Finset.mem_filter]
  exact ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_left hTU hC₀)⟩

theorem positionalMixingEndpoints : PositionsSpec.positionalMixingEndpoints := by
  intro a b C₀ ha hab hC₀
  obtain ⟨C, hC, estimate⟩ := positionalMixing a b C₀ ha hab hC₀
  refine ⟨C, hC, ?_⟩
  intro ι L A B x N T hN hT hA hB hx hsep left right
  dsimp only
  have estimateAt (U : ℝ) (hTU : T ≤ U)
      (hband : LocalUniformity.PositionalMixingSpec.primeBand U =
        LocalUniformity.GramSpec.primeBand T left right) :
      ((PositionsSpec.closeQuadruples A B x T C₀ left right).card : ℝ) ≤
        C * ((LocalUniformity.GramSpec.primeBand T left right).card : ℝ) ^ 2 *
          ((A.card : ℝ) * B.card / N +
            PositionsSpec.kappa N U ^ 2 * Real.sqrt ((A.card : ℝ) * B.card)) := by
    have h := estimate L A B x N U hN (hT.trans hTU) hA hB hx hsep
    dsimp only at h
    rw [hband] at h
    refine le_trans ?_ h
    exact_mod_cast Finset.card_le_card (closeQuadruples_subset A B x hTU hC₀ left right hband)
  rcases primeBand_endpoint_cases T left right with h | h
  · exact estimateAt T le_rfl ((halfOpenBand_eq T).trans h.symm)
  · have hk : ContinuousAt (PositionsSpec.kappa N) T := by
      unfold PositionsSpec.kappa
      have hpos : 0 < T := by linarith
      have hlin : ContinuousAt (fun U : ℝ => 2 * U) T :=
        continuousAt_const.mul continuousAt_id
      have hlog : ContinuousAt (fun U : ℝ => Real.log (2 * U)) T :=
        hlin.log (mul_ne_zero (by norm_num) hpos.ne')
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne'))).add
        ((Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).mul (hlog.pow 2))
    have hlim : ContinuousAt (fun U : ℝ =>
        C * ((LocalUniformity.GramSpec.primeBand T left right).card : ℝ) ^ 2 *
          ((A.card : ℝ) * B.card / N +
            PositionsSpec.kappa N U ^ 2 * Real.sqrt ((A.card : ℝ) * B.card))) T := by
      fun_prop
    apply ge_of_tendsto (hlim.continuousWithinAt (s := Ioi T))
    filter_upwards [endpointBand_eventually hT, self_mem_nhdsWithin (s := Ioi T)] with U hu hTU
    exact estimateAt U (le_of_lt hTU) (hu.trans h.symm)

theorem congruenceExpansion : PositionsSpec.congruenceExpansion := by
  intro A₁ B a b C₀ hA₁ hB ha hab hC₀ m hm
  obtain ⟨C, hC, estimate⟩ :=
    OrdinaryV89.CongruenceExpansion.congruence_expansion A₁ B a b C₀ hA₁ hB ha hab hC₀ m hm
  refine ⟨C, hC, fun T D n k x label hdata hD hκ => ?_⟩
  exact estimate T D n k x label
    (hdata.mono fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩) hD
    (by simpa only [companionKappa] using hκ)

theorem translatedWindows : PositionsSpec.translatedWindows := by
  simpa only [PositionsSpec.translatedWindows,
    OrdinaryV89.TranslatedWindowsSpec.translatedWindowsStatement, companionKappa]
    using OrdinaryV89.TranslatedWindows.translated_windows

theorem smallGaps : PositionsSpec.smallGaps := by
  simpa only [PositionsSpec.smallGaps, OrdinaryV89.TranslatedWindowsSpec.smallGapsStatement,
    companionKappa] using OrdinaryV89.TranslatedWindows.small_gaps

end ShiftLimits.Analytic.Positions
