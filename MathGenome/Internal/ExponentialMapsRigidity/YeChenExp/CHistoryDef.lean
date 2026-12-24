import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHistoryDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace YeChenExp

open Function
open Specs.YeChenExp

abbrev CoherentInverseBranches := CHistoryDef.CoherentInverseBranches
abbrev IsAffineInverseHistory := CHistoryDef.IsAffineInverseHistory
abbrev historyMark := CHistoryDef.historyMark

noncomputable def normalizedBranch : CHistoryDef.normalizedBranch_type :=
  CHistoryDef.normalizedBranch

noncomputable def conjugatedMap : CHistoryDef.conjugatedMap_type :=
  CHistoryDef.conjugatedMap

abbrev IsNormalizedInverseHistory := CHistoryDef.IsNormalizedInverseHistory

noncomputable abbrev shortIntervalCluster := CHistoryDef.shortIntervalCluster
noncomputable abbrev shortIntervalMultiplicity := CHistoryDef.shortIntervalMultiplicity

private theorem differentiable_affineEquiv (τ : ℂ ≃ᵃ[ℂ] ℂ) : Differentiable ℂ τ :=
  (AffineEquiv.toContinuousAffineEquiv τ).toContinuousAffineMap.differentiable

theorem affineInverseHistory_normalize
    (F : ℂ → ℂ) (τ : ℂ ≃ᵃ[ℂ] ℂ) (r : ℝ) (L : ℕ) (h : ℕ → ℂ → ℂ)
    (hh : IsAffineInverseHistory F τ r L h) :
    IsNormalizedInverseHistory (conjugatedMap τ F) 0 r L (normalizedBranch τ h) := by
  obtain ⟨hF, ⟨z, w, hzw⟩, hr, ⟨huniv, hcoh⟩, hzero⟩ := hh
  have hτ := differentiable_affineEquiv τ
  have hτinv := differentiable_affineEquiv τ.symm
  have hconj : Semiconj (⇑τ.symm) F (conjugatedMap τ F) := by
    intro x
    simp [conjugatedMap, CHistoryDef.conjugatedMap]
  refine ⟨hτinv.comp (hF.comp hτ), ?_, hr, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨τ.symm z, τ.symm w, ?_⟩
    simpa [conjugatedMap, CHistoryDef.conjugatedMap] using
      (τ.symm.injective.ne hzw)
  · intro j hj
    obtain ⟨⟨hopen, hdiff⟩, hinj⟩ := huniv j hj
    refine ⟨⟨hopen, ?_⟩, τ.symm.injective.comp_injOn hinj⟩
    intro x hx
    exact (hτinv (h j x)).comp x (hdiff x hx)
  · intro j hj k hk x hx
    change (conjugatedMap τ F)^[j - k] (τ.symm (h j x)) = τ.symm (h k x)
    rw [← hconj.iterate_right (j - k) (h j x)]
    exact congrArg (⇑τ.symm) (hcoh j hj k hk hx)
  · intro x hx
    change τ.symm (h 0 x) = x
    rw [hzero hx, τ.symm_apply_apply]

theorem shortIntervalMultiplicity_isGreatest
    (η : ℝ) (A : ℕ) (S : Finset ℕ) (y : ℕ → ℂ) (ρ : ℕ → ℝ) :
    IsGreatest {n : ℕ | ∃ (u : ℝ) (z : ℂ) (s : ℝ),
      1 ≤ u ∧ 0 < s ∧ (shortIntervalCluster η A S y ρ u z s).card = n}
      (shortIntervalMultiplicity η A S y ρ) := by
  let counts : Set ℕ := {n : ℕ | ∃ (u : ℝ) (z : ℂ) (s : ℝ),
    1 ≤ u ∧ 0 < s ∧ (shortIntervalCluster η A S y ρ u z s).card = n}
  change IsGreatest counts (sSup counts)
  have hnonempty : counts.Nonempty :=
    ⟨_, 1, 0, 1, le_rfl, zero_lt_one, rfl⟩
  have hbound : BddAbove counts := by
    refine ⟨S.card, ?_⟩
    rintro n ⟨u, z, s, _, _, rfl⟩
    exact Finset.card_filter_le _ _
  exact ⟨Nat.sSup_mem hnonempty hbound, fun _ hn => le_csSup hbound hn⟩

@[simp]
theorem shortIntervalMultiplicity_empty
    (η : ℝ) (A : ℕ) (y : ℕ → ℂ) (ρ : ℕ → ℝ) :
    shortIntervalMultiplicity η A ∅ y ρ = 0 := by
  obtain ⟨u, z, s, _, _, hcard⟩ :=
    (shortIntervalMultiplicity_isGreatest η A ∅ y ρ).1
  simpa [shortIntervalCluster, CHistoryDef.shortIntervalCluster] using hcard.symm

end YeChenExp
