import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLevelSequence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limitdefs

noncomputable section

namespace YeChenII

@[inherit_doc HiLevelSequenceSpec.LevelHistory]
abbrev LevelHistory {d : ℕ} (f : Rat d) := HiLevelSequenceSpec.LevelHistory f

abbrev LevelHistory.level {d : ℕ} {f : Rat d} (h : LevelHistory f) :=
  HiLevelSequenceSpec.LevelHistory.level h

abbrev LevelHistory.mark {d : ℕ} {f : Rat d} (h : LevelHistory f) :=
  HiLevelSequenceSpec.LevelHistory.mark h

abbrev LevelHistory.radius {d : ℕ} {f : Rat d} (h : LevelHistory f) :=
  HiLevelSequenceSpec.LevelHistory.radius h

abbrev LevelHistory.width {d : ℕ} {f : Rat d} (h : LevelHistory f) :=
  HiLevelSequenceSpec.LevelHistory.width h

@[inherit_doc HiLevelSequenceSpec.LevelHistorySequence]
abbrev LevelHistorySequence {d : ℕ} (f : Rat d) (u : FreeUltrafilter) :=
  HiLevelSequenceSpec.LevelHistorySequence f u

@[inherit_doc HiLevelSequenceSpec.HasFiniteCutoffRadiusBounds]
abbrev HasFiniteCutoffRadiusBounds := @HiLevelSequenceSpec.HasFiniteCutoffRadiusBounds

@[inherit_doc HiLevelSequenceSpec.HasTransferCutoffs]
abbrev HasTransferCutoffs := @HiLevelSequenceSpec.HasTransferCutoffs

theorem LevelHistory.level_eq_preimage : HiLevelSequenceSpec.LevelHistory_level_eq_preimage_type := by
  intro d f h i
  ext z
  change (f.val^[h.base + i]) z ∉ h.seed ↔
    (f.val^[h.base + 0]) ((f.val^[i]) z) ∉ h.seed
  rw [Function.iterate_add_apply, Nat.add_zero]

theorem LevelHistory.mark_mem_level : HiLevelSequenceSpec.LevelHistory_mark_mem_level_type := by
  intro d f h i
  change (f.val^[h.base + i.val]) ((f.val^[h.length - i.val]) h.source) ∉ h.seed
  rw [← Function.iterate_add_apply]
  have hi : i.val ≤ h.length := Nat.le_of_lt_succ i.isLt
  rw [Nat.add_assoc, Nat.add_sub_of_le hi]
  have hs := h.source_mem_level
  change (f.val^[h.base + h.length]) h.source ∉ h.seed at hs
  exact hs

theorem LevelHistory.mark_step : HiLevelSequenceSpec.LevelHistory_mark_step_type := by
  intro d f h i
  change (f.val^[1]) ((f.val^[h.length - (i.val + 1)]) h.source) =
    (f.val^[h.length - i.val]) h.source
  rw [← Function.iterate_add_apply]
  have hi := i.isLt
  have he : 1 + (h.length - (i.val + 1)) = h.length - i.val := by omega
  rw [he]

private theorem level_antitone {d : ℕ} {f : Rat d} (h : LevelHistory f) :
    Antitone h.level := by
  have image_seed : f.val '' h.seed = h.seed := by
    simpa only [RatdefsSpec.ratIterate, Function.iterate_one] using h.admissible.2.2.2.2.1
  have forward : Set.MapsTo f.val h.seed h.seed := by
    intro z hz
    rw [← image_seed]
    exact ⟨z, hz, rfl⟩
  intro i j hij z hz
  change (f.val^[h.base + j]) z ∉ h.seed at hz
  change (f.val^[h.base + i]) z ∉ h.seed
  intro hx
  apply hz
  have he : h.base + j = (j - i) + (h.base + i) := by omega
  rw [he, Function.iterate_add_apply]
  exact forward.iterate (j - i) hx

theorem LevelHistorySequence.history_system :
    HiLevelSequenceSpec.LevelHistorySequence_history_system_type := by
  intro d f u data n
  let h := data.history n
  have range_subset : Set.range h.level ⊆
      Set.range (fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (data.history p.1).seed p.2) := by
    rintro U ⟨i, rfl⟩
    exact ⟨(n, h.base + i), rfl⟩
  rcases data.uniform_thickness with ⟨⟨σ, hσ, htriple⟩, l, r, hl, hr, hbounds⟩
  exact ⟨level_antitone h, LevelHistory.level_eq_preimage h,
    ⟨⟨σ, hσ, fun U hU => htriple U (range_subset hU)⟩,
      l, r, hl, hr, fun U hU => hbounds U (range_subset hU)⟩⟩

end YeChenII
