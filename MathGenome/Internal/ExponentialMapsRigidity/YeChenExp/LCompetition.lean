import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCompetition
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRowData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulusDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepthDef

/-! Finite competition families and selection by return end time. -/

noncomputable section

open Set
open scoped Function

namespace YeChenExp

abbrev CompetitionFamily := @Specs.YeChenExp.LCompetition.CompetitionFamily
abbrev competitionBall := @Specs.YeChenExp.LCompetition.competitionBall
abbrev competitionMaxTime := @Specs.YeChenExp.LCompetition.competitionMaxTime
abbrev competitionMinScale := @Specs.YeChenExp.LCompetition.competitionMinScale
abbrev competitionSource := @Specs.YeChenExp.LCompetition.competitionSource
abbrev competitionChart := @Specs.YeChenExp.LCompetition.competitionChart
abbrev competitionReturns := @Specs.YeChenExp.LCompetition.competitionReturns
abbrev competitionLengths := @Specs.YeChenExp.LCompetition.competitionLengths
abbrev competitionInverse := @Specs.YeChenExp.LCompetition.competitionInverse
abbrev competitionHeight := @Specs.YeChenExp.LCompetition.competitionHeight
abbrev competitionAnnulus := @Specs.YeChenExp.LCompetition.competitionAnnulus
abbrev competitionCylinder := @Specs.YeChenExp.LCompetition.competitionCylinder
abbrev competitionBoundary := @Specs.YeChenExp.LCompetition.competitionBoundary
abbrev competitionDisk := @Specs.YeChenExp.LCompetition.competitionDisk
abbrev competitionCenter := @Specs.YeChenExp.LCompetition.competitionCenter
abbrev competitionCoordinate := @Specs.YeChenExp.LCompetition.competitionCoordinate
abbrev competitionDepth := @Specs.YeChenExp.LCompetition.competitionDepth
abbrev competitionEntryKey := @Specs.YeChenExp.LCompetition.competitionEntryKey
abbrev IsCompetitionEntry := @Specs.YeChenExp.LCompetition.IsCompetitionEntry
abbrev selectCompetitionEntry := @Specs.YeChenExp.LCompetition.selectCompetitionEntry
abbrev competitionLabel := @Specs.YeChenExp.LCompetition.competitionLabel

private theorem competitionEntryKey_injective {M : ℕ} (T : Fin M → ℕ) :
    Function.Injective (competitionEntryKey T) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ heq
  have hIndex : i = j := congrArg (fun e => (ofLex e).2) heq
  subst j
  have hTime : k + T i = l + T i := congrArg (fun e => (ofLex e).1) heq
  rw [Nat.add_right_cancel hTime]

private theorem isCompetitionEntry_exists {M : ℕ} {f : ℂ → ℂ} {D : Fin M → Set ℂ}
    {T : Fin M → ℕ} {x : ℂ} (h : ∃ (k : ℕ) (i : Fin M), (f^[k]) x ∈ D i) :
    ∃ label, IsCompetitionEntry f D T x label := by
  let A : Set (ℕ × Fin M) := {label | (f^[label.1]) x ∈ D label.2}
  have hA : A.Nonempty := by
    obtain ⟨k, i, hk⟩ := h
    exact ⟨(k, i), hk⟩
  have hw : WellFounded (fun label other => competitionEntryKey T label <
      competitionEntryKey T other) :=
    InvImage.wf (competitionEntryKey T) wellFounded_lt
  obtain ⟨label, hl, hmin⟩ := hw.has_min A hA
  exact ⟨label, hl, fun other ho => le_of_not_gt (hmin other ho)⟩

theorem selectCompetitionEntry_eq_some :
    Specs.YeChenExp.LCompetition.selectCompetitionEntry_eq_some_type := by
  classical
  intro M f D T x label
  change selectCompetitionEntry f D T x = some label ↔ IsCompetitionEntry f D T x label
  unfold selectCompetitionEntry Specs.YeChenExp.LCompetition.selectCompetitionEntry
  split
  next hex =>
    have hChosen := Classical.choose_spec hex
    constructor
    · intro h
      cases h
      exact hChosen
    · intro hl
      have heq := le_antisymm (hChosen.2 _ hl.1) (hl.2 _ hChosen.1)
      exact congrArg some (competitionEntryKey_injective T heq)
  next hex =>
    constructor
    · intro heq
      cases heq
    · intro hl
      exact (hex ⟨label, hl⟩).elim

theorem selectCompetitionEntry_eq_none :
    Specs.YeChenExp.LCompetition.selectCompetitionEntry_eq_none_type := by
  classical
  intro M f D T x
  change selectCompetitionEntry f D T x = none ↔ ¬ ∃ (k : ℕ) (i : Fin M), (f^[k]) x ∈ D i
  unfold selectCompetitionEntry Specs.YeChenExp.LCompetition.selectCompetitionEntry
  split
  next hex =>
    obtain ⟨⟨k, i⟩, hk, _⟩ := hex
    constructor
    · intro heq
      cases heq
    · intro h
      exact (h ⟨k, i, hk⟩).elim
  next hex =>
    exact ⟨fun _ h => hex (isCompetitionEntry_exists (T := T) h), fun _ => rfl⟩

end YeChenExp
