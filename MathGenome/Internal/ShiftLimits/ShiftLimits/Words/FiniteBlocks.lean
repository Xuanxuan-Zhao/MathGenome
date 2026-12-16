import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.FiniteBlocks
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.GapContinuity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import Mathlib.Data.PNat.Interval
import Mathlib.Order.Filter.Finite

import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.StationaryBlocks
open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits

open FiniteBlocksSpec StationaryBlocksSpec

private theorem tendsto_normalizedGap {α coefficient : ℝ}
    (hα : ArcSpec.IsArcLength α) (hc : 1 < coefficient)
    {rows : ℕ → ProcessSpec.Path Circle} {N : ℕ → ℕ+} {X : ProcessSpec.ProcessLaw Circle}
    (hX : ProcessSpec.IsShiftLimitAlong rows N X) (m : ℕ+) :
    Tendsto (fun j => normalizedGap α coefficient (ProcessSpec.empiricalLaw (rows j) (N j)) m)
      atTop (𝓝 (normalizedGap α coefficient X m)) := by
  let _ : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  have hword : Continuous (ProcessSpec.word (m : ℕ) : ProcessSpec.Path Circle → Fin (m : ℕ) → Circle) :=
    continuous_pi fun i => continuous_apply ((i : ℕ) : ℤ)
  have hlaw : Continuous (ProcessSpec.wordLaw (E := Circle) (m : ℕ)) :=
    ProbabilityMeasure.continuous_map hword
  exact ((continuousGroupingGap α coefficient hα hc).continuousAt.tendsto.comp
    (hlaw.continuousAt.tendsto.comp hX.2)).div_const (m : ℝ)

private theorem normalizedGap_le_iff (α coefficient : ℝ)
    (X : ProcessSpec.ProcessLaw Circle) (m : ℕ+) (ε : ℝ) :
    normalizedGap α coefficient X m ≤ ε ↔
      letI : NeZero (m : ℕ) := ⟨m.ne_zero⟩
      GroupingSpec.groupingGap α coefficient (ProcessSpec.wordLaw (m : ℕ) X) ≤
        ε * (m : ℝ) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast m.pos
  exact div_le_iff₀ hm

/-- Derive the empirical criterion from the stationary criterion and gap limit. -/
theorem finiteBlockCriterion_conditional (criterion : stationaryBlockCriterionStatement)
    (gapLimit : stationaryBlockGapLimitStatement) : finiteBlockCriterionStatement := by
  classical
  intro α coefficient hα hc a
  let g (N m : ℕ+) := normalizedGap α coefficient (ProcessSpec.empiricalLaw (circleRow a) N) m
  suffices
      (∀ X : ProcessSpec.ProcessLaw Circle, IsOrdinaryShiftLimit (circleRow a) X →
        StructureSpec.HasNoiseRepresentation X) ↔
      (∀ ε : ℝ, 0 < ε → ∀ L : ℕ+, ∃ M N₀ : ℕ+, L ≤ M ∧
        ∀ N : ℕ+, N₀ ≤ N → ∃ m : ℕ+, L ≤ m ∧ m ≤ M ∧ g N m ≤ ε) by
    simpa only [g, normalizedGap_le_iff, ProcessSpec.empiricalWordLaw] using this
  constructor
  · intro hS
    -- Choose one bad cutoff for each successively larger interval of lengths.
    by_contra! hbad
    obtain ⟨ε, hε, L, hbad⟩ := hbad
    let bound (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
    have hchoose (j : ℕ) : ∃ N : ℕ+, bound j ≤ N ∧
        ∀ m : ℕ+, L ≤ m → m ≤ max L (bound j) → ε < g N m := by
      obtain ⟨N, hN, hm⟩ := hbad (max L (bound j)) (bound j) (le_max_left _ _)
      exact ⟨N, hN, hm⟩
    choose N hN hfail using hchoose
    have hNtop : Tendsto (fun j => (N j : ℕ)) atTop atTop := by
      refine tendsto_atTop_mono (fun j => ?_) tendsto_id
      exact (Nat.le_succ j).trans ((PNat.coe_le_coe _ _).2 (hN j))
    obtain ⟨φ, X, hφ, hX, hstationary⟩ :=
      exists_shiftLimit_subsequence (fun _ => circleRow a) N hNtop
    have hgap (m : ℕ+) (hm : L ≤ m) : ε ≤ normalizedGap α coefficient X m := by
      apply ge_of_tendsto (tendsto_normalizedGap hα hc hX m)
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (m : ℕ))] with j hj
      have hmb : m ≤ bound (φ j) :=
        (PNat.coe_le_coe _ _).1 (hj.trans (Nat.le_succ _))
      exact (hfail (φ j) m hm (hmb.trans (le_max_right _ _))).le
    obtain ⟨d, hd⟩ := gapLimit α coefficient hα hc X hstationary
    have hdε : ε ≤ d := ge_of_tendsto hd ((eventually_ge_atTop L).mono hgap)
    have hzero := (criterion α coefficient hα hc X hstationary).1 (hS X ⟨N ∘ φ, hX⟩)
    rw [hd.liminf_eq] at hzero
    exact (not_le_of_gt hε) (hzero ▸ hdε)
  · intro htest X hX
    obtain ⟨N, hX⟩ := hX
    have hstationary := stationary_of_isShiftLimitAlong (fun _ => circleRow a) N X hX
    obtain ⟨d, hd⟩ := gapLimit α coefficient hα hc X hstationary
    apply (criterion α coefficient hα hc X hstationary).2
    rw [hd.liminf_eq]
    have hd₀ : 0 ≤ d := by
      apply ge_of_tendsto' hd
      intro m
      let _ : NeZero (m : ℕ) := ⟨m.ne_zero⟩
      exact div_nonneg (groupingGapBounds α coefficient hα hc (wordLaw (m : ℕ) X)).1
        (by positivity)
    refine le_antisymm ?_ hd₀
    by_contra! hdpos
    have hε : 0 < d / 2 := half_pos hdpos
    obtain ⟨L, hL⟩ := eventually_atTop.1 ((tendsto_order.1 hd).1 (d / 2) (half_lt_self hdpos))
    obtain ⟨M, N₀, _, hM⟩ := htest (d / 2) hε L
    have hlarge : ∀ᶠ j in atTop, (N₀ : ℕ) ≤ (N j : ℕ) :=
      hX.1.eventually (eventually_ge_atTop (N₀ : ℕ))
    have hsmall : ∀ᶠ j in atTop, ∃ m : ℕ+, m ∈ Finset.Icc L M ∧ g (N j) m ≤ d / 2 :=
      hlarge.mono fun j hj => by
        obtain ⟨m, hmL, hmM, hm⟩ := hM (N j) ((PNat.coe_le_coe _ _).1 hj)
        exact ⟨m, Finset.mem_Icc.2 ⟨hmL, hmM⟩, hm⟩
    -- Fixed-length convergence applies simultaneously on the finite interval.
    have hbig : ∀ᶠ j in atTop, ∀ m ∈ Finset.Icc L M, d / 2 < g (N j) m := by
      apply (eventually_all_finset (Finset.Icc L M)).2
      intro m hm
      exact (tendsto_order.1 (tendsto_normalizedGap hα hc hX m)).1 (d / 2)
        (hL m (Finset.mem_Icc.1 hm).1)
    obtain ⟨j, hsmallj, hbigj⟩ := (hsmall.and hbig).exists
    obtain ⟨m, hm, hle⟩ := hsmallj
    exact (not_le_of_gt (hbigj m hm)) hle

end ShiftLimits

theorem _root_.«ShiftLimits».«finiteBlockCriterion» : _root_.«ShiftLimits».«FiniteBlocksSpec».«finiteBlockCriterionStatement» :=
  @_root_.«ShiftLimits».«finiteBlockCriterion_conditional» (@_root_.«ShiftLimits».«stationaryBlockCriterion») (@_root_.«ShiftLimits».«stationaryBlockGapLimit»)
