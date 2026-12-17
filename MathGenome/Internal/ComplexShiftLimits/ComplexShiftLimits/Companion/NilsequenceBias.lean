import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.NilsequenceBias
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalFour
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension

open Filter LocalUniformity MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.Companion.NilsequenceBias

theorem subsequence : NilsequenceBiasSpec.subsequenceStatement := by
  intro s hs f X H hX hH hwindow hnonvanishing
  let b : ℕ → ArithmeticSequence := fun j => (f j).toArithmeticSequence
  have hbound : ∀ j, OneBounded (b j) :=
    fun j => (ShiftLimits.Phase.arithmeticSequence_properties (f j)).2.1
  have hmul : ∀ j, OrdinaryV89.Multiplicative (b j) := by
    intro j
    obtain ⟨⟨hone, hproduct⟩, _, _⟩ := ShiftLimits.Phase.arithmeticSequence_properties (f j)
    exact ⟨hone, fun m n hm hn _ => hproduct m n hm hn⟩
  have had : ∀ᶠ j in atTop, ShortAdmissible (X j) (H j) := by
    filter_upwards [(tendsto_atTop.1 hH) 1, hwindow] with j hj hle
    exact ⟨zero_lt_one.trans_le hj, hle⟩
  have hcriteria := (OrdinaryV89.LocalFour.equivalentCriteria s hs b X H hbound
    (fun j => Or.inl (hmul j)) hX hH had).1
  have hnil : ¬ EquivalentCriteriaSpec.NilsequenceVanishing.{0,0} s b X H :=
    fun h => hnonvanishing (hcriteria.mpr h)
  unfold EquivalentCriteriaSpec.NilsequenceVanishing at hnil
  push Not at hnil
  obtain ⟨k, hk, N, M, d, B, F, hF, hnot⟩ := hnil
  let a : ℕ → ℝ := fun j => AtomSpec.localUniformity F (b j) (X j) (H j) / (X j * H j)
  have hnonneg : ∀ᶠ j in atTop, 0 ≤ a j := had.mono fun j hj =>
    div_nonneg (integral_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
      (mul_pos (hj.1.trans_le hj.2) hj.1).le
  have hfreq : ∃ η : ℝ, 0 < η ∧ ∃ᶠ j in atTop, η ≤ a j := by
    by_contra hnone
    apply hnot
    refine tendsto_order.2 ⟨fun ε hε => hnonneg.mono fun _ hj => hε.trans_le hj, ?_⟩
    intro η hη
    have hnotfreq : ¬ (∃ᶠ j in atTop, η ≤ a j) :=
      fun h => hnone ⟨η, hη, h⟩
    simpa only [not_le] using not_frequently.mp hnotfreq
  obtain ⟨η, hη, hlarge⟩ := hfreq
  obtain ⟨ι, hι, hall⟩ := extraction_of_frequently_atTop (hlarge.and_eventually had)
  refine ⟨k, hk, N, M, d, B, F, hF, η, hη, ι, hι, fun j => ?_⟩
  obtain ⟨hj, hscale⟩ := hall j
  exact ⟨hscale, (le_div_iff₀ (mul_pos (hscale.1.trans_le hscale.2) hscale.1)).mp hj⟩

end ComplexShiftLimits.Companion.NilsequenceBias
