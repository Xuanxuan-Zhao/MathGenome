import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbBands
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiOneBand
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiBandException
import Mathlib.Order.Filter.Finite
import Mathlib.Order.SuccPred.ENat

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOneBand
namespace YeChenII

open Set Filter
open LimitSpec (freeFilter)
open RbBandsSpec (historyBandFailureIndices historyBands_type)

private theorem encard_eventual_membership_le {ι α : Type*} {F : Filter ι} [NeBot F]
    {bad : ι → Set α} {B : ℕ} (hB : ∀ᶠ n in F, (bad n).encard ≤ (B : ℕ∞)) :
    {h : α | ∀ᶠ n in F, h ∈ bad n}.encard ≤ (B : ℕ∞) := by
  by_contra! h
  have hlarge : ((B + 1 : ℕ) : ℕ∞) ≤ {h : α | ∀ᶠ n in F, h ∈ bad n}.encard := by
    have hlt : (B : ℕ∞) < {h : α | ∀ᶠ n in F, h ∈ bad n}.encard := h
    rw [Nat.cast_add, Nat.cast_one]
    exact ENat.natCast_add_one_le_iff.mpr hlt
  obtain ⟨witness, hmem, hinj⟩ := (le_encard_iff_exists_fin_injective _ _).mp hlarge
  have hall : ∀ᶠ n in F, ∀ i, witness i ∈ bad n := eventually_all.mpr hmem
  obtain ⟨n, hbound, hsubset⟩ := (hB.and hall).exists
  have hcount : ((B + 1 : ℕ) : ℕ∞) ≤ (bad n).encard :=
    (le_encard_iff_exists_fin_injective _ _).mpr ⟨witness, hsubset, hinj⟩
  exact (Nat.not_succ_le_self B) (ENat.natCast_le_natCast.mp (hcount.trans hbound))

/-- The one-band result gives a uniform bound via the small-Green reduction.
The same bound holds on fixed grid indices along a free ultrafilter. -/
theorem historyBands_conditional
    (oneBand : HiOneBandSpec.historyOneBandRepetition_type) : historyBands_type := by
  intro d f 𝒰 hd hThick η ε hη hε
  obtain ⟨A, κ, κ₀, hA, hκ, hκ₀, hOneBand⟩ := oneBand f 𝒰 hd hThick η ε hη hε
  refine ⟨A, κ, κ₀, hA, hκ, hκ₀, ?_⟩
  intro τ hτ
  have uniformBound : ∃ B : ℕ, ∀ {N : ℕ} {U} (H : HistorySpec.BackwardHistory f U N),
      range U ⊆ 𝒰 →
      ∀ (m : HistorySpec.HistoryCutoffs f) (s : HistorySpec.HistoryUnits f),
        HistorySpec.HasHistoryClearance H η ε m s →
        ∀ e₀ : ℝ, (historyBandFailureIndices H A e₀ κ κ₀ τ).encard ≤ (B : ℕ∞) := by
    by_contra hUnbounded
    obtain ⟨bands, hSmall, hFailure⟩ :=
      historyBandFailureSequence f 𝒰 hThick η ε A κ κ₀ τ hη hε hA hκ.1 hκ₀ hτ hUnbounded
    have hRepeat := hOneBand atTop bands (fun n => (hFailure n).1) (hSmall atTop le_rfl) τ hτ
    obtain ⟨n, hn⟩ := hRepeat.exists
    exact (hFailure n).2 hn
  obtain ⟨B, hBound⟩ := uniformBound
  refine ⟨B, hBound, ?_⟩
  intro u N U H m s e₀ hCleared
  have : NeBot (freeFilter u) := u.val.neBot
  apply encard_eventual_membership_le
  exact hCleared.mono (fun n hn => hBound (H n) hn.1 (m n) (s n) hn.2 (e₀ n))

end YeChenII

theorem _root_.«YeChenII».«historyBands» : _root_.«YeChenII».«RbBandsSpec».«historyBands_type» :=
  @_root_.«YeChenII».«historyBands_conditional» (@_root_.«YeChenII».«historyOneBandRepetition»)
