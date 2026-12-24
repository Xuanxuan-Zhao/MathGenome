import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftData
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.Cofinite

/-! # Annular data and first entries for lifting through an extra return -/

namespace YeChenExp

abbrev LiftInwardUnbounded := Specs.YeChenExp.LLiftData.LiftInwardUnbounded
abbrev liftDisk := Specs.YeChenExp.LLiftData.liftDisk
noncomputable abbrev liftHeight := Specs.YeChenExp.LLiftData.liftHeight
noncomputable abbrev liftDepth := Specs.YeChenExp.LLiftData.liftDepth
abbrev LiftAnnulusData := @Specs.YeChenExp.LLiftData.LiftAnnulusData
abbrev ParabolicLiftData := Specs.YeChenExp.LLiftData.ParabolicLiftData
abbrev AffineLiftData := @Specs.YeChenExp.LLiftData.AffineLiftData
abbrev liftCutoff := Specs.YeChenExp.LLiftData.liftCutoff
abbrev LiftLebesgueSet := Specs.YeChenExp.LLiftData.LiftLebesgueSet
abbrev IsFirstLiftEntry := Specs.YeChenExp.LLiftData.IsFirstLiftEntry
abbrev FirstLiftEntryData := @Specs.YeChenExp.LLiftData.FirstLiftEntryData
abbrev ParabolicLiftSetup := @Specs.YeChenExp.LLiftData.ParabolicLiftSetup
abbrev AffineLiftSetup := @Specs.YeChenExp.LLiftData.AffineLiftSetup

open Filter Specs.YeChenExp.Limits

/-- Reindexing a free ultrafilter by an enumeration preserves freeness and
recovers the original ultrafilter under the inverse change of index. -/
theorem exists_freeUltrafilter_reindex {ι : Type*} (l : Ultrafilter ι)
    (e : ℕ ≃ ι) (hl : l.toFilter ≤ cofinite) :
    ∃ U : FreeUltrafilter, U.1.map e = l := by
  refine ⟨⟨l.map e.symm, ?_⟩, ?_⟩
  · change Filter.map e.symm l.toFilter ≤ atTop
    rw [← Nat.cofinite_eq_atTop]
    exact e.symm.injective.tendsto_cofinite.mono_left hl
  · rw [Ultrafilter.map_map]
    simp

/-- The outer–inner product of two free sequence ultrafilters can be used
with the ℕ-indexed return-component data. -/
theorem jointUltrafilter_free_reindex (V U : FreeUltrafilter) :
    ∃ W : FreeUltrafilter, W.1.map Nat.pairEquiv.symm = jointUltrafilter V.1 U.1 := by
  refine exists_freeUltrafilter_reindex _ _ ?_
  change V.1.toFilter.curry U.1.toFilter ≤ cofinite
  refine le_cofinite_iff_eventually_ne.mpr (fun z => ?_)
  apply (eventually_curry_iff (p := fun y : ℕ × ℕ => y ≠ z)).mpr
  exact Eventually.of_forall (fun h =>
    ((eventually_ne_atTop z.2).filter_mono U.2).mono (fun n hn hz => hn (congrArg Prod.snd hz)))

end YeChenExp
