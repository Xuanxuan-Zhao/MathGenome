import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskProgression
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueHaar
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology symmDiff

namespace ComplexShiftLimits.MaskProgression

open MaskProgressionSpec

private theorem factorialShift_tendsto_zero (i : ℕ) :
    Tendsto (fun j : ℕ => ((i * j.factorial : ℕ) : ProfiniteInt)) atTop (𝓝 0) := by
  apply (ResidueCRT.residueKernelBasis.tendsto_right_iff).2
  intro q _
  let : NeZero q.val := ⟨q.property⟩
  filter_upwards [eventually_ge_atTop q.val] with j hj
  change residue q.val ((i * j.factorial : ℕ) : ProfiniteInt) = 0
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.pos_of_ne_zero q.property) hj) i

private theorem translatedLiveSet_tendsto (S : Set ProfiniteInt) (hS : MeasurableSet S) (i : ℕ) :
    Tendsto (fun j : ℕ =>
      residueHaar ((ResidueSpec.translate ((i * j.factorial : ℕ) : ℤ) ⁻¹' S) ∆ S))
      atTop (𝓝 0) := by
  let translateMap : C(ProfiniteInt, C(ProfiniteInt, ProfiniteInt)) :=
    ContinuousMap.curry ⟨fun x => x.2 + x.1, continuous_snd.add continuous_fst⟩
  have htranslate (a : ProfiniteInt) : ⇑(translateMap a) = fun z => z + a := rfl
  have hpres (a : ProfiniteInt) : MeasurePreserving (translateMap a) residueHaar residueHaar := by
    simpa only [htranslate, add_comm] using
      ResidueHaar.translationInvariant a
  have h := tendsto_measure_symmDiff_preimage_nhds_zero
    ((translateMap.continuous.tendsto 0).comp (factorialShift_tendsto_zero i))
    (.of_forall fun j => hpres ((i * j.factorial : ℕ) : ProfiniteInt))
    (hpres 0) hS.nullMeasurableSet (measure_ne_top residueHaar S)
  have hcast (n : ℕ) :
      ResidueSpec.translate (n : ℤ) = fun z : ProfiniteInt => z + (n : ProfiniteInt) := by
    funext z
    simp only [ResidueSpec.translate, ResidueSpec.diagonal, Int.cast_natCast]
  simpa only [Function.comp_apply, htranslate, add_zero, preimage_id', hcast] using h

theorem eventuallyFactorial : eventuallyFactorialStatement := by
  intro S k hS hpos
  let bad (j : ℕ) (i : Fin (k + 1)) : Set ProfiniteInt :=
    (translate ((i.val * j.factorial : ℕ) : ℤ) ⁻¹' S) ∆ S
  have hsmall : Tendsto (fun j => ∑ i : Fin (k + 1), residueHaar (bad j i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun (i : Fin (k + 1)) _ =>
        translatedLiveSet_tendsto S hS i.val)
  filter_upwards [hsmall.eventually (gt_mem_nhds hpos)] with j hj
  have hcover : S ⊆ progressionEvent S k j.factorial ∪ ⋃ i, bad j i := by
    intro z hz
    by_cases hprogression : z ∈ progressionEvent S k j.factorial
    · exact Or.inl hprogression
    · right
      simp only [progressionEvent, mem_ofPred_eq, not_forall, exists_prop] at hprogression
      obtain ⟨i, hi, hbad⟩ := hprogression
      exact mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, mem_symmDiff.mpr (Or.inr ⟨hz, hbad⟩)⟩
  by_contra! hzero
  have heq := nonpos_iff_eq_zero.mp hzero
  exact hj.not_ge (calc
    residueHaar S ≤ residueHaar (progressionEvent S k j.factorial ∪ ⋃ i, bad j i) :=
      measure_mono hcover
    _ ≤ residueHaar (progressionEvent S k j.factorial) + residueHaar (⋃ i, bad j i) :=
      measure_union_le _ _
    _ ≤ ∑ i, residueHaar (bad j i) := by
      rw [heq, zero_add]
      exact measure_iUnion_fintype_le _ _)

theorem existsPositiveStep : existsPositiveStepStatement := by
  intro S k hS hpos
  obtain ⟨j, hj⟩ := (eventuallyFactorial S k hS hpos).exists
  exact ⟨j.factorial, Nat.factorial_pos j, hj⟩

end ComplexShiftLimits.MaskProgression
