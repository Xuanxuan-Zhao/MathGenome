import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskedClassification
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedRealization
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits

open ShiftSpec ResidueSpec JointMaskedSpec PowerCorrectionSpec
open MaskedNecessitySpec MaskedClassificationSpec
open Classical

open private discardedComplete from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedRealization
open private restoreContinuous from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedNecessity
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

set_option synthInstance.maxSize 512

theorem realizeRestoredJointMaskedAlong : realizeRestoredJointMaskedAlongStatement := by
  intro s k b l X e d N hd hp hN hc
  obtain ⟨g, a, σ, hσ, hg, ha, hlim⟩ := realizeJointMaskedAlong d N hd hp hN hc
  let index (j : Fin s) : Option (Fin k) :=
    if hj : processMarginal j X ≠ BadPrimesSpec.zeroLaw then some (e.symm ⟨j, hj⟩)
    else none
  let f (j : Fin s) (n : Positive) : ℂ :=
    match index j with
    | some i => a i n
    | none => if n = 1 then 1 else 0
  have hretained (i : Fin k) : f (e i).val = a i := by
    have hi := (e i).property
    have he : (⟨(e i).val, hi⟩ : Retained X) = e i := Subtype.eta _ _
    simp only [f, index, dite_eq_left hi, he, Equiv.symm_apply_apply]
  have hdiscarded (j : Fin s) (hj : processMarginal j X = BadPrimesSpec.zeroLaw) :
      f j = fun n => if n = 1 then 1 else 0 := by
    simp [f, index, hj]
  obtain ⟨hfull, hzero⟩ :=
    restoreDiscarded index a (N ∘ σ) (jointMaskedMarkedLaw d) hlim
  refine ⟨g, f, σ, hσ, hg, ?_, ?_, ?_, hdiscarded, ?_⟩
  · intro j
    by_cases hj : processMarginal j X = BadPrimesSpec.zeroLaw
    · rw [hdiscarded j hj]
      exact ⟨ite_eq_left rfl, fun m n _ => hzero m n⟩
    · let i := e.symm ⟨j, hj⟩
      have he : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
      rw [← he, hretained i]
      exact ⟨(ha i).1, (ha i).2.1⟩
  · intro i p ν
    rw [hretained i]
    exact (ha i).2.2.1 p ν
  · intro i hi
    rw [hretained i]
    exact (ha i).2.2.2 hi
  · have hword (w : Path (Fin k → ℂ)) :
        (fun h j => match index j with | some i => w h i | none => 0) =
          restoreMaskedWord e w := by
      funext h j
      by_cases hj : processMarginal j X ≠ BadPrimesSpec.zeroLaw
      · simp only [index, dite_eq_left hj, restoreMaskedWord, Set.mem_ofPred_eq]
      · simp only [index, dite_eq_right hj, restoreMaskedWord, Set.mem_ofPred_eq]
    let restore (x : ProfiniteInt × ℝ × Path (Fin k → ℂ)) :
        ProfiniteInt × ℝ × Path (Fin s → ℂ) :=
      (x.1, x.2.1, fun h j => match index j with | some i => x.2.2 h i | none => 0)
    have hmark : restore = fun x => (x.1, x.2.1, restoreMaskedWord e x.2.2) :=
      funext fun x => congrArg (fun w => (x.1, x.2.1, w)) (hword x.2.2)
    change IsMarkedShiftLimitAlong (fun _ => jointRow f) (N ∘ σ)
      ((jointMaskedMarkedLaw d).map restore) at hfull
    rw [hmark] at hfull
    exact hfull

private theorem ordinaryOfRestoredMarkedLimit {s k b l : ℕ}
    {X : ProcessLaw (Fin s → ℂ)} (e : Fin k ≃ Retained X)
    (d : JointMaskedModelData k b l) (f : Fin s → Positive → ℂ) (N : ℕ → Positive)
    (h : IsMarkedShiftLimitAlong (fun _ => jointRow f) N
      ((jointMaskedMarkedLaw d).map fun x => (x.1, x.2.1, restoreMaskedWord e x.2.2))) :
    IsOrdinaryShiftLimitAlong (fun n j => f j n) N
      ((jointMaskedLaw d).map (restoreMaskedWord e)) := by
  let restore (x : ProfiniteInt × ℝ × Path (Fin k → ℂ)) :=
    (x.1, x.2.1, restoreMaskedWord e x.2.2)
  have hr : Measurable restore :=
    measurable_fst.prodMk
      (measurable_snd.fst.prodMk ((restoreContinuous e).measurable.comp measurable_snd.snd))
  have hmap : (((jointMaskedMarkedLaw d).map restore).map fun x => x.2.2) =
      (jointMaskedLaw d).map (restoreMaskedWord e) := by
    exact (probability_map_comp _ hr measurable_snd.snd).trans
      (probability_map_comp (jointMaskedMarkedLaw d) measurable_snd.snd
        (restoreContinuous e).measurable).symm
  have hordinary := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2
    continuous_snd.snd
  change Tendsto (fun i => (markedEmpiricalLaw (jointRow f) (N i)).map fun x => x.2.2)
    atTop (𝓝 (((jointMaskedMarkedLaw d).map restore).map fun x => x.2.2)) at hordinary
  have he (i : ℕ) : ((markedEmpiricalLaw (jointRow f) (N i)).map fun x => x.2.2) =
      empiricalLaw (extend (fun n j => f j n)) (N i) :=
    (markedMarginal (jointRow f) (N i)).trans
      (congrArg (fun w => empiricalLaw w (N i)) (jointExtension f))
  refine ⟨h.1, ?_⟩
  change Tendsto (fun i => empiricalLaw (extend (fun n j => f j n)) (N i)) atTop
    (𝓝 ((jointMaskedLaw d).map (restoreMaskedWord e)))
  simpa only [he, hmap] using hordinary

theorem maskedClassification : maskedClassificationStatement := by
  refine ⟨maskedNecessity, ?_⟩
  intro s X C
  constructor
  · rintro ⟨f, N, hm, hcomplete, hlim⟩
    obtain ⟨k, b, l, e, σ, d, _, hd, hcoord, _, _, _, _, hX⟩ :=
      maskedNecessity f N X hm hlim
    exact ⟨k, b, l, e, d, hd,
      fun i hi => (hcoord i).2.2.2.2.1 (hcomplete (e i).val hi), hX⟩
  · rintro ⟨k, b, l, e, d, hd, hcomplete, hX⟩
    obtain ⟨N, hN, hc⟩ := hd.2.2
    obtain ⟨g, f, σ, _, _, hm, _, hf, hdiscard, hlim⟩ :=
      realizeRestoredJointMaskedAlong e d N hd.1 hd.2.1 hN hc
    have hOrd := ordinaryOfRestoredMarkedLimit e d f (N ∘ σ) hlim
    rw [hX] at hOrd
    refine ⟨f, N ∘ σ, fun j => (hm j).2, ?_, hOrd⟩
    intro j hj
    by_cases hz : processMarginal j X = BadPrimesSpec.zeroLaw
    · rw [hdiscard j hz]
      exact discardedComplete
    · let i := e.symm ⟨j, hz⟩
      have he : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hz⟩)
      exact he ▸ hf i (hcomplete i (he.symm ▸ hj))

theorem zeroMaskedClassification : zeroMaskedClassificationStatement :=
  ⟨discardedComplete, realizeZeroTuple⟩

end ComplexShiftLimits
