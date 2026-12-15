import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApBoxOuter
import Mathlib.MeasureTheory.OuterMeasure.OfFunction

/-! Properties of the countable box-cover construction in Appendix A, “Integration and limits”. -/

namespace OrdinaryV89.ApBoxCover

open ApBoxOuter
open MeasureTheory Set
open scoped ENNReal

private def entrySet {d : ℕ} (entry : Option (Box d)) : Set (Fin d → ℝ) :=
  entry.elim ∅ boxSet

private theorem volume_box {d : ℕ} (b : Box d) :
    borelVolume d (boxSet b) = boxContent b :=
  Real.volume_pi_Ico

private theorem volume_entrySet {d : ℕ} (entry : Option (Box d)) :
    borelVolume d (entrySet entry) = entry.elim 0 boxContent := by
  cases entry with
  | none => exact measure_empty
  | some b => exact volume_box b

/-- Give the empty set and boxes their volume and assign infinite cost to all
other sets so they cannot lower the infimum. The empty set is available even
in dimension zero. -/
private noncomputable def setCost {d : ℕ} (s : Set (Fin d → ℝ)) : ℝ≥0∞ := by
  classical
  exact if s ∈ Set.range (entrySet (d := d)) then borelVolume d s else ∞

private theorem setCost_entrySet {d : ℕ} (o : Option (Box d)) :
    setCost (entrySet o) = o.elim 0 boxContent := by
  classical
  simp only [setCost, mem_range_self, ite_true, volume_entrySet]

private theorem setCost_empty (d : ℕ) : setCost (∅ : Set (Fin d → ℝ)) = 0 :=
  setCost_entrySet none

private noncomputable def boxOuterMeasure (d : ℕ) : OuterMeasure (Fin d → ℝ) :=
  OuterMeasure.ofFunction setCost (setCost_empty d)

private theorem boxOuterMeasure_apply {d : ℕ} (E : Set (Fin d → ℝ)) :
    boxOuterMeasure d E = boxOuterContent E := by
  classical
  unfold boxOuterMeasure
  rw [OuterMeasure.ofFunction_eq_iInf_mem
    (P := fun s => s ∈ Set.range (entrySet (d := d))) (m_top := fun s hs => by
      simp [setCost, hs])]
  change (⨅ (f : ℕ → Set (Fin d → ℝ)) (_ : ∀ n, f n ∈ Set.range entrySet)
      (_ : E ⊆ ⋃ n, f n), ∑' n, setCost (f n)) =
    ⨅ (c : BoxCover d) (_ : E ⊆ coveredSet c), coverCost c
  apply le_antisymm
  · refine le_iInf fun c => le_iInf fun hc =>
      iInf_le_of_le (fun n => entrySet (c n)) ?_
    refine iInf_le_of_le (fun n => mem_range_self (c n)) (iInf_le_of_le hc ?_)
    change (∑' n, setCost (entrySet (c n))) ≤ ∑' n, (c n).elim 0 boxContent
    simp only [setCost_entrySet, le_refl]
  · refine le_iInf fun f => le_iInf fun hf => le_iInf fun hcover => ?_
    choose c hc using hf
    have heq : (fun n => entrySet (c n)) = f := funext hc
    have hcovered : E ⊆ coveredSet c := by
      change E ⊆ ⋃ n, entrySet (c n)
      simpa only [heq] using hcover
    refine iInf_le_of_le c (iInf_le_of_le hcovered ?_)
    change (∑' n, (c n).elim 0 boxContent) ≤ ∑' n, setCost (f n)
    simp only [← heq, setCost_entrySet, le_refl]

theorem boxOuterContent_empty (d : ℕ) :
    boxOuterContent (∅ : Set (Fin d → ℝ)) = 0 := by
  rw [← boxOuterMeasure_apply, measure_empty]

theorem boxOuterContent_mono (d : ℕ) : Monotone (boxOuterContent (d := d)) := by
  intro E F h
  rw [← boxOuterMeasure_apply, ← boxOuterMeasure_apply]
  exact (boxOuterMeasure d).mono h

theorem boxOuterContent_iUnion_le (d : ℕ) (E : ℕ → Set (Fin d → ℝ)) :
    boxOuterContent (⋃ n, E n) ≤ ∑' n, boxOuterContent (E n) := by
  simpa only [← boxOuterMeasure_apply] using measure_iUnion_le (μ := boxOuterMeasure d) E

theorem boxOuterContent_box (d : ℕ) (b : Box d) :
    boxOuterContent (boxSet b) = boxContent b := by
  apply le_antisymm
  · rw [← boxOuterMeasure_apply, boxOuterMeasure]
    exact (OuterMeasure.ofFunction_le (boxSet b)).trans_eq (setCost_entrySet (some b))
  · change boxContent b ≤ ⨅ (c : BoxCover d) (_ : boxSet b ⊆ coveredSet c), coverCost c
    refine le_iInf fun c => le_iInf fun hc => ?_
    rw [← volume_box]
    refine (measure_mono hc).trans ?_
    change borelVolume d (⋃ n, entrySet (c n)) ≤ ∑' n, (c n).elim 0 boxContent
    simpa only [volume_entrySet] using measure_iUnion_le (μ := borelVolume d)
      (fun n => entrySet (c n))

theorem isCompact_closedBox (d : ℕ) (a b : Fin d → ℝ) :
    IsCompact (univ.pi fun i => Icc (a i) (b i)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

end OrdinaryV89.ApBoxCover
