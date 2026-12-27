import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D02_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D02_03
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

open Set MeasureTheory D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.D02_05

theorem sFinite_iff {X : Type u} [MeasurableSpace X] (μ : Measure X) :
    SFinite μ ↔ ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧ μ = Measure.sum m :=
  ⟨fun h => h.out', fun h => ⟨h⟩⟩

theorem sFinite_of_sigmaFinite {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (h : SigmaFinite μ) : SFinite μ := by infer_instance

theorem infiniteAtom :
    let μ := Measure.sum (fun _ : ℕ => Measure.dirac ())
    μ univ = ∞ ∧ SFinite μ ∧ ¬ semifinite μ ∧ ¬ SigmaFinite μ := by
  let μ := Measure.sum (fun _ : ℕ => Measure.dirac ())
  have hinf : μ univ = ∞ := by
    unfold μ
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.dirac_apply_of_mem (mem_univ ())]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hn : ¬ semifinite μ := by
    intro h
    obtain ⟨F, _, _, hp, hf⟩ := (D02_01.semifinite_iff μ).mp h univ MeasurableSet.univ hinf
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hp.ne'
    have he : F = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    exact hf.ne (he.symm ▸ hinf)
  refine ⟨hinf, (sFinite_iff μ).mpr ⟨fun _ => Measure.dirac (), fun _ => inferInstance, rfl⟩,
    hn, fun h => hn ?_⟩
  exact (D02_02.localizable_of_strictlyLocalizable μ
    (D02_02.strictlyLocalizable_of_SigmaFinite μ h)).1

theorem fullCounting :
    letI : MeasurableSpace ℝ := ⊤
    semifinite (Measure.count : Measure ℝ) ∧ ¬ SFinite (Measure.count : Measure ℝ) := by
  let : MeasurableSpace ℝ := ⊤
  refine ⟨(D02_02.localizable_of_strictlyLocalizable _ D02_03.fullCounting.1).1, ?_⟩
  intro h
  have hm (x : ℝ) : MeasurableSet ({x} : Set ℝ) := trivial
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := (Measure.count : Measure ℝ)) (As := fun x : ℝ => {x}) hm
    (fun _ _ hij => disjoint_singleton.mpr hij)
  apply not_countable (α := ℝ)
  apply countable_univ_iff.mp
  apply hc.mono
  intro x _
  change 0 < (Measure.count : Measure ℝ) {x}
  rw [Measure.count_singleton' (hm x)]
  exact zero_lt_one

end JointAnalysis.AN03.D02_05
