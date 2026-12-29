import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D02_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D02_03

open Set MeasureTheory SingleVariableAnalysis.Stieltjes

namespace FourVolumes.AN01.D02_07
open D02_10

private theorem noRefinement (a b c : ℝ) (hac : a < c) (hcb : c < b) :
    let F := (Icc c b).indicator (fun _ => (1 : ℝ))
    ¬ ∃ I, RefinementLimit (hac.trans hcb) F F I := by
  intro F h
  obtain ⟨I, hI⟩ := h
  have hab := hac.trans hcb
  obtain ⟨P, hP⟩ := (refinementIff hab F F I).mp hI (1/2) (by norm_num)
  have hle (i : Fin P.n) : P.point i.castSucc ≤ P.point i.succ :=
    (P.strictMono (Fin.castSucc_lt_succ (i := i))).le
  let l : Tagging P := fun i => ⟨_, le_rfl, hle i⟩
  let r : Tagging P := fun i => ⟨_, hle i, le_rfl⟩
  have casesF (i : Fin P.n) :
      (F (P.point i.castSucc) = 0 ∧ F (P.point i.succ) = 0) ∨
      (F (P.point i.castSucc) = 0 ∧ F (P.point i.succ) = 1) ∨
      (F (P.point i.castSucc) = 1 ∧ F (P.point i.succ) = 1) := by
    have hu := (Darboux.point_mem P i.succ).2
    have hl := hle i
    simp only [F, Set.indicator, mem_Icc]
    split_ifs <;> grind
  have h0 : taggedSum hab P l F F = 0 := by
    rw [sumFormula]
    apply Finset.sum_eq_zero
    intro i _
    dsimp only [l]
    rcases casesF i with h | h | h <;> simp [h.1, h.2]
  have h1 : taggedSum hab P r F F = 1 := by
    rw [sumFormula]
    refine Eq.trans (b := ∑ i : Fin P.n, (F (P.point i.succ) - F (P.point i.castSucc))) ?_ ?_
    · apply Finset.sum_congr rfl
      intro i _
      dsimp only [r]
      rcases casesF i with h | h | h <;> simp [h.1, h.2]
    · rw [MeshBridge.sum_differences (fun j => F (P.point j)), P.last, P.first]
      simp [F, hac.not_ge, hcb.le]
  have hl := (abs_lt.mp (hP P (fun _ h => h) l)).1
  have hr := (abs_lt.mp (hP P (fun _ h => h) r)).2
  rw [h0] at hl
  rw [h1] at hr
  linarith

theorem commonJump :
  ∀ (a b c : ℝ) (hac : a < c) (hcb : c < b),
    let F := (Icc c b).indicator (fun _ => (1 : ℝ))
    BV F a b ∧ RightContinuousOn F a b ∧
    dF F a b = (Measure.dirac c).toSignedMeasure ∧
    Integrable F (dF F a b).totalVariation ∧
    (∫ᵛ x, F x ∂•(dF F a b)) = 1 ∧
    (¬ ∃ I, RefinementLimit (hac.trans hcb) F F I) ∧
    (¬ ∃ I, MeshLimit (hac.trans hcb) F F I) := by
  intro a b c hac hcb F
  have hab := hac.trans hcb
  have hmono : MonotoneOn F (Icc a b) := by
    intro x hx y hy hxy
    simp only [F, Set.indicator, mem_Icc, hx.2, hy.2, and_true]
    split_ifs <;> grind
  have hb : BV F a b := by
    change D11.Ch12.variation F a b < ⊤
    rw [D11.Ch12.variation_eq_eVariationOn]
    apply lt_top_iff_ne_top.mpr
    apply hmono.boundedVariationOn (C := 1)
    intro x _
    simp only [F, Set.indicator]
    split <;> simp
  have hr : RightContinuousOn F a b := by
    intro x hx
    rcases lt_or_ge x c with h | h
    · apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
        exact indicator_of_notMem (fun he : y ∈ Icc c b => (not_le.mpr hy) he.1) _
      · simp [F, h.not_ge]
    · apply (continuousWithinAt_const (b := (1 : ℝ))).congr
      · intro y hy
        exact indicator_of_mem (show y ∈ Icc c b from ⟨h.trans hy.1.le, hy.2⟩) _
      · simp [F, h, hx.2.le]
  have hd : dF F a b = (Measure.dirac c).toSignedMeasure := by
    apply Eq.symm
    apply (compactStieltjes F a b hab hb hr).2.1
    refine ⟨?_, ?_, ?_⟩
    · unfold SupportedOnIcc
      rw [totalVariation_eq_variation, Measure.variation_toSignedMeasure]
      simp [hac.le, hcb.le]
    · rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _)]
      simp [Measure.real, hac.ne']
    · intro u v _ huv hvb
      rw [Measure.toSignedMeasure_apply_measurable measurableSet_Ioc]
      simp only [Measure.real, Measure.dirac_apply, Set.indicator, F, mem_Ioc, mem_Icc,
        hvb, huv.le.trans hvb, and_true]
      split_ifs <;> simp <;> grind
  have hn := noRefinement a b c hac hcb
  refine ⟨hb, hr, hd, ?_, ?_, hn, ?_⟩
  · exact (integrable_const _).indicator measurableSet_Icc
  · rw [hd]
    haveI : IsFiniteMeasure (Measure.dirac c).toSignedMeasure.variation := by
      rw [Measure.variation_toSignedMeasure]
      infer_instance
    unfold F
    rw [VectorMeasure.integral_indicator measurableSet_Icc,
      VectorMeasure.setIntegral_const, Measure.toSignedMeasure_apply_measurable measurableSet_Icc]
    simp [Measure.real, hcb.le]
  · rintro ⟨I, hI⟩
    exact hn ⟨I, MeshBridge.refinementLimit_of_meshLimit hab.le hI⟩

end FourVolumes.AN01.D02_07
