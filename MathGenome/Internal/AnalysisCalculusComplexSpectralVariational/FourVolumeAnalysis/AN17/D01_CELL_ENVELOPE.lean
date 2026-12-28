import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_CELL_ENVELOPE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CellQC
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_LAMINATE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SeparateLipschitz

open MeasureTheory VariationalNotes.Sobolev
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)
open VariationalNotes.Sobolev.QuasiconvexTest

namespace FourVolumeAnalysis.AN17
variable {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ}

private lemma cellAbsBound (h : CellGrowth f p α C) (A : Gradient m n) :
    |cellValue f A| ≤ |C| * (1 + ‖A‖ ^ p) := by
  have hn := Real.rpow_nonneg (norm_nonneg A) p
  obtain ⟨_, _, hl, hu⟩ := (cellBounds h).2 A
  apply abs_le.mpr
  constructor
  · have hc : C ≤ |C| * (1 + ‖A‖ ^ p) :=
      (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) (le_add_of_nonneg_right hn))
    linarith [mul_nonneg h.2.1.le hn]
  · exact hu.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

private lemma cellLocalLipschitz (h : CellGrowth f p α C) :
    LocallyLipschitz (cellValue f) := by
  have hr := quasiconvex_rankOneConvex (p := ⟨p, h.1.le⟩) h.1
    (cellBounds h).1 (cellAbsBound h) (cellQC h)
  apply hr.locallyLipschitz
  intro B R _
  let D := Real.sqrt (∑ _ : Fin m × Fin n, R ^ 2)
  refine ⟨|C| * (1 + (D + ‖B‖) ^ p), fun A hA => (cellAbsBound h A).trans ?_⟩
  have hd : ‖A - B‖ ≤ D := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hA i
  have ha : ‖A‖ ≤ D + ‖B‖ := by
    simpa only [sub_add_cancel] using
      (norm_add_le (A - B) B).trans (add_le_add_left hd ‖B‖)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.rpow_le_rpow (norm_nonneg A) ha (zero_le_one.trans h.1.le)) _)
    (abs_nonneg C)

/-- Each competitor is bounded by every cell cost and hence by their infimum. -/
theorem le_cellValue (h : CellGrowth f p α C) {g : Gradient m n → ℝ}
    (hg : Continuous g) (hq : IsQuasiconvex g) (hle : g ≤ f) : g ≤ cellValue f := by
  intro A
  have hfin := ((cellBounds h).2 A).1
  apply hfin.2.2
  rintro _ ⟨φ, rfl⟩
  have hi : Integrable (fun x => g (A + classicalGradient φ x)) (domainMeasure (unitCube n)) :=
    memLp_one_iff_integrable.mp (continuous_memLp_on_bounded _ (unitCube_bounded n)
      (hg.comp (continuous_const.add (continuous_classicalGradient φ.contDiff))) 1)
  have ht := (hq.2 A φ).2
  change (g A : EReal) ≤ extendedIntegral (domainMeasure (unitCube n))
    (fun x => g (A + classicalGradient φ x)) at ht
  rw [extendedIntegral_eq_integral hi, EReal.coe_le_coe_iff] at ht
  exact ht.trans (integral_mono hi (hfin.1 φ) fun x => hle _)

/-- AN-17, Theorem 6.8. The quasiconvex cell envelope. -/
theorem cellEnvelope (h : CellGrowth f p α C) :
    Continuous (cellValue f) ∧
    (∀ A, α * ‖A‖ ^ p - C ≤ cellValue f A ∧
      cellValue f A ≤ C * (1 + ‖A‖ ^ p)) ∧
    IsQuasiconvex (cellValue f) ∧
    cellValue f ≤ f ∧
    (∃ K : ℝ, ∀ A, |cellValue f A| ≤ K * (1 + ‖A‖ ^ p)) ∧
    ∀ (g : Gradient m n → ℝ), Continuous g →
      (∃ K : ℝ, ∀ A, |g A| ≤ K * (1 + ‖A‖ ^ p)) →
      IsQuasiconvex g → g ≤ f → g ≤ cellValue f :=
  ⟨(cellLocalLipschitz h).continuous, fun A => ((cellBounds h).2 A).2.2,
    cellQC h, fun A => ((cellBounds h).2 A).2.1, ⟨|C|, cellAbsBound h⟩,
    fun _ hg _ hq hle => le_cellValue h hg hq hle⟩

end FourVolumeAnalysis.AN17
