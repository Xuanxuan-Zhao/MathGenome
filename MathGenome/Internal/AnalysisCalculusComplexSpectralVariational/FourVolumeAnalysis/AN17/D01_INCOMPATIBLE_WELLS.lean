import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_INCOMPATIBLE_WELLS
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CellValue
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MeanMinors

noncomputable section
open MeasureTheory
open VariationalNotes.Sobolev (Domain VectorTest domainMeasure)
open VariationalNotes.Sobolev.MinorDivergence VariationalNotes.Sobolev.Minors
open VariationalNotes.Sobolev.QuasiconvexTest
namespace FourVolumeAnalysis.AN17.Incompatible

private def defect (A : Gradient 2 2) : ℝ :=
  A (0,0) - (A (0,0) * A (1,1) - A (0,1) * A (1,0))

private lemma estimate (A : Gradient 2 2) :
    let r := min ‖A‖ ‖A - identityMatrix‖
    defect A ≤ r + 2 * r ^ 2 := by
  have aux (B : Gradient 2 2) (i : Fin 2 × Fin 2) : |B i| ≤ ‖B‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le B i
  have prod (B : Gradient 2 2) (i j : Fin 2 × Fin 2) :
      |B i * B j| ≤ ‖B‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (aux B i) (aux B j) (abs_nonneg _) (norm_nonneg _)
  dsimp only [defect]
  rcases le_total ‖A‖ ‖A - identityMatrix‖ with h | h
  · rw [min_eq_left h]
    linarith [(abs_le.mp (aux A (0,0))).2, (abs_le.mp (prod A (0,0) (1,1))).1,
      (abs_le.mp (prod A (0,1) (1,0))).2]
  · rw [min_eq_right h]
    have h₁ := (abs_le.mp (aux (A - identityMatrix) (1,1))).1
    have h₂ := (abs_le.mp (prod (A - identityMatrix) (0,0) (1,1))).1
    have h₃ := (abs_le.mp (prod (A - identityMatrix) (0,1) (1,0))).2
    simp [PiLp.sub_apply, identityMatrix] at h₁ h₂ h₃ ⊢
    linarith

private lemma powerBound (p r : ℝ) (hp : 2 ≤ p) (hr : 0 ≤ r) :
    (1/16 : ℝ) ^ (p-2) * (r + 2*r^2 - 1/8) ≤ 18 * r ^ p := by
  rcases le_or_gt r (1/16) with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by nlinarith : r + 2*r^2 - 1/8 ≤ 0)).trans (by positivity)
  have he : r ^ p = r ^ (p-2) * r ^ (2 : ℕ) := by
    rw [← Real.rpow_two, ← Real.rpow_add (by linarith : 0 < r)]
    ring_nf
  rw [he]
  calc
    _ ≤ (1/16 : ℝ) ^ (p-2) * (18*r^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ ≤ r ^ (p-2) * (18*r^2) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) h.le (by linarith))
        (by positivity)
    _ = _ := by ring

private lemma envelope_zero (p : ℝ) (hp : 2 ≤ p) :
    convexEnvelope (energy p) halfIdentity = 0 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun _ => 0, convexOn_const _ (convex_univ), ?_, rfl⟩
    intro A
    change 0 ≤ energy p A
    unfold energy
    positivity
  · rintro _ ⟨g, hg, hle, rfl⟩
    have hp' : p ≠ 0 := by linarith
    have h₀ := hle 0
    have h₁ := hle identityMatrix
    simp [energy,
      Real.zero_rpow hp'] at h₀ h₁
    have h := hg.2 (Set.mem_univ (0 : Gradient 2 2)) (Set.mem_univ identityMatrix)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [smul_zero, zero_add, smul_eq_mul, smul_eq_mul] at h
    exact h.trans (by linarith)

private def fullIndex : AllIndex 2 2 :=
  ⟨⟨1, by decide⟩, ⟨id, strictMono_id⟩, ⟨id, strictMono_id⟩⟩

private lemma defect_eq (A : Gradient 2 2) :
    defect A = A (0,0) - allMinors A fullIndex := by
  change defect A = A (0,0) - minor (m := 2) (d := 2) (j := 2)
    (⟨id, strictMono_id⟩, ⟨id, strictMono_id⟩) A
  rw [minor, Matrix.det_fin_two]
  rfl

private lemma lower (p : ℝ) (hp : 2 ≤ p) (φ : VectorTest (unitCube 2) 2) :
    (1/16 : ℝ) ^ (p-2) / 144 ≤ cellCost (energy p) halfIdentity φ := by
  let μ := domainMeasure (unitCube 2)
  have hv : μ Set.univ = 1 := by
    rw [show μ = volume.restrict (unitCube 2 : Set (Domain 2)) from rfl,
      Measure.restrict_apply_univ, volume_unitCube]
  let : IsFiniteMeasure μ := ⟨by rw [hv]; exact ENNReal.one_lt_top⟩
  let Z := fun x => halfIdentity + classicalGradient (φ : Domain 2 → State 2) x
  have hc : Continuous Z := continuous_const.add (continuous_classicalGradient φ.contDiff)
  have hi : Integrable Z μ :=
    memLp_one_iff_integrable.mp (continuous_memLp_on_bounded _ (unitCube_isBounded 2) hc 1)
  have hm : Integrable (fun x => allMinors (Z x)) μ :=
    memLp_one_iff_integrable.mp (continuous_memLp_on_bounded _ (unitCube_isBounded 2)
      (continuous_allMinors.comp hc) 1)
  have hd : Integrable (fun x => defect (Z x)) μ := by
    simp_rw [defect_eq]
    exact (hi.eval_piLp (0,0)).sub (hm.eval_piLp fullIndex)
  have hav : (∫ x, defect (Z x) ∂μ) = 1/4 := by
    simp_rw [defect_eq]
    rw [integral_sub (hi.eval_piLp (0,0)) (hm.eval_piLp fullIndex),
      ← eval_integral_piLp (fun i => hi.eval_piLp i),
      ← eval_integral_piLp (fun i => hm.eval_piLp i)]
    obtain ⟨hM, hZ⟩ := meanMinors halfIdentity φ
    change (∫ x, Z x ∂μ) = halfIdentity at hZ
    change (∫ x, allMinors (Z x) ∂μ) = allMinors halfIdentity at hM
    rw [hZ, hM, ← defect_eq]
    norm_num [defect, halfIdentity, identityMatrix, PiLp.smul_apply]
  have hf : Integrable (fun x => energy p (Z x)) μ := by
    apply memLp_one_iff_integrable.mp
    apply continuous_memLp_on_bounded _ (unitCube_isBounded 2)
    exact (hc.norm.min (hc.sub continuous_const).norm).rpow_const (fun _ => Or.inr (by linarith))
  let k := (1/16 : ℝ) ^ (p-2)
  have h : (∫ x, k * (defect (Z x) - 1/8) ∂μ) ≤
      ∫ x, 18 * energy p (Z x) ∂μ := by
    apply integral_mono ((hd.sub (integrable_const _)).const_mul _) (hf.const_mul _)
    intro x
    exact (mul_le_mul_of_nonneg_left (sub_le_sub (estimate (Z x)) (le_refl (1/8 : ℝ)))
      (show 0 ≤ k by unfold k; positivity)).trans
        (powerBound p _ hp (le_min (norm_nonneg _) (norm_nonneg _)))
  rw [integral_const_mul, integral_const_mul, integral_sub hd (integrable_const _),
    integral_const, Measure.real, hv, ENNReal.toReal_one, one_smul, hav] at h
  change k / 144 ≤ ∫ x, energy p (Z x) ∂μ
  linarith

theorem incompatibleWells (p : ℝ) (hp : 2 ≤ p) :
    0 < cellValue (energy p) halfIdentity ∧ convexEnvelope (energy p) halfIdentity = 0 := by
  refine ⟨?_, envelope_zero p hp⟩
  unfold cellValue
  refine lt_of_lt_of_le (show 0 < (1/16 : ℝ) ^ (p-2) / 144 by positivity)
    (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨φ, rfl⟩
  exact lower p hp φ

end FourVolumeAnalysis.AN17.Incompatible
