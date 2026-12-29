import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Directional
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace FourVolumes.EQ01.Directional
open FourVolumes.EQ01.Spatial
open P102.U4.DifferenceQuotient

private theorem shrink {n : ℕ} {Ω U : Domain n} {j : Fin n} {p : ℝ≥0∞}
    {w : Space n → ℝ} {M : ℝ≥0} (hU : CompactlyContained U Ω)
    (b : Spec.Bound U j p w M) : HasBound Ω U j p w M := by
  obtain ⟨δ, hd, hb⟩ := b
  obtain ⟨ε, he, hs⟩ := hU.1.exists_cthickening_subset_open Ω.isOpen hU.2
  refine ⟨min δ ε, lt_min hd he, fun h hh hl => ⟨?_, hb h hh (lt_min_iff.mp hl).1⟩⟩
  intro x hx
  apply hs
  apply Metric.mem_cthickening_of_dist_le _ x ε _ (subset_closure hx)
  simpa only [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_coordinateVector,
    mul_one, Real.norm_eq_abs] using (lt_min_iff.mp hl).2.le

theorem directional : Spec.directional := by
  intro n Ω U j p hp ht hU w hw M hb
  have hw' : LocallyMemLp Ω p w := hw
  obtain ⟨g, hg, he⟩ := HasBound.exists_local_derivative hp ht
    (hw'.locallyIntegrableOn hp.le) hU (shrink hU hb)
  exact ⟨g, he, hg⟩

theorem localCriterion : Spec.localCriterion := by
  intro n Ω j p hp ht w hw hb
  have b : LocallyBounded Ω j p w := by
    intro U hU
    obtain ⟨M, hM⟩ := hb U hU
    exact ⟨M, shrink hU hM⟩
  obtain ⟨g, _, hg, he, hn⟩ := P102.U4.difference_quotient_converse n
    (Nat.zero_lt_of_lt j.isLt) ℝ Ω j p hp ht w hw b
  exact ⟨g, he, fun U hU => ⟨hg U hU, fun M hM => hn U M hU (shrink hU hM)⟩⟩

open Spec (step interval IsTest)

private lemma stepDiff (h : ℝ) (hh : h ≠ 0) :
    (fun x => (step (x + h) - step x) / h) =
      (uIoc (-h) 0).indicator (fun _ => |h|⁻¹) := by
  funext x
  rcases lt_or_gt_of_ne hh with hn | hp
  · rw [abs_of_neg hn, uIoc_comm, uIoc_of_le (by linarith : 0 ≤ -h)]
    simp only [step, indicator, mem_Ioc]
    split_ifs <;> first | linarith | simp [div_eq_mul_inv] <;> grind
  · rw [abs_of_pos hp, uIoc_of_le (by linarith : -h ≤ 0)]
    simp only [step, indicator, mem_Ioc]
    split_ifs <;> first | linarith | simp [div_eq_mul_inv] <;> grind

private lemma singular :
    ¬ ∃ g : ℝ → ℝ, LocallyIntegrableOn g interval volume ∧
      ∀ φ, IsTest φ → ∫ x, φ x * g x = φ 0 := by
  rintro ⟨g, hg, h⟩
  have ho : IsOpen interval := isOpen_Ioo
  have hz := (ho.sdiff isClosed_singleton).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.mono_set (sdiff_subset (s := interval) (t := {0}))) (by
      intro φ hd hc hs
      simp only [smul_eq_mul]
      rw [h φ ⟨hd, hc, hs.trans sdiff_subset⟩]
      exact image_eq_zero_of_notMem_tsupport (fun hx => (hs hx).2 rfl))
  obtain ⟨φ, hs, hc, hd, _, he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (ho.mem_nhds (show (0 : ℝ) ∈ interval by norm_num [interval]))
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  have heq : (fun x => φ x * g x) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hn, hz] with x hx hzero
    by_cases ht : x ∈ tsupport φ
    · simp [hzero ⟨hs ht, hx⟩]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have hv := h φ ⟨hd, hc, hs⟩
  rw [integral_congr_ae heq, he] at hv
  simp at hv

theorem endpoint : Spec.endpoint := by
  refine ⟨?_, ?_, ?_, singular⟩
  · change Integrable ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))) (volume.restrict interval)
    haveI : IsFiniteMeasure (volume.restrict interval) := isFiniteMeasure_restrict.mpr (by
      rw [interval, Real.volume_Ioo]; finiteness)
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  · intro h hh
    dsimp only
    rw [stepDiff h hh]
    have hm : MeasurableSet (uIoc (-h) 0) := measurableSet_Ioc
    constructor
    · exact (integrable_indicator_iff hm).mpr (integrableOn_const (by
        rw [Real.volume_uIoc]; finiteness))
    · rw [eLpNorm_indicator_const hm.nullMeasurableSet one_ne_zero ENNReal.one_ne_top,
        Real.volume_uIoc, Real.enorm_eq_ofReal_abs, ENNReal.toReal_one, div_one,
        ENNReal.rpow_one, zero_sub, neg_neg, abs_inv, abs_abs,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (abs_ne_zero.mpr hh)]
      simp
  · rintro φ ⟨hd, hc, _⟩
    have eq : (fun x => step x * deriv φ x) = (Ioi 0).indicator (deriv φ) := by
      ext x
      simp [step, indicator]
    rw [eq, integral_indicator measurableSet_Ioi,
      hc.integral_Ioi_deriv_eq (hd.of_le (by simp)) 0, neg_neg]

end FourVolumes.EQ01.Directional
