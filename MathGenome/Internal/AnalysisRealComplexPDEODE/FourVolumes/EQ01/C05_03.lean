import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Directional
import MathGenome.Internal.LinearPDE.P201.Elliptic.InteriorH2

noncomputable section
open MeasureTheory
open scoped NNReal
namespace FourVolumes.EQ01.C05_03
open FourVolumes.EQ01.Spatial
open P201.InteriorH2 P201Specs.InteriorH2

theorem criterion : Spec.criterion := Directional.localCriterion

private lemma absorb {D B X Y Z : ℝ} (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hy : 0 ≤ Y) (hz : Z ≤ Y + B * X + B * (D * X)) :
    X + Z ≤ (1 + B + B * D) * (X + Y) := by
  nlinarith [mul_nonneg hb hy, mul_nonneg (mul_nonneg hb hd) hy]

theorem estimate : Spec.estimate := by
  intro n hn Ω V U hUV hV A hA hell B
  obtain ⟨M, L, θ, ht, hbound⟩ := localCoefficientBounds hV A hA hell
  obtain ⟨C, hc, hest⟩ := interiorH2Estimate hn Ω V U hUV hV M L θ ht
  let T := P201.hUnderlying (𝕜 := ℝ) V 1
  refine ⟨C * (1 + B + B * ‖T‖), by positivity, ?_⟩
  intro b c u f mb mc hb hcb hu hf he
  obtain ⟨v, hv⟩ := hu V hV
  let g := P201.hGradient v
  let d := fun x => inner ℝ (b x) (g x)
  have hd : ∀ᵐ x ∂domainMeasure V, ‖d x‖ ≤ (B : ℝ) * ‖g x‖ := by
    filter_upwards [hb] with x hx
    exact (norm_inner_le_norm (b x) (g x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have md : MemLp d 2 (domainMeasure V) :=
    (MeasureTheory.Lp.memLp g).of_le_mul
      (mb.inner (MeasureTheory.Lp.memLp g).aestronglyMeasurable) hd
  let a := fun x => c x • T v x
  have ma : MemLp a 2 (domainMeasure V) := scalarMultiply_memLp (T v) c mc hcb
  let F := (hf V hV).toLp f
  let D := md.toLp d
  let E := ma.toLp a
  have eq : WeakEquation V A v (F - D - E : MeasureTheory.Lp ℝ 2 (domainMeasure V)) := by
    intro φ
    rw [he V hV v hv φ]
    apply integral_congr_ae
    filter_upwards [MeasureTheory.Lp.coeFn_sub (F - D) E, MeasureTheory.Lp.coeFn_sub F D,
      (hf V hV).coeFn_toLp, md.coeFn_toLp, ma.coeFn_toLp, hv] with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Pi.sub_apply] at h₁ h₂
    rw [h₁, h₂, h₆]
    change F x = f x at h₃
    change D x = d x at h₄
    change E x = a x at h₅
    rw [h₃, h₄, h₅]
    rfl
  obtain ⟨w, hw, hnw⟩ := hest A hbound v (F - D - E) eq
  have hs : U ≤ V := subset_closure.trans hUV.2
  refine ⟨v, w, hv, (hw.trans (ae_restrict_of_ae_restrict_of_subset hs hv.symm)).symm, hnw.trans ?_⟩
  have nd : ‖D‖ ≤ B * ‖v‖ := (toLp_norm_le g md hd).trans
    (mul_le_mul_of_nonneg_left (hGradient_norm_le v) B.coe_nonneg)
  have ne : ‖E‖ ≤ B * (‖T‖ * ‖v‖) := (scalarMultiply_norm_le (T v) c mc hcb).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm v) B.coe_nonneg)
  rw [mul_assoc C, ← MeasureTheory.Lp.norm_toLp f (hf V hV)]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply absorb (norm_nonneg T) B.coe_nonneg (norm_nonneg F)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add le_rfl nd)) ne)

end FourVolumes.EQ01.C05_03
