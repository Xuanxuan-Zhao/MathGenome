import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.QuarticPS
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Quartic
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C05_01
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval RealInnerProductSpace

namespace FourVolumeAnalysis.AN17.Quartic
open PrimitiveSpace
open private avg from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Quartic

private def cubic (g : C(I, ℝ)) : X →L[ℝ] ℝ :=
  avg.comp (((ContinuousLinearMap.mul ℝ C(I, ℝ)) (g ^ 3)).comp primitiveCLM)

private theorem cubic_continuous : Continuous cubic := by
  unfold cubic
  exact continuous_const.clm_comp
    (((ContinuousLinearMap.mul ℝ C(I, ℝ)).continuous.comp
      (continuous_id.pow 3)).clm_comp continuous_const)

private theorem dual_identity (u : X) :
    InnerProductSpace.toDualMap ℝ X u = fderiv ℝ J u + cubic (primitiveCLM u) := by
  ext h
  rw [InnerProductSpace.toDualMap_apply_apply, inner_eq, add_apply,
    derivative]
  refine (sub_add_cancel _ (∫ t, primitive u t ^ 3 * primitive h t)).symm.trans ?_
  congr 1

private theorem energy_identity (u : X) :
    ‖u‖ ^ 2 = 4 * J u - fderiv ℝ J u u := by
  rw [derivative, ← inner_eq, real_inner_self_eq_norm_sq, J]
  simp only [← pow_succ]
  ring

private theorem norm_bound (u : X) (B D : ℝ) (hB : |J u| ≤ B)
    (hD : ‖fderiv ℝ J u‖ ≤ D) : ‖u‖ ≤ D + 4 * B + 1 := by
  have ha := (fderiv ℝ J u).le_opNorm u
  rw [Real.norm_eq_abs] at ha
  have hb := (neg_le_abs _).trans (ha.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg u)))
  have hc := (le_abs_self _).trans hB
  have hd := (norm_nonneg (fderiv ℝ J u)).trans hD
  have he := (abs_nonneg _).trans hB
  by_contra! h
  have ht : 1 ≤ ‖u‖ := by linarith
  nlinarith [energy_identity u, mul_le_mul_of_nonneg_left ht he,
    mul_lt_mul_of_pos_right h (show 0 < ‖u‖ by linarith)]

private theorem add_limits {E : Type*} [NormedAddCommGroup E] {f g : ℕ → E} {a b : E}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun n => f n + g n) atTop (𝓝 (a + b)) := hf.add hg

theorem boundedPS : Specs.boundedPS := by
  rintro u ⟨B, hB⟩ hd
  obtain ⟨D, hD⟩ := hd.bddAbove_range
  obtain ⟨g, φ, hφ, hg⟩ := compactness u (D + 4 * B + 1)
    (fun n => norm_bound _ B D (hB n) (hD (Set.mem_range_self n)))
  have hp : Tendsto (fun n => primitiveCLM (u (φ n))) atTop (𝓝 g) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr hg
  have hd' : Tendsto (fun n => fderiv ℝ J (u (φ n))) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero (f := fun n => fderiv ℝ J (u (φ n)))).mpr (hd.comp hφ.tendsto_atTop)
  have ht : Tendsto (fun n => InnerProductSpace.toDualMap ℝ X (u (φ n)))
      atTop (𝓝 (0 + cubic g)) := by
    simp only [dual_identity]
    exact add_limits (E := X →L[ℝ] ℝ) hd' ((cubic_continuous.tendsto g).comp hp)
  have hc : CauchySeq (u ∘ φ) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    exact ((InnerProductSpace.toDualMap ℝ X).isometry.dist_eq (u (φ m)) (u (φ n))) ▸
      hN m hm n hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨φ, x, hφ, hx⟩

theorem levelPS : Specs.levelPS := by
  intro _ hJ c u hu hd
  obtain ⟨B, hB⟩ := hu.abs.bddAbove_range
  exact boundedPS u ⟨B, fun n => hB (Set.mem_range_self n)⟩ hd

end FourVolumeAnalysis.AN17.Quartic
