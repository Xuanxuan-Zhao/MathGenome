import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SobolevFirstWhole
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.P102.Sobolev.CriticalMorreyEmbeddings

open Set MeasureTheory TopologicalSpace P102.U4
open P102.Sobolev.MorreyWhole P102.Sobolev.IntegerEmbeddings
open scoped ENNReal
namespace JointAnalysis.AN11

theorem whole_subcritical : JointAnalysis.AN11.Expected.WholeSubcritical :=
  P102.Sobolev.subcritical_whole.1

theorem whole_morrey : JointAnalysis.AN11.Expected.WholeMorrey := by
  intro 𝕜 _ d hd p _ hp
  let N : ℝ := Fintype.card (ExpandedFA.Sobolev.Morrey.GradientIndex d) *
    Fintype.card (Bridge.MGIndex d)
  have hN : 0 ≤ N := by unfold N; positivity
  by_cases ht : p = ⊤
  · subst p
    obtain ⟨A, hA, h⟩ := P102.Sobolev.MorreyWhole.infinity 𝕜 d hd
    refine ⟨1 + A * N, by positivity, fun u => ?_⟩
    obtain ⟨f, hf, he, hl, hs, _⟩ := h u
    have hg : gradientNorm u ≤ N * ‖u‖ := gradient_norm_le u
    refine ⟨f, hf, he, fun x => ?_, fun x y => ?_⟩
    · have hb : ‖sobolevUnderlying u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.val _
      exact (hs x).trans (hb.trans (le_mul_of_one_le_left (norm_nonneg _)
        (le_add_of_nonneg_right (by positivity))))
    · simp only [ite_true, Real.rpow_one]
      apply (hl x y).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [add_mul, mul_assoc A]
      exact (mul_le_mul_of_nonneg_left hg hA).trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨A, hA, h⟩ := P102.Sobolev.MorreyWhole.finite 𝕜 d hd p hp ht
    refine ⟨A * (1 + N), by positivity, fun u => ?_⟩
    obtain ⟨f, hf, he, hl, hs, _⟩ := h u
    have hg : gradientNorm u ≤ N * ‖u‖ := gradient_norm_le u
    have hb : ‖sobolevUnderlying u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.val _
    refine ⟨f, hf, he, fun x => ?_, fun x y => ?_⟩
    · rw [mul_assoc, add_mul, one_mul]
      exact (hs x).trans (mul_le_mul_of_nonneg_left (add_le_add hb hg) hA)
    · simp only [ht, ↓reduceIte]
      apply (hl x y).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_assoc, add_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (hg.trans (le_add_of_nonneg_left (norm_nonneg _))) hA

theorem whole_line_ac : JointAnalysis.AN11.Expected.WholeLineAC := by
  intro 𝕜 _
  obtain ⟨A, hA⟩ := ExpandedFA.Sobolev.Higher.oneDimension_whole_infinity (𝕜 := 𝕜)
  refine ⟨(A : ℝ) * Fintype.card (Bridge.MGIndex 1), by positivity, fun u => ?_⟩
  let w := Bridge.transferSobolev u
  obtain ⟨g, hg⟩ := ExpandedFA.Sobolev.OneDimensional.representative_existence
    𝕜 ⊤ ordConnected_univ 1 w
  let G : Bridge.Domain 1 → 𝕜 := fun x => g (x 0)
  have hc : Continuous g := by
    simpa only [Opens.coe_top, closure_univ, continuousOn_univ] using hg.1
  have hG : Continuous G := hc.comp (continuous_apply 0)
  have he : ExpandedFA.Sobolev.Morrey.Represents w G := hg.2.1
  let F := G ∘ (Bridge.toEuclidean 1).symm
  refine ⟨F, hG.comp (Bridge.toEuclidean 1).symm.continuous,
    Bridge.transfer_represents u G he, ?_, ?_⟩
  · have hb : ∀ z, ‖G z‖ ≤ (A : ℝ) * ‖w‖ := by
      apply continuous_bound_of_eLpNorm (μ := volume) hG (by positivity)
      have hzero : (w.val (ExpandedFA.Sobolev.zeroIndex 1 1) : Bridge.Domain 1 → 𝕜)
          =ᵐ[volume] G := by
        simpa only [ExpandedFA.Sobolev.Morrey.Represents, Opens.coe_top,
          Measure.restrict_univ] using he
      rw [← eLpNorm_congr_ae hzero]
      simpa only [Opens.coe_top, Measure.restrict_univ, ENNReal.ofReal_mul A.coe_nonneg,
        ENNReal.ofReal_coe_nnreal] using (hA w).2
    intro x
    rw [mul_assoc]
    exact (hb ((Bridge.toEuclidean 1).symm x)).trans
      (mul_le_mul_of_nonneg_left (transfer_jet_norm_le u) A.coe_nonneg)
  · intro a b
    convert hg.2.2.1 a (mem_univ a) b (mem_univ b) using 1
    funext t
    change g (((Bridge.toEuclidean 1).symm (ACL.line 0 0 t)) 0) = g t
    congr 1

end JointAnalysis.AN11
