import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.QuarticPS
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C05_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Green

noncomputable section
open MeasureTheory Set
open scoped unitInterval RealInnerProductSpace
namespace FourVolumeAnalysis.AN17
open PrimitiveSpace Quartic

private def stepI (t : I) : Velocity :=
  indicatorConstLp 2 (show MeasurableSet (Iic t) from measurableSet_Iic)
    (measure_ne_top volume _) (1 : ℝ)

private theorem step_inner (s t : I) : ⟪stepI s, stepI t⟫ = min (s : ℝ) t := by
  unfold stepI
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic,
    Measure.real, unitInterval.volume_Iic, ENNReal.toReal_ofReal (s ⊓ t).property.1]
  rfl

/-- The centered indicator represents point evaluation on the primitive space. -/
private def testAt (t : I) : X :=
  ⟨stepI t - (t : ℝ) • stepI 1, by
    rw [mem_meanZero, ← setIntegral_univ]
    have he : univ = Iic (1 : I) := (eq_univ_of_forall fun s : I => s.property.2).symm
    rw [he, ← L2.inner_indicatorConstLp_one measurableSet_Iic (measure_ne_top volume _)]
    change ⟪stepI 1, _⟫ = 0
    rw [inner_sub_right, inner_smul_right, step_inner, step_inner]
    simp [min_eq_right t.property.2]⟩

private theorem test_value (t s : I) :
    primitive (testAt t) s = min (t : ℝ) s * (1 - max (t : ℝ) s) := by
  rw [primitive_inner]
  change ⟪stepI s, stepI t - (t : ℝ) • stepI 1⟫ = _
  rw [inner_sub_right, inner_smul_right, step_inner, step_inner,
    (show ((1 : I) : ℝ) = 1 from rfl), min_eq_left s.property.2]
  rcases le_total (t : ℝ) s with h | h
  · rw [min_eq_right h, min_eq_left h, max_eq_right h]
    ring
  · rw [min_eq_left h, min_eq_right h, max_eq_left h]
    ring

private theorem test_inner (u : X) (t : I) : ⟪u, testAt t⟫ = primitive u t := by
  rw [real_inner_comm, primitive_inner]
  change ⟪stepI t - (t : ℝ) • stepI 1, u.val⟫ = ⟪stepI t, u.val⟫
  have hz : ⟪stepI 1, u.val⟫ = 0 := by
    simpa only [primitive_inner, stepI] using (space.2.2.2 u).2.2
  rw [inner_sub_left, real_inner_smul_left, hz, mul_zero, sub_zero]

private theorem critical_exists :
    ∃ u : X, 1 / 4 ≤ J u ∧ fderiv ℝ J u = 0 := by
  obtain ⟨h0, hs, v, _, t, _, hn, he⟩ := geometry
  obtain ⟨hl, hc⟩ := mountainPass (J := J) regularity zero_lt_one h0
    (by norm_num : (0 : ℝ) < 1 / 4) hs hn he
  obtain ⟨u, hu, hd⟩ := hc (levelPS regularity _)
  exact ⟨u, hu.symm ▸ hl, hd⟩

theorem semilinearDirichlet : SemilinearDirichlet := by
  obtain ⟨u, hu, hd⟩ := critical_exists
  let g : ℝ → ℝ := fun x => primitive u (projIcc 0 1 zero_le_one x) ^ 3
  have hg : Continuous g :=
    ((continuous_primitive u).comp (continuous_projIcc (h := zero_le_one))).pow 3
  have hgI (s : I) : g s = primitive u s ^ 3 := by
    simp [g, projIcc_of_mem zero_le_one s.property]
  have he (t : I) : green g t = primitive u t := by
    have h := derivative u (testAt t)
    rw [hd, zero_apply, ← inner_eq, test_inner] at h
    rw [green, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc, sub_eq_zero.mp h.symm]
    apply integral_congr_ae
    filter_upwards with s
    rw [hgI, test_value, mul_comm]
  obtain ⟨hc, h0, h1, heq⟩ := green_regularity g hg.continuousOn
  refine ⟨green g, hc, h0, h1, ?_, ?_⟩
  · intro x hx
    exact (heq x hx).trans ((hgI ⟨x, hx⟩).trans (congrArg (· ^ 3) (he ⟨x, hx⟩).symm))
  · by_contra! hz
    have hu0 : u = 0 := by
      apply primitive_injective
      funext t
      rw [← he, hz t t.property]
      exact (congrArg (fun f : C(I, ℝ) => f t) (map_zero primitiveCLM)).symm
    rw [hu0, geometry.1] at hu
    norm_num at hu

end FourVolumeAnalysis.AN17
