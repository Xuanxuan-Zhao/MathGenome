import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.TranslationGenerator
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_07
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Set MeasureTheory ExpandedFA.Semigroups Filter Topology
open scoped NNReal ContDiff
namespace FourVolumes.EQ01.D02_07
open TranslationGenerator TranslationGenerator.Spec Evolution.Expected
set_option backward.isDefEq.respectTransparency false

private theorem jump_pairing (y : X)
    (hy : ⇑y =ᵐ[volume] (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    -(∫ s : ℝ, deriv φ s * y s) = φ 0 - φ 1 := by
  have e : (fun s => deriv φ s * y s) =ᵐ[volume] (Icc (0 : ℝ) 1).indicator (deriv φ) := by
    filter_upwards [hy] with s hs
    rw [hs]
    by_cases h : s ∈ Icc (0 : ℝ) 1 <;> simp [h]
  rw [integral_congr_ae e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ.differentiable (by simp) x)
      ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _), neg_sub]

private theorem no_derivative (y : X)
    (hy : ⇑y =ᵐ[volume] (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :
    ¬ ∃ w, WeakDerivative y w := by
  rintro ⟨w, hw⟩
  have pair (φ : ℝ → ℝ) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
      (∫ s, φ s * w s) = φ 0 - φ 1 :=
    (hw φ hd hk).trans (jump_pairing y hy φ hd)
  have fin : ({0, 1} : Set ℝ).Finite := by simp
  have away := fin.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp w).locallyIntegrable (by norm_num)).locallyIntegrableOn _) (by
      intro φ hd hk hs
      have a : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hs h (by simp))
      have b : φ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hs h (by simp))
      simp only [smul_eq_mul, pair φ hd hk, a, b, sub_zero])
  have outside : ∀ᵐ x : ℝ ∂volume, x ∉ ({0, 1} : Set ℝ) := by
    simpa only [ae_iff, not_not, setOf_mem_eq] using fin.measure_zero (μ := volume)
  obtain ⟨φ, hs, hk, hd, _, h0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have h1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl (1 : ℝ) (hs h))
  have hz : (∫ s, φ s * w s) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [away, outside] with x ha ho
    exact mul_eq_zero_of_right _ (ha ho)
  rw [pair φ hd hk, h0, h1, sub_zero] at hz
  exact one_ne_zero hz

private theorem shift_domain (t : ℝ) (z : X) (hz : z ∈ (GeneratorValue semigroup).domain) :
    shift t z ∈ (GeneratorValue semigroup).domain := by
  obtain ⟨w, hw⟩ := hz
  refine ⟨shift t w, ((shift t).continuous.tendsto w |>.comp hw).congr ?_⟩
  intro h
  change shift t ((algebraMap ℝ ℝ h)⁻¹ • (shift (h.toNNReal : ℝ) z - z)) =
    (algebraMap ℝ ℝ h)⁻¹ • (shift (h.toNNReal : ℝ) (shift t z) - shift t z)
  rw [map_smul, map_sub, ← shift_add, ← shift_add, add_comm t]

private theorem formula (y : X) (t : ℝ) (ht : 0 ≤ t) :
    mildSolutionValue semigroup 0 (fun s => shift s y) t = t • shift t y := by
  unfold mildSolutionValue P201.Common.IntegratedMild.mildSolution InhomogeneousEvolutionSpec.solution
  rw [map_zero, zero_add]
  calc
    _ = ∫ _s in (0 : ℝ)..t, shift t y := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      change shift ((t - s).toNNReal : ℝ) (shift s y) = shift t y
      rw [Real.toNNReal_of_nonneg (sub_nonneg.mpr hs.2), ← shift_add]
      change shift (t - s + s) y = shift t y
      rw [sub_add_cancel]
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero]

theorem traveling_forcing : Spec.Statement := by
  let y : X := indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    (by simp [Real.volume_Icc]) (1 : ℝ)
  have hy : ⇑y =ᵐ[volume] (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hn := no_derivative y hy
  have miss (t : ℝ) (ht : 0 < t) : t • shift t y ∉ (GeneratorValue semigroup).domain := by
    intro h
    have hh := (GeneratorValue semigroup).domain.smul_mem t⁻¹ h
    rw [inv_smul_smul₀ ht.ne'] at hh
    have hm := shift_domain (-t) _ hh
    rw [← shift_add, neg_add_cancel, shift_zero] at hm
    obtain ⟨w, hw⟩ := hm
    exact hn ⟨w, generator_graph.mp ((mem_generator_graph_iff semigroup y w).mpr hw)⟩
  refine ⟨semigroup, y, fun t => shift t y, fun _ _ => rfl, hy,
    fun φ hd _ => jump_pairing y hy φ hd, hn, fun _ => rfl, orbit_continuous y,
    formula y, miss, ?_⟩
  rintro b hb ⟨u, hu⟩
  have he := C02_07.classical_formula semigroup b hb 0 (fun t => shift t y) u
    (orbit_continuous y).continuousOn hu (right_mem_Icc.mpr hb.le)
  have hm := hu.2.choose ⟨b, right_mem_Icc.mpr hb.le⟩
  change u (b : ℝ) ∈ (GeneratorValue semigroup).domain at hm
  rw [he, formula y b hb.le] at hm
  exact miss b hb hm

end FourVolumes.EQ01.D02_07
