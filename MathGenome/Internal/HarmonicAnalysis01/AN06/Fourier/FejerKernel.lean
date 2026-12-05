import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Torus
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.FejerKernel
import MathGenome.Internal.FourierSobolev.P102.Periodic.FejerRecovery
import Mathlib.MeasureTheory.Integral.Pi

/-! Fejér kernels and their convolution polynomials on the product torus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace AN06.Fourier

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The period-one Fejér kernel with frequencies from 0 through N in its norm square. -/
abbrev fejerKernel := FejerKernelSpec.fejerKernel

/-- The product of the period-one Fejér kernels in all coordinates. -/
abbrev fejerProduct := FejerKernelSpec.fejerProduct

theorem fejerKernel_nonnegative (N : ℕ) (t : AddCircle (1 : ℝ)) :
    (fejerKernel N t).im = 0 ∧ 0 ≤ (fejerKernel N t).re :=
  P102.Periodic.fejerKernel_positive 1 N t

theorem fejerKernel_mass (N : ℕ) :
    (∫ x, fejerKernel N x ∂AddCircle.haarAddCircle) = 1 :=
  P102.Periodic.fejerKernel_mass 1 N

theorem fejerKernel_polynomial (N : ℕ) :
    ∃ K : C(AddCircle (1 : ℝ), ℂ), K ∈ P102.Periodic.complexTrigPolynomials 1 ∧
      ∀ t, K t = fejerKernel N t := by
  obtain ⟨K, ⟨a, ha, rfl⟩, hK⟩ := P102.Periodic.fejerKernel_degree 1 N
  exact ⟨_, ⟨a, rfl⟩, hK⟩

theorem fejerKernel_bound_off_neighborhood (U : Set (AddCircle (1 : ℝ)))
    (hU : U ∈ 𝓝 (0 : AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (t : AddCircle (1 : ℝ)), t ∉ U →
      (fejerKernel N t).re ≤ (N + 1 : ℝ)⁻¹ * C := by
  obtain ⟨V, hVU, hV, h0⟩ := mem_nhds_iff.mp hU
  obtain ⟨C, hC, hbound⟩ := P102.Periodic.fejerKernel_bound_off_neighborhood 1 V hV h0
  exact ⟨C, hC, fun N x hx => hbound N x fun h => hx (hVU h)⟩

private theorem fejerProduct_eq_ofReal (d N : ℕ) (x : Torus 1 d) :
    fejerProduct d N x = (↑(∏ j, (fejerKernel N (x j)).re) : ℂ) := by
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact (Complex.re_add_im (fejerKernel N (x j))).symm.trans (by
    rw [(fejerKernel_nonnegative N (x j)).1, Complex.ofReal_zero, zero_mul, add_zero])

theorem fejerProduct_nonnegative (d N : ℕ) (x : Torus 1 d) :
    (fejerProduct d N x).im = 0 ∧ 0 ≤ (fejerProduct d N x).re := by
  rw [fejerProduct_eq_ofReal d N x, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Finset.prod_nonneg fun j _ => (fejerKernel_nonnegative N (x j)).2⟩

theorem fejerProduct_continuous (d N : ℕ) : Continuous (fejerProduct d N : Torus 1 d → ℂ) :=
  continuous_finsetProd _ fun j _ =>
    (P102.Periodic.fejerKernel_continuous 1 N).comp (continuous_apply j)

theorem fejerProduct_mass (d N : ℕ) :
    (∫ x, fejerProduct d N x ∂haar 1 d) = 1 := by
  change (∫ x : Torus 1 d, ∏ j, fejerKernel N (x j) ∂haar 1 d) = 1
  rw [integral_fintype_prod_eq_prod (fun _ : Fin d => fejerKernel N)]
  simp only [fejerKernel_mass, Finset.prod_const_one]

private theorem fejerProduct_integrable (d N : ℕ) :
    Integrable (fejerProduct d N) (haar 1 d) :=
  (fejerProduct_continuous d N).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem fejerProduct_re_mass (d N : ℕ) :
    (∫ x, (fejerProduct d N x).re ∂haar 1 d) = 1 := by
  change (∫ x, RCLike.re (fejerProduct d N x) ∂haar 1 d) = 1
  rw [integral_re (fejerProduct_integrable d N), fejerProduct_mass d N]
  rfl

private def fejerFrequencies (d N : ℕ) : Finset (Frequency d) :=
  Fintype.piFinset fun _ : Fin d => P102.Periodic.frequencies N

private def fejerWeight (d N : ℕ) (k : Frequency d) : ℂ :=
  ∏ j, ((1 - ((k j).natAbs : ℝ) / (N + 1 : ℝ) : ℝ) : ℂ)

private theorem fejerProduct_expansion (d N : ℕ) (x : Torus 1 d) :
    fejerProduct d N x = ∑ k ∈ fejerFrequencies d N, fejerWeight d N k * mode 1 d k x := by
  classical
  change (∏ j : Fin d, P102.Periodic.fejerKernel 1 N (x j)) = _
  simp_rw [P102.Periodic.fejerKernel_expansion 1 N, Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.prod_mul_distrib]
  rfl

private theorem finite_modes_mem_trigPolynomials {d : ℕ} (s : Finset (Frequency d))
    (a : Frequency d → ℂ) :
    (∑ k ∈ s, a k • mode 1 d k) ∈ trigPolynomials 1 d := by
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_range_self k)

theorem fejerProduct_polynomial (d N : ℕ) :
    ∃ K : C(Torus 1 d, ℂ), K ∈ trigPolynomials 1 d ∧ ∀ x, K x = fejerProduct d N x := by
  refine ⟨∑ k ∈ fejerFrequencies d N, fejerWeight d N k • mode 1 d k,
    finite_modes_mem_trigPolynomials _ _, fun x => ?_⟩
  simpa only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] using
    (fejerProduct_expansion d N x).symm

private theorem tendsto_fejerKernel_integral_on (V : Set (AddCircle (1 : ℝ)))
    (hV : IsOpen V) (h0 : 0 ∈ V) :
    Tendsto (fun N : ℕ => ∫ x in V, (fejerKernel N x).re ∂AddCircle.haarAddCircle)
      atTop (𝓝 1) := by
  have heq (N : ℕ) : (∫ x in V, (fejerKernel N x).re ∂AddCircle.haarAddCircle) =
      1 - ∫ x in Vᶜ, (fejerKernel N x).re ∂AddCircle.haarAddCircle := by
    apply eq_sub_of_add_eq
    calc
      _ = ∫ x, (fejerKernel N x).re ∂AddCircle.haarAddCircle :=
        integral_add_compl hV.measurableSet (P102.Periodic.fejerKernel_integrable 1 N).re
      _ = 1 := P102.Periodic.fejerKernel_re_mass 1 N
  have htail : Tendsto (fun N : ℕ => ∫ x in Vᶜ, (fejerKernel N x).re ∂AddCircle.haarAddCircle)
      atTop (𝓝 0) := P102.Periodic.fejerKernel_concentration 1 V (hV.mem_nhds h0)
  simp_rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub htail

private theorem fejerProduct_integral_on_box (d N : ℕ) (V : Fin d → Set (AddCircle (1 : ℝ))) :
    (∫ x in Set.univ.pi V, (fejerProduct d N x).re ∂haar 1 d) =
      ∏ j, ∫ t in V j, (fejerKernel N t).re ∂AddCircle.haarAddCircle := by
  simp_rw [fejerProduct_eq_ofReal, Complex.ofReal_re]
  change (∫ x : Torus 1 d, (∏ j, (fejerKernel N (x j)).re)
    ∂((Measure.pi fun _ : Fin d => AddCircle.haarAddCircle).restrict (Set.univ.pi V))) = _
  rw [Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun _ : Fin d => fun t => (fejerKernel N t).re)

theorem fejerProduct_concentration (d : ℕ) (U : Set (Torus 1 d)) (hU : U ∈ 𝓝 (0 : Torus 1 d)) :
    Tendsto (fun N : ℕ => ∫ x in Uᶜ, (fejerProduct d N x).re ∂haar 1 d) atTop (𝓝 0) := by
  obtain ⟨W, hWU, hW, h0⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hV, hVW⟩ := isOpen_pi_iff'.mp hW 0 h0
  have hbox : MeasurableSet (Set.univ.pi V) :=
    MeasurableSet.univ_pi fun j => (hV j).1.measurableSet
  have hinside : Tendsto (fun N : ℕ =>
      ∫ x in Set.univ.pi V, (fejerProduct d N x).re ∂haar 1 d) atTop (𝓝 1) := by
    simp_rw [fejerProduct_integral_on_box]
    simpa only [Finset.prod_const_one] using
      (tendsto_finsetProd (a := fun _ : Fin d => (1 : ℝ)) Finset.univ
        fun j _ => tendsto_fejerKernel_integral_on (V j) (hV j).1 (hV j).2)
  have houtside : Tendsto (fun N : ℕ =>
      ∫ x in (Set.univ.pi V)ᶜ, (fejerProduct d N x).re ∂haar 1 d) atTop (𝓝 0) := by
    have heq (N : ℕ) : (∫ x in (Set.univ.pi V)ᶜ, (fejerProduct d N x).re ∂haar 1 d) =
        1 - ∫ x in Set.univ.pi V, (fejerProduct d N x).re ∂haar 1 d := by
      rw [setIntegral_compl (f := fun x => (fejerProduct d N x).re) hbox
        (fejerProduct_integrable d N).re, fejerProduct_re_mass]
    simp_rw [heq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hinside
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds houtside
    (fun N => integral_nonneg (fun x => (fejerProduct_nonnegative d N x).2)) (fun N => ?_)
  exact setIntegral_mono_set (fejerProduct_integrable d N).re.integrableOn
    (ae_of_all _ fun x => (fejerProduct_nonnegative d N x).2)
    ((compl_subset_compl.mpr (hVW.trans hWU)).eventuallySubset)

private theorem mode_sub (d : ℕ) (k : Frequency d) (x y : Torus 1 d) :
    mode 1 d k (x - y) = mode 1 d k x * mode 1 d (-k) y := by
  change (∏ j, fourier (k j) (x j - y j)) = (∏ j, fourier (k j) (x j)) *
    ∏ j, fourier (-k j) (y j)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  exact (P102.Periodic.mode_sub 1 (k j) (x j) (y j)).trans
    (congrArg (fun z => fourier (k j) (x j) * z) fourier_neg.symm)

private theorem mode_norm (d : ℕ) (k : Frequency d) (x : Torus 1 d) :
    ‖mode 1 d k x‖ = 1 := by
  change ‖∏ j, fourier (k j) (x j)‖ = 1
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => Circle.norm_coe _

theorem fejerConvolution_polynomial (d N : ℕ) (f : Torus 1 d → ℂ)
    (hf : Integrable f (haar 1 d)) :
    (∀ x, Integrable (fun y => f (x - y) * fejerProduct d N y) (haar 1 d)) ∧
    ∃ P : C(Torus 1 d, ℂ), P ∈ trigPolynomials 1 d ∧
      ∀ x, P x = convolution 1 d f (fejerProduct d N) x := by
  let _ : (haar 1 d).IsNegInvariant :=
    Measure.pi.isNegInvariant (fun _ : Fin d => AddCircle.haarAddCircle (T := 1))
  let a (k : Frequency d) : ℂ := fejerWeight d N k * coefficient 1 d f k
  have hterm (x : Torus 1 d) (k : Frequency d) :
      Integrable (fun y => f (x - y) * (fejerWeight d N k * mode 1 d k y)) (haar 1 d) := by
    apply (hf.comp_sub_left x).mul_bdd
      ((mode 1 d k).continuous.const_mul _).aestronglyMeasurable
    exact ae_of_all _ fun y => by rw [norm_mul, mode_norm, mul_one]
  have hexpand (x : Torus 1 d) :
      (fun y => f (x - y) * fejerProduct d N y) =
        fun y => ∑ k ∈ fejerFrequencies d N,
          f (x - y) * (fejerWeight d N k * mode 1 d k y) := by
    funext y
    rw [fejerProduct_expansion, Finset.mul_sum]
  refine ⟨fun x => ?_, ∑ k ∈ fejerFrequencies d N, a k • mode 1 d k,
    finite_modes_mem_trigPolynomials _ _, fun x => ?_⟩
  · rw [hexpand]
    exact integrable_finsetSum _ fun k _ => hterm x k
  · change (∑ k ∈ fejerFrequencies d N, a k • mode 1 d k) x =
      ∫ y, f (x - y) * fejerProduct d N y ∂haar 1 d
    rw [hexpand, integral_finsetSum _ fun k _ => hterm x k, ContinuousMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [← integral_sub_left_eq_self
      (fun y => f (x - y) * (fejerWeight d N k * mode 1 d k y)) (haar 1 d) x]
    simp only [sub_sub_cancel, mode_sub, ContinuousMap.smul_apply, smul_eq_mul]
    have heq (y : Torus 1 d) :
        f y * (fejerWeight d N k * (mode 1 d k x * mode 1 d (-k) y)) =
          (fejerWeight d N k * mode 1 d k x) * (f y * mode 1 d (-k) y) := by ring
    simp_rw [heq, integral_const_mul]
    change (fejerWeight d N k * coefficient 1 d f k) * mode 1 d k x =
      (fejerWeight d N k * mode 1 d k x) * coefficient 1 d f k
    ring

end AN06.Fourier
