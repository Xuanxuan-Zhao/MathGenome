import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.AtomicData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.RadialMaximal
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyFixedMaximal
import MathGenome.Internal.FourierSobolev.P102.U4.TestSpace
import Mathlib.Data.List.FinRange
import Mathlib.Topology.Instances.Real.Lemmas

/-! Fixed radial kernels and atomic Hardy-space recovery. -/

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology Convolution

namespace AN06.Hardy

noncomputable section

open AN06.Fourier (Euclidean Schwartz)

open ExpandedFA.PartIV

abbrev coordinateDerivative := @Specs.AN06.Hardy.coordinateDerivative
abbrev IsRadialKernel := @Specs.AN06.Hardy.IsRadialKernel

abbrev dilate : Specs.AN06.Hardy.dilateType := @HardyMaximalSpec.dilate ℂ _
abbrev convolve : Specs.AN06.Hardy.convolveType := @HardyMaximalSpec.convolve ℂ _
abbrev radial : Specs.AN06.Hardy.radialType := @HardyMaximalSpec.radial ℂ _

variable {d : ℕ}

private theorem iteratedFDeriv_cast {k l : ℕ} (h : l = k)
    (Φ : Euclidean d → ℂ) (x : Euclidean d) (v : Fin k → Euclidean d) :
    iteratedFDeriv ℝ l Φ x (v ∘ Fin.cast h) = iteratedFDeriv ℝ k Φ x v := by
  subst l
  rfl

/-- Group the slots of a derivative word by their coordinate and then use symmetry
of the smooth iterated derivative to rearrange those slots. -/
theorem isRadialKernel_iff (Φ : Euclidean d → ℂ) :
    IsRadialKernel Φ ↔ HardyMaximalSpec.IsFixedKernel Φ := by
  constructor
  · rintro ⟨hΦ, hI, hdecay⟩
    refine ⟨hΦ, hI, ?_⟩
    intro k a
    let α (j : Fin d) := Fintype.card {i : Fin k // a i = j}
    have horder : (∑ j, α j) = k := by
      simpa only [α, Fintype.card_sigma, Fintype.card_fin] using
        Fintype.card_congr (Equiv.sigmaFiberEquiv a)
    let fibers (j : Fin d) : Fin (α j) ≃ {i : Fin k // a i = j} :=
      Fintype.equivOfCardEq (Fintype.card_fin _)
    let slots : Fin (∑ j, α j) ≃ Fin k :=
      (finSigmaFinEquiv (n := α)).symm.trans
        ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaFiberEquiv a))
    let perm : Equiv.Perm (Fin k) := (finCongr horder.symm).trans slots
    let v (i : Fin k) : Euclidean d := EuclideanSpace.single (a i) 1
    have hperm (x : Euclidean d) :
        iteratedFDeriv ℝ k Φ x (v ∘ perm) = iteratedFDeriv ℝ k Φ x v := by
      have hp := P102.U4.partialWord_perm hΦ (perm.ofFn_comp_perm a)
      simpa only [P102.U4.partialWord_ofFn hΦ, P102.U4.coordinateVector,
        EuclideanSpace.basisFun_apply, Function.comp_def, v] using congrFun hp x
    have hpartial (x : Euclidean d) :
        coordinateDerivative α Φ x = HardyMaximalSpec.coordinatePartial a Φ x := by
      change iteratedFDeriv ℝ (∑ j, α j) Φ x _ = iteratedFDeriv ℝ k Φ x v
      calc
        _ = iteratedFDeriv ℝ (∑ j, α j) Φ x ((v ∘ perm) ∘ Fin.cast horder) := by
          congr 1
          funext i
          change EuclideanSpace.single ((finSigmaFinEquiv (n := α)).symm i).1 1 =
            EuclideanSpace.single (a (perm (Fin.cast horder i))) 1
          have hi : perm (Fin.cast horder i) = slots i := by
            simp [perm, finCongr_apply]
          rw [hi]
          exact congrArg (fun j : Fin d => EuclideanSpace.single j (1 : ℝ))
            (fibers _ ((finSigmaFinEquiv (n := α)).symm i).2).property.symm
        _ = iteratedFDeriv ℝ k Φ x (v ∘ perm) := iteratedFDeriv_cast horder Φ x _
        _ = _ := hperm x
    obtain ⟨C, hC, hbound⟩ := hdecay α
    refine ⟨C, hC, fun x => ?_⟩
    simpa only [hpartial, horder] using hbound x
  · rintro ⟨hΦ, hI, hdecay⟩
    refine ⟨hΦ, hI, ?_⟩
    intro α
    exact hdecay (∑ j, α j) (fun i => ((finSigmaFinEquiv (n := α)).symm i).1)

theorem convolve_dilate_apply (Φ f : Euclidean d → ℂ) (t : ℝ) (x : Euclidean d) :
    convolve (dilate t Φ) f x = ∫ y, ((t ^ d)⁻¹ • Φ (t⁻¹ • (x - y))) * f y :=
  convolution_eq_swap (L := ContinuousLinearMap.mul ℂ ℂ)

theorem radial_congr_ae (Φ : Euclidean d → ℂ) {f g : Euclidean d → ℂ}
    (hfg : f =ᵐ[volume] g) : radial Φ f = radial Φ g :=
  HardyFixedMaximal.radial_congr_ae Φ hfg

private theorem continuousAt_scale_convolution (Φ f : Euclidean d → ℂ)
    (hΦ : IsRadialKernel Φ) (hf : Integrable f) (x : Euclidean d) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ => convolve (dilate s Φ) f x) t := by
  have hK := (isRadialKernel_iff Φ).mp hΦ
  obtain ⟨C, hC⟩ := ExpandedFA.PartIV.HardyMaximal.kernel_bounded Φ hK
  simp_rw [convolve_dilate_apply]
  refine continuousAt_of_dominated (bound := fun y => (((t / 2) ^ d)⁻¹ * C) * ‖f y‖)
    ?_ ?_ (hf.norm.const_mul _) ?_
  · exact Eventually.of_forall fun s =>
      ((show Continuous fun y : Euclidean d => (s ^ d)⁻¹ • Φ (s⁻¹ • (x - y)) by
        have := hK.1.continuous
        fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · filter_upwards [eventually_gt_nhds (show t / 2 < t by linarith)] with s hs
    have hspos : 0 < s := (half_pos ht).trans hs
    have hsbound : ‖(s ^ d)⁻¹‖ ≤ ((t / 2) ^ d)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hs.le _)
    exact Eventually.of_forall fun y => by
      rw [norm_mul, norm_smul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hsbound (hC (Set.mem_range_self _)) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
  · refine Eventually.of_forall fun y => ?_
    have hp : t ^ d ≠ 0 := pow_ne_zero _ ht.ne'
    have ht' : t ≠ 0 := ht.ne'
    have := hK.1.continuous
    fun_prop

theorem continuous_scale_convolution (Φ f : Euclidean d → ℂ)
    (hΦ : IsRadialKernel Φ) (hf : Integrable f) (x : Euclidean d) :
    ContinuousOn (fun t : ℝ => convolve (dilate t Φ) f x) (Set.Ioi 0) :=
  fun _ ht => (continuousAt_scale_convolution Φ f hΦ hf x ht).continuousWithinAt

theorem radial_eq_rat_sup (Φ f : Euclidean d → ℂ)
    (hΦ : IsRadialKernel Φ) (hf : Integrable f) (x : Euclidean d) :
    radial Φ f x =
      ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal ‖convolve (dilate (q.val : ℝ) Φ) f x‖ := by
  change (⨆ t : HardyMaximalSpec.Scale, ENNReal.ofReal ‖convolve (dilate t.val Φ) f x‖) = _
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun q => ?_)
  · obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto t.val
    have hpos (n : ℕ) : 0 < u n := by exact_mod_cast t.property.trans (hu n)
    have hcont := continuousAt_scale_convolution Φ f hΦ hf x t.property
    exact le_of_tendsto
      ((ENNReal.continuous_ofReal.continuousAt.comp hcont.norm).tendsto.comp hlim)
      (Eventually.of_forall fun n => le_iSup
        (fun q : {q : ℚ // 0 < q} => ENNReal.ofReal ‖convolve (dilate (q.val : ℝ) Φ) f x‖)
        ⟨u n, hpos n⟩)
  · exact le_iSup (fun t : HardyMaximalSpec.Scale =>
      ENNReal.ofReal ‖convolve (dilate t.val Φ) f x‖)
      ⟨(q.val : ℝ), by exact_mod_cast q.property⟩

theorem measurable_radial (Φ f : Euclidean d → ℂ)
    (hΦ : IsRadialKernel Φ) (hf : Integrable f) : Measurable (radial Φ f) := by
  have hK := (isRadialKernel_iff Φ).mp hΦ
  have heq : radial Φ f = fun x =>
      ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal ‖convolve (dilate (q.val : ℝ) Φ) f x‖ :=
    funext (radial_eq_rat_sup Φ f hΦ hf)
  rw [heq]
  exact Measurable.iSup fun q => (ENNReal.continuous_ofReal.comp
    (ExpandedFA.PartIV.HardyMaximal.scaled_convolution_continuous Φ f hK.1.continuous
      (ExpandedFA.PartIV.HardyMaximal.kernel_bounded Φ hK) hf (q.val : ℝ)).norm).measurable

private theorem classes_characterization (Φ : Euclidean d → ℂ)
    (h : ExpandedFA.PartIV.HardyFixedMaximalSpec.KernelCharacterization Φ) :
    Specs.AN06.Hardy.KernelCharacterization Φ := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun f => ?_⟩
  have hf : Integrable (f : Euclidean d → ℂ) := MeasureTheory.L1.integrable_coeFn f
  have hclass := h f hf
  rw [Integrable.toL1_coeFn] at hclass
  exact hclass

theorem radial_characterization (hd : 0 < d) (Φ : Euclidean d → ℂ) (hΦ : IsRadialKernel Φ) :
    Specs.AN06.Hardy.KernelCharacterization Φ :=
  classes_characterization Φ (HardyFixedMaximal.characterization hd Φ ((isRadialKernel_iff Φ).mp hΦ))

theorem schwartz_radial_characterization (hd : 0 < d) (Φ : Schwartz d)
    (hΦ : (∫ x, Φ x) ≠ 0) :
    IsRadialKernel (Φ : Euclidean d → ℂ) ∧
      Specs.AN06.Hardy.KernelCharacterization (Φ : Euclidean d → ℂ) :=
  ⟨(isRadialKernel_iff Φ).mpr (HardyFixedMaximal.schwartz_kernels Φ hΦ),
    classes_characterization Φ (HardyFixedMaximal.schwartz_characterization hd Φ hΦ)⟩

abbrev heatKernel : Specs.AN06.Hardy.heatKernelType := HardyFixedMaximalSpec.heatKernel ℂ
abbrev poissonProfile : Specs.AN06.Hardy.poissonProfileType := HardyFixedMaximalSpec.poissonProfile
abbrev poissonConstant : Specs.AN06.Hardy.poissonConstantType := HardyFixedMaximalSpec.poissonConstant
abbrev poissonKernel : Specs.AN06.Hardy.poissonKernelType := HardyFixedMaximalSpec.poissonKernel ℂ

theorem heat_kernel_example (hd : 0 < d) :
    (∫ x, heatKernel d x) = 1 ∧ IsRadialKernel (heatKernel d) ∧
      Specs.AN06.Hardy.KernelCharacterization (heatKernel d) := by
  obtain ⟨hI, hK, hC⟩ := HardyFixedMaximal.heat_kernel_example (𝕜 := ℂ) hd
  exact ⟨hI, (isRadialKernel_iff _).mpr hK, classes_characterization _ hC⟩

theorem poisson_kernel_example (hd : 0 < d) :
    0 < poissonConstant d ∧ (∫ x, poissonKernel d x) = 1 ∧
      IsRadialKernel (poissonKernel d) ∧
      Specs.AN06.Hardy.KernelCharacterization (poissonKernel d) := by
  obtain ⟨hpos, hI, hK, hC⟩ := HardyFixedMaximal.poisson_kernel_example (𝕜 := ℂ) hd
  exact ⟨hpos, hI, (isRadialKernel_iff _).mpr hK, classes_characterization _ hC⟩

end

end AN06.Hardy
