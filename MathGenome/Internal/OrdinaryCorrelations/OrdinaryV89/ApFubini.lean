import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFubini

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace OrdinaryV89.ApFubini

theorem productRectangle : Spec.ProductRectangle := by
  intro X Y mX mY μ ν hμ hν A B _ _
  exact Measure.prod_prod A B

theorem productSections : Spec.ProductSections := by
  intro X Y mX mY μ ν hμ hν S hS
  exact ⟨fun _ => measurable_prodMk_left hS, fun _ => measurable_prodMk_right hS,
    measurable_measure_prodMk_left hS, measurable_measure_prodMk_right hS,
    Measure.prod_apply hS, Measure.prod_apply_symm hS⟩

theorem tonelli : Spec.Tonelli := by
  intro X Y mX mY μ ν hμ hν f hf
  exact ⟨hf.lintegral_prod_right', hf.lintegral_prod_left',
    lintegral_prod f hf.aemeasurable, lintegral_prod_symm f hf.aemeasurable⟩

theorem fubini : Spec.Fubini := by
  intro X Y E mX mY nE rE cE μ ν hμ hν f hf
  exact ⟨hf.prod_right_ae, hf.prod_left_ae, hf.integral_prod_left, hf.integral_prod_right,
    integral_prod f hf, integral_prod_symm f hf⟩

theorem completedProductSections : Spec.CompletedProductSections := by
  intro X Y mX mY μ ν hμ hν S hS
  obtain ⟨T, hT, hST⟩ := hS
  have hleft : ∀ᵐ x ∂μ, (Prod.mk x ⁻¹' S) =ᵐ[ν] (Prod.mk x ⁻¹' T) :=
    Measure.ae_ae_of_ae_prod hST
  have hright : ∀ᵐ y ∂ν, ((fun x => (x, y)) ⁻¹' S) =ᵐ[μ] ((fun x => (x, y)) ⁻¹' T) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hST)
  have hν_eq : (fun x => ν (Prod.mk x ⁻¹' S)) =ᵐ[μ] fun x => ν (Prod.mk x ⁻¹' T) :=
    hleft.mono fun _ hx => measure_congr hx
  have hμ_eq : (fun y => μ ((fun x => (x, y)) ⁻¹' S)) =ᵐ[ν]
      fun y => μ ((fun x => (x, y)) ⁻¹' T) :=
    hright.mono fun _ hy => measure_congr hy
  obtain ⟨_, _, hνT, hμT, hleftT, hrightT⟩ := productSections μ ν T hT
  refine ⟨⟨T, hT, hST, hleft, hright⟩, hνT.aemeasurable.congr hν_eq.symm,
    hμT.aemeasurable.congr hμ_eq.symm, ?_, ?_⟩
  · rw [Measure.completion_apply, measure_congr hST, lintegral_congr_ae hν_eq]
    exact hleftT
  · rw [Measure.completion_apply, measure_congr hST, lintegral_congr_ae hμ_eq]
    exact hrightT

section Completion

variable {X : Type*} [mX : MeasurableSpace X] (μ : Measure X)

private theorem le_completion : mX ≤ inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ)) :=
  fun _ hs => hs.nullMeasurableSet

private theorem trim_completion : (Measure.trim (α := X) μ.completion (le_completion μ)) = μ := by
  apply Measure.ext
  intro S hS
  exact trim_measurableSet_eq (α := X) (μ := μ.completion) (le_completion μ) hS

private theorem aemeasurable_of_completion {f : X → ℝ≥0∞}
    (hf : AEMeasurable (α := NullMeasurableSpace X μ) f μ.completion) :
    AEMeasurable (α := X) f μ := by
  have hnull : NullMeasurable (α := X) (hf.mk f) μ := hf.measurable_mk
  exact (hnull.congr hf.ae_eq_mk.symm).aemeasurable

private theorem lintegral_completion {f : X → ℝ≥0∞}
    (hf : AEMeasurable (α := X) f μ) : (∫⁻ x, f x ∂μ.completion) = ∫⁻ x, f x ∂μ := by
  have h := lintegral_trim_ae (α := X) (le_completion μ) (μ := μ.completion)
    (f := f) (by simpa only [trim_completion] using hf)
  rw [trim_completion] at h
  exact h.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
private theorem integrable_of_completion {f : X → E}
    (hf : Integrable (α := NullMeasurableSpace X μ) f μ.completion) : Integrable f μ := by
  have hfmeas := hf.aestronglyMeasurable
  obtain ⟨T, hT, hfT⟩ := hfmeas.isSeparable_ae_range
  have hnull_mk : NullMeasurable (α := X) (hfmeas.mk f) μ :=
    hfmeas.stronglyMeasurable_mk.measurable
  have hnull := hnull_mk.congr hfmeas.ae_eq_mk.symm
  have hfm : AEStronglyMeasurable (α := X) f μ :=
    aestronglyMeasurable_iff_nullMeasurable_separable.mpr ⟨hnull, T, hT, hfT⟩
  refine ⟨hfm, ?_⟩
  change (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞
  rw [← lintegral_completion μ hfm.enorm]
  exact hf.hasFiniteIntegral

omit [MeasurableSpace E] [BorelSpace E] in
private theorem integral_completion {f : X → E}
    (hf : Integrable f μ) : (∫ x, f x ∂μ.completion) = ∫ x, f x ∂μ := by
  have h := integral_trim_ae (β := X) (le_completion μ) (μ := μ.completion)
    (f := f) (by simpa only [trim_completion] using hf.aestronglyMeasurable)
  rw [trim_completion] at h
  exact h

end Completion

theorem completedTonelli : Spec.CompletedTonelli := by
  intro X Y mX mY μ ν hμ hν f hf
  have hf' := aemeasurable_of_completion (μ.prod ν) hf
  rw [lintegral_completion (μ.prod ν) hf']
  exact ⟨lintegral_prod f hf', lintegral_prod_symm f hf'⟩

theorem completedFubini : Spec.CompletedFubini := by
  intro X Y E mX mY nE rE cE mE bE μ ν hμ hν f hf
  have hf' := integrable_of_completion (μ.prod ν) hf
  rw [integral_completion (μ.prod ν) hf']
  exact ⟨hf'.prod_right_ae, hf'.prod_left_ae, integral_prod f hf', integral_prod_symm f hf'⟩

theorem kernelRectangle : Spec.KernelRectangle := by
  intro X Y mX mY μ hμ κ hκ A B hA hB
  exact Measure.compProd_apply_prod hA hB

theorem kernelSections : Spec.KernelSections := by
  intro X Y mX mY μ hμ κ hκ S hS
  exact ⟨fun _ => measurable_prodMk_left hS, Kernel.measurable_kernel_prodMk_left hS,
    Measure.compProd_apply hS⟩

theorem kernelTonelli : Spec.KernelTonelli := by
  intro X Y mX mY μ hμ κ hκ f hf
  exact ⟨hf.lintegral_kernel_prod_right', Measure.lintegral_compProd hf⟩

theorem kernelFubini : Spec.KernelFubini := by
  intro X Y E mX mY nE rE cE μ hμ κ hκ f hf
  have hfiber := ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).1
  refine ⟨hfiber, ?_, Measure.integral_compProd hf⟩
  simpa only [Kernel.const_apply, Kernel.prodMkLeft_apply] using
    (Integrable.integral_compProd hf)

theorem completedKernelSections : Spec.CompletedKernelSections := by
  intro X Y mX mY μ hμ κ hκ S hS
  obtain ⟨T, hT, hST⟩ := hS
  have hfiber : ∀ᵐ x ∂μ, (Prod.mk x ⁻¹' S) =ᵐ[κ x] (Prod.mk x ⁻¹' T) :=
    Measure.ae_ae_of_ae_compProd hST
  have hmass : (fun x => κ x (Prod.mk x ⁻¹' S)) =ᵐ[μ] fun x => κ x (Prod.mk x ⁻¹' T) :=
    hfiber.mono fun _ hx => measure_congr hx
  obtain ⟨_, hmeas, hval⟩ := kernelSections μ κ T hT
  refine ⟨⟨T, hT, hST, hfiber⟩, hmeas.aemeasurable.congr hmass.symm, ?_⟩
  rw [Measure.completion_apply, measure_congr hST, lintegral_congr_ae hmass]
  exact hval

theorem completedKernelTonelli : Spec.CompletedKernelTonelli := by
  intro X Y mX mY μ hμ κ hκ f hf
  have hf' := aemeasurable_of_completion (μ ⊗ₘ κ) hf
  rw [lintegral_completion (μ ⊗ₘ κ) hf']
  calc
    (∫⁻ z, f z ∂(μ ⊗ₘ κ)) = ∫⁻ z, hf'.mk f z ∂(μ ⊗ₘ κ) :=
      lintegral_congr_ae hf'.ae_eq_mk
    _ = ∫⁻ x, ∫⁻ y, hf'.mk f (x, y) ∂(κ x) ∂μ :=
      Measure.lintegral_compProd hf'.measurable_mk
    _ = ∫⁻ x, ∫⁻ y, f (x, y) ∂(κ x) ∂μ :=
      lintegral_congr_ae <|
        (Measure.ae_ae_of_ae_compProd hf'.ae_eq_mk.symm).mono fun _ hx => lintegral_congr_ae hx

theorem completedKernelFubini : Spec.CompletedKernelFubini := by
  intro X Y E mX mY nE rE cE mE bE μ hμ κ hκ f hf
  have hf' := integrable_of_completion (μ ⊗ₘ κ) hf
  rw [integral_completion (μ ⊗ₘ κ) hf']
  exact ⟨((Measure.integrable_compProd_iff hf'.aestronglyMeasurable).mp hf').1,
    Measure.integral_compProd hf'⟩

end OrdinaryV89.ApFubini
