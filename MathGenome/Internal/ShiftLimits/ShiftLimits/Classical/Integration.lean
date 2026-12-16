import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Integration
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDynkin
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFubini
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Classical.Integration

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

open private aemeasurable_of_completion integrable_of_completion
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFubini

open Specs.ShiftLimits.Classical.Integration

universe u v w

theorem nestedDifference : NestedDifference.{u} := OrdinaryV89.ApDynkin.nestedDifference

theorem leastDynkinSystem : LeastDynkinSystem.{u} := OrdinaryV89.ApDynkin.leastDynkinSystem

theorem dynkinSystemEqGenerated : DynkinSystemEqGenerated.{u} :=
  OrdinaryV89.ApDynkin.dynkinSystemEqGenerated

theorem finiteMeasureUniqueness : FiniteMeasureUniqueness.{u} :=
  OrdinaryV89.ApDynkin.finiteMeasureUniqueness

theorem productRectangle : ProductRectangle.{u, v} := OrdinaryV89.ApFubini.productRectangle

theorem productSections : ProductSections.{u, v} := OrdinaryV89.ApFubini.productSections

theorem tonelli : Tonelli.{u, v} := by
  intro X Y mX mY μ ν hμ hν f hf
  exact ⟨fun _ => hf.comp measurable_prodMk_left, fun _ => hf.comp measurable_prodMk_right,
    OrdinaryV89.ApFubini.tonelli μ ν f hf⟩

theorem fubini : Fubini.{u, v, w} := OrdinaryV89.ApFubini.fubini

theorem productSectionsCongr : ProductSectionsCongr.{u, v, w} := by
  intro X Y E mX mY μ ν hμ hν f g hfg
  have h : f =ᵐ[μ.prod ν] g := hfg
  exact ⟨Measure.ae_ae_of_ae_prod h, Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)⟩

theorem completedProductSections : CompletedProductSections.{u, v} := by
  intro X Y mX mY μ ν hμ hν S hS
  obtain ⟨hT, hrest⟩ := OrdinaryV89.ApFubini.completedProductSections μ ν S hS
  obtain ⟨T, hmeas, hST, hx, hy⟩ := hT
  exact ⟨hx.mono fun _ h => (measurable_prodMk_left hmeas).nullMeasurableSet.congr h.symm,
    hy.mono fun _ h => (measurable_prodMk_right hmeas).nullMeasurableSet.congr h.symm,
    ⟨T, hmeas, hST, hx, hy⟩, hrest⟩

theorem completedTonelli : CompletedTonelli.{u, v} := by
  intro X Y mX mY μ ν hμ hν f hf
  have hf' := aemeasurable_of_completion (μ.prod ν) hf
  obtain ⟨hx, hy⟩ := productSectionsCongr μ ν f (hf'.mk f) hf'.ae_eq_mk
  exact ⟨hx.mono fun _ h => (hf'.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr h.symm,
    hy.mono fun _ h => (hf'.measurable_mk.comp measurable_prodMk_right).aemeasurable.congr h.symm,
    hf'.lintegral_prod_right', hf'.lintegral_prod_left',
    OrdinaryV89.ApFubini.completedTonelli μ ν f hf⟩

theorem completedFubini : CompletedFubini.{u, v, w} := by
  intro X Y E mX mY nE rE cE μ ν hμ hν f hf
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hx, hy, hleft, hright⟩ := OrdinaryV89.ApFubini.completedFubini μ ν f hf
  have hf' := integrable_of_completion (μ.prod ν) hf
  exact ⟨hx, hy, hf'.integral_prod_left, hf'.integral_prod_right, hleft, hright⟩

theorem kernelRectangle : KernelRectangle.{u, v} := OrdinaryV89.ApFubini.kernelRectangle

theorem kernelSections : KernelSections.{u, v} := OrdinaryV89.ApFubini.kernelSections

theorem kernelTonelli : KernelTonelli.{u, v} := by
  intro X Y mX mY μ hμ κ hκ f hf
  exact ⟨fun _ => hf.comp measurable_prodMk_left, OrdinaryV89.ApFubini.kernelTonelli μ κ f hf⟩

theorem kernelFubini : KernelFubini.{u, v, w} := OrdinaryV89.ApFubini.kernelFubini

theorem kernelSectionsCongr : KernelSectionsCongr.{u, v, w} := by
  intro X Y E mX mY μ hμ κ hκ f g hfg
  have h : f =ᵐ[μ ⊗ₘ κ] g := hfg
  exact Measure.ae_ae_of_ae_compProd h

theorem completedKernelSections : CompletedKernelSections.{u, v} := by
  intro X Y mX mY μ hμ κ hκ S hS
  obtain ⟨hT, hrest⟩ := OrdinaryV89.ApFubini.completedKernelSections μ κ S hS
  obtain ⟨T, hmeas, hST, hx⟩ := hT
  exact ⟨hx.mono fun _ h => (measurable_prodMk_left hmeas).nullMeasurableSet.congr h.symm,
    ⟨T, hmeas, hST, hx⟩, hrest⟩

theorem completedKernelTonelli : CompletedKernelTonelli.{u, v} := by
  intro X Y mX mY μ hμ κ hκ f hf
  have hf' := aemeasurable_of_completion (μ ⊗ₘ κ) hf
  have hx := kernelSectionsCongr μ κ f (hf'.mk f) hf'.ae_eq_mk
  have hinner : (fun x => ∫⁻ y, f (x, y) ∂(κ x)) =ᵐ[μ]
      (fun x => ∫⁻ y, hf'.mk f (x, y) ∂(κ x)) :=
    hx.mono fun _ h => lintegral_congr_ae h
  exact ⟨hx.mono fun _ h => (hf'.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr h.symm,
    hf'.measurable_mk.lintegral_kernel_prod_right'.aemeasurable.congr hinner.symm,
    OrdinaryV89.ApFubini.completedKernelTonelli μ κ f hf⟩

theorem completedKernelFubini : CompletedKernelFubini.{u, v, w} := by
  intro X Y E mX mY nE rE cE μ hμ κ hκ f hf
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hx, hval⟩ := OrdinaryV89.ApFubini.completedKernelFubini μ κ f hf
  have hf' := integrable_of_completion (μ ⊗ₘ κ) hf
  exact ⟨hx, (OrdinaryV89.ApFubini.kernelFubini μ κ f hf').2.1, hval⟩

end ShiftLimits.Classical.Integration
