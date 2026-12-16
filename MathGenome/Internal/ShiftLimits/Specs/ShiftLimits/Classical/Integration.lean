import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDynkin
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFubini

/-! Appendix A, “Products”, in the adopted edition (paper.tex, lines 9256–9278). -/

namespace Specs.ShiftLimits.Classical.Integration

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u v w

def NestedDifference : Prop :=
  Specs.OrdinaryV89.ApDynkin.nestedDifference.{u}
def LeastDynkinSystem : Prop :=
  Specs.OrdinaryV89.ApDynkin.leastDynkinSystem.{u}
def DynkinSystemEqGenerated : Prop :=
  Specs.OrdinaryV89.ApDynkin.dynkinSystemEqGenerated.{u}
def FiniteMeasureUniqueness : Prop :=
  Specs.OrdinaryV89.ApDynkin.finiteMeasureUniqueness.{u}

def ProductRectangle : Prop :=
  OrdinaryV89.ApFubini.Spec.ProductRectangle.{u, v}
def ProductSections : Prop :=
  OrdinaryV89.ApFubini.Spec.ProductSections.{u, v}

def Tonelli : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f : X × Y → ℝ≥0∞), Measurable f →
    (∀ x, Measurable (fun y => f (x, y))) ∧
    (∀ y, Measurable (fun x => f (x, y))) ∧
    Measurable (fun x => ∫⁻ y, f (x, y) ∂ν) ∧
    Measurable (fun y => ∫⁻ x, f (x, y) ∂μ) ∧
    (∫⁻ z, f z ∂(μ.prod ν)) = (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂(μ.prod ν)) = (∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν)

def Fubini : Prop :=
  OrdinaryV89.ApFubini.Spec.Fubini.{u, v, w}

/-- A null change for the completed product is a null change in almost every section. -/
def ProductSectionsCongr : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f g : NullMeasurableSpace (X × Y) (μ.prod ν) → E),
    f =ᵐ[(μ.prod ν).completion] g →
    (∀ᵐ x ∂μ, (fun y => f (x, y)) =ᵐ[ν] (fun y => g (x, y))) ∧
    (∀ᵐ y ∂ν, (fun x => f (x, y)) =ᵐ[μ] (fun x => g (x, y)))

/-- Null measurable sets are the measurable sets of the completion. -/
def CompletedProductSections : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (S : Set (X × Y)), NullMeasurableSet S (μ.prod ν) →
    (∀ᵐ x ∂μ, NullMeasurableSet (Prod.mk x ⁻¹' S) ν) ∧
    (∀ᵐ y ∂ν, NullMeasurableSet ((fun x => (x, y)) ⁻¹' S) μ) ∧
    (∃ T : Set (X × Y), MeasurableSet T ∧ S =ᵐ[μ.prod ν] T ∧
      (∀ᵐ x ∂μ, (Prod.mk x ⁻¹' S) =ᵐ[ν] (Prod.mk x ⁻¹' T)) ∧
      (∀ᵐ y ∂ν, ((fun x => (x, y)) ⁻¹' S) =ᵐ[μ] ((fun x => (x, y)) ⁻¹' T))) ∧
    AEMeasurable (fun x => ν (Prod.mk x ⁻¹' S)) μ ∧
    AEMeasurable (fun y => μ ((fun x => (x, y)) ⁻¹' S)) ν ∧
    (μ.prod ν).completion S = (∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂μ) ∧
    (μ.prod ν).completion S = (∫⁻ y, μ ((fun x => (x, y)) ⁻¹' S) ∂ν)

def CompletedTonelli : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f : NullMeasurableSpace (X × Y) (μ.prod ν) → ℝ≥0∞),
    AEMeasurable f (μ.prod ν).completion →
    (∀ᵐ x ∂μ, AEMeasurable (fun y => f (x, y)) ν) ∧
    (∀ᵐ y ∂ν, AEMeasurable (fun x => f (x, y)) μ) ∧
    AEMeasurable (fun x => ∫⁻ y, f (x, y) ∂ν) μ ∧
    AEMeasurable (fun y => ∫⁻ x, f (x, y) ∂μ) ν ∧
    (∫⁻ z, f z ∂(μ.prod ν).completion) = (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂(μ.prod ν).completion) = (∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν)

def CompletedFubini : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f : NullMeasurableSpace (X × Y) (μ.prod ν) → E),
    Integrable f (μ.prod ν).completion →
    (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ) ∧
    Integrable (fun x => ∫ y, f (x, y) ∂ν) μ ∧
    Integrable (fun y => ∫ x, f (x, y) ∂μ) ν ∧
    (∫ z, f z ∂(μ.prod ν).completion) = (∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
    (∫ z, f z ∂(μ.prod ν).completion) = (∫ y, ∫ x, f (x, y) ∂μ ∂ν)

def KernelRectangle : Prop :=
  OrdinaryV89.ApFubini.Spec.KernelRectangle.{u, v}
def KernelSections : Prop :=
  OrdinaryV89.ApFubini.Spec.KernelSections.{u, v}

def KernelTonelli : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : X × Y → ℝ≥0∞), Measurable f →
    (∀ x, Measurable (fun y => f (x, y))) ∧
    Measurable (fun x => ∫⁻ y, f (x, y) ∂(κ x)) ∧
    (∫⁻ z, f z ∂(μ ⊗ₘ κ)) = ∫⁻ x, ∫⁻ y, f (x, y) ∂(κ x) ∂μ

def KernelFubini : Prop :=
  OrdinaryV89.ApFubini.Spec.KernelFubini.{u, v, w}

/-- The section null change is measured using the probability at its base point. -/
def KernelSectionsCongr : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f g : NullMeasurableSpace (X × Y) (μ ⊗ₘ κ) → E),
    f =ᵐ[(μ ⊗ₘ κ).completion] g →
    (∀ᵐ x ∂μ, (fun y => f (x, y)) =ᵐ[κ x] (fun y => g (x, y)))

def CompletedKernelSections : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (S : Set (X × Y)), NullMeasurableSet S (μ ⊗ₘ κ) →
    (∀ᵐ x ∂μ, NullMeasurableSet (Prod.mk x ⁻¹' S) (κ x)) ∧
    (∃ T : Set (X × Y), MeasurableSet T ∧ S =ᵐ[μ ⊗ₘ κ] T ∧
      (∀ᵐ x ∂μ, (Prod.mk x ⁻¹' S) =ᵐ[κ x] (Prod.mk x ⁻¹' T))) ∧
    AEMeasurable (fun x => κ x (Prod.mk x ⁻¹' S)) μ ∧
    (μ ⊗ₘ κ).completion S = ∫⁻ x, κ x (Prod.mk x ⁻¹' S) ∂μ

def CompletedKernelTonelli : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : NullMeasurableSpace (X × Y) (μ ⊗ₘ κ) → ℝ≥0∞),
    AEMeasurable f (μ ⊗ₘ κ).completion →
    (∀ᵐ x ∂μ, AEMeasurable (fun y => f (x, y)) (κ x)) ∧
    AEMeasurable (fun x => ∫⁻ y, f (x, y) ∂(κ x)) μ ∧
    (∫⁻ z, f z ∂(μ ⊗ₘ κ).completion) = ∫⁻ x, ∫⁻ y, f (x, y) ∂(κ x) ∂μ

def CompletedKernelFubini : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : NullMeasurableSpace (X × Y) (μ ⊗ₘ κ) → E),
    Integrable f (μ ⊗ₘ κ).completion →
    (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) (κ x)) ∧
    Integrable (fun x => ∫ y, f (x, y) ∂(κ x)) μ ∧
    (∫ z, f z ∂(μ ⊗ₘ κ).completion) = ∫ x, ∫ y, f (x, y) ∂(κ x) ∂μ

end Specs.ShiftLimits.Classical.Integration
