import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.ApFubini.Spec

/-! Product integration and ordered kernel integration (paper.tex, 5306–5316). -/

def ProductRectangle : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
    (μ.prod ν) (A ×ˢ B) = μ A * ν B

def ProductSections : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (S : Set (X × Y)), MeasurableSet S →
    (∀ x, MeasurableSet (Prod.mk x ⁻¹' S)) ∧
    (∀ y, MeasurableSet ((fun x => (x, y)) ⁻¹' S)) ∧
    Measurable (fun x => ν (Prod.mk x ⁻¹' S)) ∧
    Measurable (fun y => μ ((fun x => (x, y)) ⁻¹' S)) ∧
    (μ.prod ν) S = (∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂μ) ∧
    (μ.prod ν) S = (∫⁻ y, μ ((fun x => (x, y)) ⁻¹' S) ∂ν)

def Tonelli : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f : X × Y → ℝ≥0∞), Measurable f →
    Measurable (fun x => ∫⁻ y, f (x, y) ∂ν) ∧
    Measurable (fun y => ∫⁻ x, f (x, y) ∂μ) ∧
    (∫⁻ z, f z ∂(μ.prod ν)) = (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂(μ.prod ν)) = (∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν)

def Fubini : Prop :=
  ∀ {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f : X × Y → E), Integrable f (μ.prod ν) →
    (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ) ∧
    Integrable (fun x => ∫ y, f (x, y) ∂ν) μ ∧
    Integrable (fun y => ∫ x, f (x, y) ∂μ) ν ∧
    (∫ z, f z ∂(μ.prod ν)) = (∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
    (∫ z, f z ∂(μ.prod ν)) = (∫ y, ∫ x, f (x, y) ∂μ ∂ν)

-- A null measurable set is precisely a measurable set in the completion.
def CompletedProductSections : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (S : Set (X × Y)), NullMeasurableSet S (μ.prod ν) →
    (∃ T : Set (X × Y), MeasurableSet T ∧ S =ᵐ[μ.prod ν] T ∧
      (∀ᵐ x ∂μ, (Prod.mk x ⁻¹' S) =ᵐ[ν] (Prod.mk x ⁻¹' T)) ∧
      (∀ᵐ y ∂ν, ((fun x => (x, y)) ⁻¹' S) =ᵐ[μ] ((fun x => (x, y)) ⁻¹' T))) ∧
    AEMeasurable (fun x => ν (Prod.mk x ⁻¹' S)) μ ∧
    AEMeasurable (fun y => μ ((fun x => (x, y)) ⁻¹' S)) ν ∧
    (μ.prod ν).completion S = (∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂μ) ∧
    (μ.prod ν).completion S = (∫⁻ y, μ ((fun x => (x, y)) ⁻¹' S) ∂ν)

def CompletedTonelli : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f : NullMeasurableSpace (X × Y) (μ.prod ν) → ℝ≥0∞),
    AEMeasurable f (μ.prod ν).completion →
    (∫⁻ z, f z ∂(μ.prod ν).completion) = (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂(μ.prod ν).completion) = (∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν)

def CompletedFubini : Prop :=
  ∀ {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f : NullMeasurableSpace (X × Y) (μ.prod ν) → E),
    Integrable f (μ.prod ν).completion →
    (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ) ∧
    (∫ z, f z ∂(μ.prod ν).completion) = (∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
    (∫ z, f z ∂(μ.prod ν).completion) = (∫ y, ∫ x, f (x, y) ∂μ ∂ν)

def KernelRectangle : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
    (μ ⊗ₘ κ) (A ×ˢ B) = ∫⁻ x in A, κ x B ∂μ

def KernelSections : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (S : Set (X × Y)), MeasurableSet S →
    (∀ x, MeasurableSet (Prod.mk x ⁻¹' S)) ∧
    Measurable (fun x => κ x (Prod.mk x ⁻¹' S)) ∧
    (μ ⊗ₘ κ) S = ∫⁻ x, κ x (Prod.mk x ⁻¹' S) ∂μ

def KernelTonelli : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : X × Y → ℝ≥0∞), Measurable f →
    Measurable (fun x => ∫⁻ y, f (x, y) ∂(κ x)) ∧
    (∫⁻ z, f z ∂(μ ⊗ₘ κ)) = ∫⁻ x, ∫⁻ y, f (x, y) ∂(κ x) ∂μ

def KernelFubini : Prop :=
  ∀ {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : X × Y → E), Integrable f (μ ⊗ₘ κ) →
    (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) (κ x)) ∧
    Integrable (fun x => ∫ y, f (x, y) ∂(κ x)) μ ∧
    (∫ z, f z ∂(μ ⊗ₘ κ)) = ∫ x, ∫ y, f (x, y) ∂(κ x) ∂μ

def CompletedKernelSections : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (S : Set (X × Y)), NullMeasurableSet S (μ ⊗ₘ κ) →
    (∃ T : Set (X × Y), MeasurableSet T ∧ S =ᵐ[μ ⊗ₘ κ] T ∧
      (∀ᵐ x ∂μ, (Prod.mk x ⁻¹' S) =ᵐ[κ x] (Prod.mk x ⁻¹' T))) ∧
    AEMeasurable (fun x => κ x (Prod.mk x ⁻¹' S)) μ ∧
    (μ ⊗ₘ κ).completion S = ∫⁻ x, κ x (Prod.mk x ⁻¹' S) ∂μ

def CompletedKernelTonelli : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : NullMeasurableSpace (X × Y) (μ ⊗ₘ κ) → ℝ≥0∞),
    AEMeasurable f (μ ⊗ₘ κ).completion →
    (∫⁻ z, f z ∂(μ ⊗ₘ κ).completion) = ∫⁻ x, ∫⁻ y, f (x, y) ∂(κ x) ∂μ

def CompletedKernelFubini : Prop :=
  ∀ {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : NullMeasurableSpace (X × Y) (μ ⊗ₘ κ) → E), Integrable f (μ ⊗ₘ κ).completion →
    (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) (κ x)) ∧
    (∫ z, f z ∂(μ ⊗ₘ κ).completion) = ∫ x, ∫ y, f (x, y) ∂(κ x) ∂μ

end OrdinaryV89.ApFubini.Spec
