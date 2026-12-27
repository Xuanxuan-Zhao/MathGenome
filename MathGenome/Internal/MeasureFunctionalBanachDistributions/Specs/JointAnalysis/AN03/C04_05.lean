import MathGenome.Internal.ProbabilityFoundations.ProbabilityFoundations.Ch04.StandardBorel
import MathGenome.Internal.ProbabilityFoundations.ProbabilityFoundations.Ch04.KernelIntegration
import Mathlib.MeasureTheory.Measure.Complex

open MeasureTheory ProbabilityTheory ProbabilityFoundations.Ch04
open scoped ENNReal
universe u v

namespace Specs.JointAnalysis.AN03.C04_05

def kernelProductType :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T],
    Measure S → Kernel S T → Measure (S × T)

noncomputable def kernelProductValue : kernelProductType.{u,v} :=
  fun μ K => μ.compProd K

def family_iff : Prop :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T]
    (F : S → Measure T),
    ((∀ s, IsProbabilityMeasure (F s)) ∧
      ∀ B : Set T, MeasurableSet B → Measurable (fun s => F s B)) ↔
    ∃ K : Kernel S T, IsMarkovKernel K ∧ ∀ s, K s = F s

def standardBorel_iff : Prop :=
  ∀ (T : Type u) [MeasurableSpace T], IsStandardBorel T ↔ StandardBorelSpace T

def section_eval : Prop :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T]
    (K : Kernel S T) [IsMarkovKernel K] (A : Set (S × T)), MeasurableSet A →
    Measurable (fun s => K s {t | (s,t) ∈ A})

def product_laws : Prop :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) [IsProbabilityMeasure μ] (K : Kernel S T) [IsMarkovKernel K],
    IsProbabilityMeasure (kernelMeasure μ K) ∧
    ∀ A : Set (S × T), MeasurableSet A →
      kernelMeasure μ K A = ∫⁻ s, K s {t | (s,t) ∈ A} ∂μ

def tonelli : Prop :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) [IsProbabilityMeasure μ] (K : Kernel S T) [IsMarkovKernel K]
    (f : S × T → ℝ≥0∞), Measurable f →
    Measurable (fun s => ∫⁻ t, f (s,t) ∂K s) ∧
    (∫⁻ z, f z ∂kernelMeasure μ K) = ∫⁻ s, ∫⁻ t, f (s,t) ∂K s ∂μ

def fubini (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] : Prop :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) [IsProbabilityMeasure μ] (K : Kernel S T) [IsMarkovKernel K]
    (f : S × T → E), Measurable f → Integrable f (kernelMeasure μ K) →
    MeasurableSet {s | Integrable (fun t => f (s,t)) (K s)} ∧
    (∀ᵐ s ∂μ, Integrable (fun t => f (s,t)) (K s)) ∧
    (∀ s, ¬ Integrable (fun t => f (s,t)) (K s) → (∫ t, f (s,t) ∂K s) = 0) ∧
    Measurable (fun s => ∫ t, f (s,t) ∂K s) ∧
    (∀ s, ‖∫ t, f (s,t) ∂K s‖ ≤ ∫ t, ‖f (s,t)‖ ∂K s) ∧
    Integrable (fun s => ∫ t, f (s,t) ∂K s) μ ∧
    (∫ z, f z ∂kernelMeasure μ K) = ∫ s, ∫ t, f (s,t) ∂K s ∂μ

def real_fubini : Prop := fubini.{u,v} ℝ
def complex_fubini : Prop := fubini.{u,v} ℂ

end Specs.JointAnalysis.AN03.C04_05
