import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace A056.Geometry

noncomputable def cumulativeMass (I : Set ℝ) (f : ℝ → ℝ) (F y : ℝ) : ℝ :=
  (∫ z in Iic y, I.indicator f z) / F

noncomputable def normalizedMass (I : Set ℝ) (f : ℝ → ℝ) (F : ℝ) : Measure ℝ :=
  (volume.restrict I).withDensity (fun y => ENNReal.ofReal (f y / F))

/-- Endpoint limits are expressed by coinitiality and cofinality within I,
so that the same statement includes infinite endpoints. -/
def InverseMassSpec : Prop :=
  ∀ (I : Set ℝ) (f : ℝ → ℝ) (F : ℝ), IsOpen I → OrdConnected I → I.Nonempty →
    ContinuousOn f I → (∀ y ∈ I, 0 < f y) → IntegrableOn f I →
    (∫ y in I, f y) = F → 0 < F →
    ∃ x : ℝ → ℝ,
      MapsTo (cumulativeMass I f F) I (Ioo 0 1) ∧
      MapsTo x (Ioo 0 1) I ∧
      LeftInvOn x (cumulativeMass I f F) I ∧
      RightInvOn x (cumulativeMass I f F) (Ioo 0 1) ∧
      StrictMonoOn x (Ioo 0 1) ∧ x '' Ioo 0 1 = I ∧
      ContDiffOn ℝ 1 x (Ioo 0 1) ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt x (F / f (x t)) t) ∧
      (∀ y ∈ I, ∀ᶠ t in 𝓝[>] (0 : ℝ), x t < y) ∧
      (∀ y ∈ I, ∀ᶠ t in 𝓝[<] (1 : ℝ), y < x t) ∧
      MeasurePreserving x (volume.restrict (Ioo 0 1)) (normalizedMass I f F) ∧
      (∀ g : ℝ → ℝ, Integrable g (normalizedMass I f F) →
        (∫ t in Ioo 0 1, g (x t)) = ∫ y, g y ∂normalizedMass I f F) ∧
      (∀ g : ℝ → ℝ≥0∞, Measurable g →
        (∫⁻ t in Ioo 0 1, g (x t)) = ∫⁻ y, g y ∂normalizedMass I f F)

end A056.Geometry
