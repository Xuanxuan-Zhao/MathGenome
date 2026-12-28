import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Basic

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

namespace FourVolumeAnalysis.AN17

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def WeakIntervalDerivative (a b : ℝ) (p q : ℝ → E) : Prop :=
  ∀ φ : ℝ → E, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
    (∫ t in Ioo a b, (⟪p t, deriv φ t⟫_ℝ + ⟪q t, φ t⟫_ℝ)) = 0

def intervalPrimitiveSpec : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {a b : ℝ} {p q : ℝ → V}, a < b →
    LocallyIntegrableOn p (Ioo a b) → LocallyIntegrableOn q (Ioo a b) →
    WeakIntervalDerivative a b p q →
    (∀ c ∈ Ioo a b, ∃ k : V, ∀ᵐ x ∂volume.restrict (Ioo a b),
      p x = k + ∫ t in c..x, q t) ∧
    (IntervalIntegrable q volume a b → ∃ k : V,
      (∀ᵐ x ∂volume.restrict (Ioo a b), p x = k + ∫ t in a..x, q t) ∧
      AbsolutelyContinuousOnInterval (fun x => k + ∫ t in a..x, q t) a b) ∧
    (ContinuousOn p (Icc a b) → ContinuousOn q (Icc a b) →
      ContDiffOn ℝ 1 p (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt p (q x) (Icc a b) x)

end FourVolumeAnalysis.AN17
