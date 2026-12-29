import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPoissonData

open MeasureTheory
open scoped ENNReal NNReal
namespace A056.D03_10Spec
universe u

def coverage : Prop :=
  ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ≥0} {η : Ω → PointConfig d}, IsHomogeneousPoisson P γ η →
    ∀ r : ℝ≥0,
      let p : ℝ≥0∞ := 1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (ω d).toReal * (r : ℝ)^d)))
      (∀ x : E d, P {w | x ∈ booleanCoverage (η w) r} = p) ∧
      (∀ W : Set (E d), MeasurableSet W → Bornology.IsBounded W →
        (∫⁻ w, euclideanVolume d (W ∩ booleanCoverage (η w) r) ∂P) =
          euclideanVolume d W * p)

end A056.D03_10Spec
