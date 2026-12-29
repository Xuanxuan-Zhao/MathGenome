import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPoissonData
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace A056.GPoissonSampleSpec
universe u

def partition_ext : Prop :=
  ∀ {d : ℕ} {W : Set (E d)}, MeasurableSet W →
    ∀ (P Q : Measure (Measure (E d))), IsProbabilityMeasure P → IsProbabilityMeasure Q →
    (∀ (n : ℕ) (A : Fin n → Set (E d)), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) → (⋃ i, A i) = W →
      P.map (fun μ i => μ (A i)) = Q.map (fun μ i => μ (A i))) →
    P.map (fun μ => μ.restrict W) = Q.map (fun μ => μ.restrict W)

def conditional_multinomial : Prop :=
  ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0}
    {η : Ω → PointConfig d}, IsHomogeneousPoisson P γ η →
    ∀ {W : Set (E d)}, MeasurableSet W → Bornology.IsBounded W →
    0 < γ * (euclideanVolume d W).toNNReal →
    ∀ (m n : ℕ) (A : Fin n → Set (E d)), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) → (⋃ i, A i) = W →
      ∀ k : Fin n → ℕ,
      (ProbabilityTheory.cond P {w | pointCount (η w) W = m}).real
        {w | ∀ i, pointCount (η w) (A i) = k i} =
      if ∑ i, k i = m then
        (m.factorial : ℝ) * ∏ i,
          (((euclideanVolume d).real (A i) / (euclideanVolume d).real W) ^ k i /
            (k i).factorial)
      else 0

def conditional_sample : Prop :=
  ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0}
    {η : Ω → PointConfig d}, IsHomogeneousPoisson P γ η →
    ∀ {W : Set (E d)}, MeasurableSet W → Bornology.IsBounded W →
    0 < γ * (euclideanVolume d W).toNNReal →
    ∀ m : ℕ, P {w | pointCount (η w) W = m} ≠ 0 ∧
    HasLaw (fun w => (η w).val.restrict W)
      ((Measure.pi (fun _ : Fin m => ProbabilityTheory.cond (euclideanVolume d) W)).map
        (fun x => ∑ i, Measure.dirac (x i)))
      (ProbabilityTheory.cond P {w | pointCount (η w) W = m})

def poisson_simple : Prop :=
  ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0}
    {η : Ω → PointConfig d}, IsHomogeneousPoisson P γ η →
    ∀ᵐ w ∂P, ∀ x : E d, (η w).val {x} ≤ 1

def factorial_moment : Prop :=
  ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0}
    {η : Ω → PointConfig d}, IsHomogeneousPoisson P γ η →
    ∀ {W : Set (E d)}, MeasurableSet W → Bornology.IsBounded W →
    (∫⁻ w, (pointCount (η w) W : ℝ≥0∞) * ↑(pointCount (η w) W - 1) ∂P) =
      ((γ : ℝ≥0∞) * euclideanVolume d W)^2
end A056.GPoissonSampleSpec
