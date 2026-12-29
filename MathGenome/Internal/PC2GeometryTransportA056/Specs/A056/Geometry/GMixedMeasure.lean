import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_05
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

noncomputable section
open MeasureTheory
universe u
namespace A056.Geometry

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℕ}

def mixedAreaMeasure (P : Fin m → ConvexBody V) : FiniteMeasure (Metric.sphere (0 : V) 1) :=
  Classical.epsilon fun μ : FiniteMeasure (Metric.sphere (0 : V) 1) =>
    ∀ L : ConvexBody V, ((m + 1 : ℕ) : ℝ) * mixedVolume (Fin.cons L P) =
      ∫ x, bodySupport L x.val ∂(μ : Measure (Metric.sphere (0 : V) 1))

namespace GMixedMeasureSpec
def measureType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℕ},
    (Fin m → ConvexBody V) → FiniteMeasure (Metric.sphere (0 : V) 1)
def measureValue (P : Fin m → ConvexBody V) : FiniteMeasure (Metric.sphere (0 : V) 1) :=
  Classical.epsilon fun μ : FiniteMeasure (Metric.sphere (0 : V) 1) =>
    ∀ L : ConvexBody V, ((m + 1 : ℕ) : ℝ) * mixedVolume (Fin.cons L P) =
      ∫ x, bodySupport L x.val ∂(μ : Measure (Metric.sphere (0 : V) 1))

def mixedAreaMeasure_iff : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (P : Fin m → ConvexBody V) (μ : FiniteMeasure (Metric.sphere (0 : V) 1)),
      μ = mixedAreaMeasure P ↔ ∀ L : ConvexBody V,
        ((m + 1 : ℕ) : ℝ) * mixedVolume (Fin.cons L P) =
          ∫ x, bodySupport L x.val ∂(μ : Measure (Metric.sphere (0 : V) 1))

def mixedAreaMeasure_poly : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ P : Fin m → ConvexBody V, (∀ i, IsPolytope (P i : Set V)) →
    (interior ((∑ i, P i : ConvexBody V) : Set V)).Nonempty →
    ∃ F : (w : facetNormals (∑ i, P i)) → Fin m → ConvexBody (ℝ ∙ (w : V))ᗮ,
      (∀ (w : facetNormals (∑ i, P i)) i, (F w i : Set (ℝ ∙ (w : V))ᗮ) = translatedFace (P i) w w.property.1) ∧
      (mixedAreaMeasure P : Measure (Metric.sphere (0 : V) 1)) =
        ∑ᶠ w : facetNormals (∑ i, P i), ENNReal.ofReal (mixedVolume (F w)) •
          Measure.dirac (⟨w.val, by simpa [Metric.mem_sphere] using w.property.1⟩ :
            Metric.sphere (0 : V) 1)

def continuous_mixedAreaMeasure : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    Continuous (mixedAreaMeasure : (Fin m → ConvexBody V) → FiniteMeasure (Metric.sphere (0 : V) 1))

end GMixedMeasureSpec
end A056.Geometry
