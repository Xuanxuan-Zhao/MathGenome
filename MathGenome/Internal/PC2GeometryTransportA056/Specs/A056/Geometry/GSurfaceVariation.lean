import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedMeasure
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSteiner

open MeasureTheory
open scoped NNReal
universe u
namespace A056.Geometry.GSurfaceVariationSpec

def mixedAreaMeasure_symmetric : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (P : Fin m → ConvexBody V) (e : Equiv.Perm (Fin m)),
      mixedAreaMeasure (P ∘ e) = mixedAreaMeasure P

def mixedAreaMeasure_add : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (P : Fin m → ConvexBody V) (i : Fin m) (A B : ConvexBody V),
      mixedAreaMeasure (Function.update P i (A+B)) =
        mixedAreaMeasure (Function.update P i A) + mixedAreaMeasure (Function.update P i B)

def mixedAreaMeasure_smul : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (P : Fin m → ConvexBody V) (i : Fin m) (c : ℝ≥0),
      mixedAreaMeasure (Function.update P i ((c : ℝ) • P i)) = c • mixedAreaMeasure P

def mixedAreaMeasure_translate : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (P : Fin m → ConvexBody V) (Q : Fin m → ConvexBody V) (b : Fin m → V),
      (∀ i, (Q i : Set V) = (fun x => x + b i) '' (P i : Set V)) →
      mixedAreaMeasure Q = mixedAreaMeasure P

def mixedAreaMeasure_orthogonal : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (P : Fin m → ConvexBody V) (Q : Fin m → ConvexBody V) (e : V ≃ₗᵢ[ℝ] V),
      (∀ i, (Q i : Set V) = e '' (P i : Set V)) →
      (mixedAreaMeasure Q : Measure (Metric.sphere (0 : V) 1)) =
        Measure.map (fun x : (Metric.sphere (0 : V) 1) =>
          (⟨e x.val, by simpa [Metric.mem_sphere] using x.property⟩ : (Metric.sphere (0 : V) 1)))
          (mixedAreaMeasure P : Measure (Metric.sphere (0 : V) 1))

def mixedAreaMeasure_centroid : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (P : Fin m → ConvexBody V) ,
      (∫ x : (Metric.sphere (0 : V) 1), x.val ∂(mixedAreaMeasure P : Measure (Metric.sphere (0 : V) 1))) = 0

def surface_firstVariation : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (K L : ConvexBody V),
      HasDerivWithinAt (fun t : ℝ => volume.real ((K + t • L : ConvexBody V) : Set V))
        (∫ x : (Metric.sphere (0 : V) 1), bodySupport L x.val ∂(mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : V) 1))) (Set.Ici 0) 0

def surface_mass : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (K : ConvexBody V),
      (mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : V) 1)).real Set.univ = 2 * intrinsicVolume m K

def surface_poly : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (K : ConvexBody V), IsPolytope (K : Set V) →
      (interior (K : Set V)).Nonempty →
      (mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : V) 1)) =
        ∑ᶠ w : facetNormals K, ENNReal.ofReal (volume.real (translatedFace K w w.property.1)) •
          Measure.dirac (⟨w.val, by simpa [Metric.mem_sphere] using w.property.1⟩ : (Metric.sphere (0 : V) 1))

end A056.Geometry.GSurfaceVariationSpec
