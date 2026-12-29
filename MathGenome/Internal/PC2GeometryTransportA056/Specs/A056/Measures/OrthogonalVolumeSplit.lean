import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace A056.OrthogonalVolumeSplitSpec

def add_preserving : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U V : Submodule ℝ X), V = Uᗮ →
    MeasurePreserving (fun p : U × V => (p.1 : X) + (p.2 : X))
      ((volume : Measure U).prod (volume : Measure V)) volume

def affine_preserving : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U V : Submodule ℝ X), V = Uᗮ → ∀ a : X,
    MeasurePreserving (fun p : U × V => a + ((p.1 : X) + (p.2 : X)))
      ((volume : Measure U).prod (volume : Measure V)) volume

def tonelli : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U V : Submodule ℝ X), V = Uᗮ → ∀ (a : X) (f : X → ℝ≥0∞),
    AEMeasurable f volume →
    AEMeasurable (fun u : U => ∫⁻ v : V, f (a + ((u : X) + (v : X)))) volume ∧
    (∫⁻ x, f x) = ∫⁻ u : U, ∫⁻ v : V, f (a + ((u : X) + (v : X)))

def fubini : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U V : Submodule ℝ X), V = Uᗮ → ∀ (a : X)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : X → Y), Integrable f →
    (∀ᵐ u : U, Integrable (fun v : V => f (a + ((u : X) + (v : X))))) ∧
    Integrable (fun u : U => ∫ v : V, f (a + ((u : X) + (v : X)))) ∧
    (∫ x, f x) = ∫ u : U, ∫ v : V, f (a + ((u : X) + (v : X)))

def null_sections : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U V : Submodule ℝ X), V = Uᗮ → ∀ (a : X) (s : Set X),
    volume s = 0 → ∀ᵐ u : U, volume {v : V | a + ((u : X) + (v : X)) ∈ s} = 0

def completed_sections : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U V : Submodule ℝ X), V = Uᗮ → ∀ (a : X) (s : Set X),
    NullMeasurableSet s volume →
    (∀ᵐ u : U, NullMeasurableSet {v : V | a + ((u : X) + (v : X)) ∈ s} volume) ∧
    AEMeasurable (fun u : U => volume {v : V | a + ((u : X) + (v : X)) ∈ s}) volume ∧
    volume s = ∫⁻ u : U, volume {v : V | a + ((u : X) + (v : X)) ∈ s}

end A056.OrthogonalVolumeSplitSpec
