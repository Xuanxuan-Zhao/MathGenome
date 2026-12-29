import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace Pointwise
namespace A056.Geometry.GOrthogonalSlicesSpec

def volume_sections : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U : Submodule ℝ X) (a : X) (S : Set X), NullMeasurableSet S volume →
    volume S = ∫⁻ y : Uᗮ, volume {x : U | a + ((y : X) + (x : X)) ∈ S}

def lintegral_sections : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U : Submodule ℝ X) (a : X) (f : X → ℝ≥0∞), AEMeasurable f volume →
    (∫⁻ z, f z) = ∫⁻ y : Uᗮ, ∫⁻ x : U, f (a + ((y : X) + (x : X)))

def integral_sections : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U : Submodule ℝ X) (a : X) (f : X → ℝ), Integrable f →
    (∫ z, f z) = ∫ y : Uᗮ, ∫ x : U, f (a + ((y : X) + (x : X)))

def disk_section : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (U : Submodule ℝ X) (y : Uᗮ) {r : ℝ}, 0 ≤ r →
    {x : U | (y : X) + (x : X) ∈ closedBall (0 : X) r} =
      if ‖y‖ ≤ r then closedBall 0 (Real.sqrt (r^2 - ‖y‖^2)) else ∅

def disk_endpoint : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (U : Submodule ℝ X) (y : Uᗮ) {r : ℝ}, 0 ≤ r →
    ‖y‖ = r → {x : U | (y : X) + (x : X) ∈ closedBall (0 : X) r} = {0}

def parallel_section : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (U : Submodule ℝ X) (y : Uᗮ) {r : ℝ}, 0 ≤ r →
    ∀ K : Set U,
    {x : U | (y : X) + (x : X) ∈ (Subtype.val '' K : Set X) + closedBall 0 r} =
      if ‖y‖ ≤ r then K + closedBall 0 (Real.sqrt (r^2 - ‖y‖^2)) else ∅

def kappa_integral : Prop :=
  ∀ m d : ℕ, (κ m).toReal *
    (∫ z in closedBall (0 : E d) 1, (1 - ‖z‖^2) ^ ((m : ℝ) / 2)) = (κ (m+d)).toReal

end A056.Geometry.GOrthogonalSlicesSpec
