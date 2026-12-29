import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVData
import Mathlib.MeasureTheory.Measure.Support

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace A056
variable {n : ℕ}

/-- Ambient real indicator used in distributional tests. -/
def characteristic (s : Set (E n)) : E n → ℝ :=
  s.indicator (fun _ => 1)

/-- Relative perimeter on open U, allowed to be infinite. -/
def perimeter (s U : Set (E n)) : ℝ≥0∞ :=
  bvVariation (characteristic s) U

/-- On an open domain Ω, with Lebesgue measurable representatives. -/
def HasLocallyFinitePerimeter (Ω s : Set (E n)) : Prop :=
  s ⊆ Ω ∧ NullMeasurableSet s (euclideanVolume n) ∧ IsBVLoc Ω (characteristic s)

def superlevel (Ω : Set (E n)) (u : E n → ℝ) (t : ℝ) : Set (E n) :=
  {x ∈ Ω | t < u x}

variable {Ω : Set (E n)}

/-- The measure lives on Ω, so there is no contribution from its frontier. -/
def IsPerimeterMeasure (s : Set (E n)) (μ : Measure Ω) : Prop :=
  ∃ D : LocalVectorMeasure Ω (E n),
    RepresentsGradient Ω (characteristic s) D ∧ μ = D.variation

/-- The outward polar represents the negative gradient on every finite restriction. -/
def IsOutwardPolar (s : Set (E n)) (μ : Measure Ω) (ν : Ω → E n) : Prop :=
  AEMeasurable ν μ ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧
    ∃ D : LocalVectorMeasure Ω (E n),
      RepresentsGradient Ω (characteristic s) D ∧ μ = D.variation ∧
      ∀ W : RCOpen Ω, ∀ A : Set Ω, MeasurableSet A →
        D.val W A = -(∫ y in A ∩ W.val, ν y ∂μ)

def polarAverage (μ : Measure Ω) (ν : Ω → E n) (x : E n) (r : ℝ) : E n :=
  let B : Set Ω := Subtype.val ⁻¹' Metric.ball x r
  (μ B).toReal⁻¹ • ∫ y in B, ν y ∂μ

/-- Applied with the perimeter measure and an outward polar of the set. -/
def reducedBoundary (μ : Measure Ω) (ν : Ω → E n) : Set (E n) :=
  {x | (∃ hx : x ∈ Ω, (⟨x, hx⟩ : Ω) ∈ μ.support) ∧
    ∃ v : E n, Tendsto (polarAverage μ ν x) (𝓝[>] 0) (𝓝 v) ∧ ‖v‖ = 1}

/-- Limiting outward normal, extended by zero away from the reduced boundary. -/
def reducedNormal (μ : Measure Ω) (ν : Ω → E n) (x : E n) : E n := by
  classical
  exact if x ∈ reducedBoundary μ ν then limUnder (𝓝[>] 0) (polarAverage μ ν x) else 0

def essentialBoundary (Ω s : Set (E n)) : Set (E n) :=
  {x ∈ Ω |
    0 < limsup (fun r : ℝ => euclideanVolume n (s ∩ Metric.ball x r) /
      euclideanVolume n (Metric.ball x r)) (𝓝[>] 0) ∧
    0 < limsup (fun r : ℝ => euclideanVolume n (Metric.ball x r \ s) /
      euclideanVolume n (Metric.ball x r)) (𝓝[>] 0)}

namespace PerimeterDataSpec

def characteristicType := ∀ {n : ℕ}, Set (E n) → E n → ℝ
def characteristicValue : characteristicType := @A056.characteristic

def perimeterType := ∀ {n : ℕ}, Set (E n) → Set (E n) → ℝ≥0∞
def perimeterValue : perimeterType := @A056.perimeter

def HasLocallyFinitePerimeterType := ∀ {n : ℕ}, Set (E n) → Set (E n) → Prop
def HasLocallyFinitePerimeterValue : HasLocallyFinitePerimeterType := @A056.HasLocallyFinitePerimeter

def superlevelType := ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → ℝ → Set (E n)
def superlevelValue : superlevelType := @A056.superlevel

def IsPerimeterMeasureType := ∀ {n : ℕ} {Ω : Set (E n)}, Set (E n) → Measure Ω → Prop
def IsPerimeterMeasureValue : IsPerimeterMeasureType := @A056.IsPerimeterMeasure

def IsOutwardPolarType := ∀ {n : ℕ} {Ω : Set (E n)}, Set (E n) → Measure Ω → (Ω → E n) → Prop
def IsOutwardPolarValue : IsOutwardPolarType := @A056.IsOutwardPolar

def polarAverageType := ∀ {n : ℕ} {Ω : Set (E n)}, Measure Ω → (Ω → E n) → E n → ℝ → E n
def polarAverageValue : polarAverageType := @A056.polarAverage

def reducedBoundaryType := ∀ {n : ℕ} {Ω : Set (E n)}, Measure Ω → (Ω → E n) → Set (E n)
def reducedBoundaryValue : reducedBoundaryType := @A056.reducedBoundary

def reducedNormalType := ∀ {n : ℕ} {Ω : Set (E n)}, Measure Ω → (Ω → E n) → E n → E n
def reducedNormalValue : reducedNormalType := @A056.reducedNormal

def essentialBoundaryType := ∀ {n : ℕ}, Set (E n) → Set (E n) → Set (E n)
def essentialBoundaryValue : essentialBoundaryType := @A056.essentialBoundary

end PerimeterDataSpec
end A056
