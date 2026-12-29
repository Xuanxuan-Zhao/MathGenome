import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData

noncomputable section
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
namespace A056

def ballGlueVariationSpec : Prop :=
  ∀ {n : ℕ} {U s G : Set (E n)} {z : E n} {r : ℝ} {C : ℝ≥0∞},
    IsOpen U → NullMeasurableSet s (euclideanVolume n) →
    NullMeasurableSet G (euclideanVolume n) →
    IsBVLoc U (characteristic s) → IsBVLoc U (characteristic G) →
    0 < r → closedBall z r ⊆ U →
    ContinuousAt (fun a => perimeter G (ball z a)) r → C < ∞ →
    (∃ (δ : ℕ → ℝ) (φ : ℕ → E n → ℝ), (∀ j, 0 < δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ j, ContDiff ℝ 1 (φ j) ∧ (∀ x, φ j x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ closedBall z r, φ j x = 1) ∧ (∀ x ∉ ball z (r + δ j), φ j x = 0)) ∧
      Tendsto (fun j => ∫⁻ x, ENNReal.ofReal ‖fderiv ℝ (φ j) x‖ *
        ENNReal.ofReal |characteristic s x - characteristic G x| ∂euclideanVolume n)
        atTop (𝓝 C)) →
    let t := (G ∩ closedBall z r) ∪ (s \ closedBall z r)
    IsBVLoc U (characteristic t) ∧
      ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ U → closedBall z r ⊆ W →
        perimeter t W + perimeter s (ball z r) ≤ perimeter s W + (perimeter G (ball z r) + C)
end A056
