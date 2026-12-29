import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace A056.BallGlueCutoffsSpec

def statement : Prop :=
  ∀ {m : ℕ} {s G : Set (E (m+1))},
    NullMeasurableSet s (euclideanVolume (m+1)) →
    NullMeasurableSet G (euclideanVolume (m+1)) →
    ∀ z : E (m+1),
    let d := fun x => ENNReal.ofReal |characteristic s x - characteristic G x|
    let S := fun r : ℝ => ∫⁻ x in sphere z r, d x ∂H (m : ℝ)
    ∀ᵐ r : ℝ ∂volume, 0 < r → S r < ∞ ∧
      ∃ (δ : ℕ → ℝ) (φ : ℕ → E (m+1) → ℝ),
        (∀ j, 0 < δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ j, ContDiff ℝ 1 (φ j) ∧ (∀ x, φ j x ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ x ∈ closedBall z r, φ j x = 1) ∧
          (∀ x ∉ ball z (r + δ j), φ j x = 0)) ∧
        Tendsto (fun j => ∫⁻ x, ENNReal.ofReal ‖fderiv ℝ (φ j) x‖ * d x
          ∂euclideanVolume (m+1)) atTop (𝓝 (S r))

end A056.BallGlueCutoffsSpec
