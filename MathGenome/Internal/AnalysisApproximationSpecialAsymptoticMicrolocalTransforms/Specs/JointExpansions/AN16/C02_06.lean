import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RectangleShift
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_02

open MeasureTheory Complex Filter D12Complex.Residue
open scoped Topology
open Specs.JointExpansions.AN16 (verticalIntegral)
namespace JointExpansions.AN16.Expected

/-- Allow any isolated singularities in the finite set, as in rectangleShift. -/
def inverseLineShift : Prop := Specs.JointExpansions.AN16.rectangleShift

/-- The implied constant works on the entire positive axis. -/
def mellinShift : Prop :=
  ∀ (a b : ℝ) (Ω : Set ℂ) (P : Finset ℂ) (F : ℂ → ℂ),
    a < b → IsOpen Ω → (∀ z : ℂ, z.re ∈ Set.Icc a b → z ∈ Ω) →
    (∀ z ∈ P, z.re ∈ Set.Ioo a b) →
    (∀ z ∈ Ω, z ∉ P → DifferentiableAt ℂ F z) →
    (∃ C δ T : ℝ, 0 < δ ∧ ∀ z : ℂ, z.re ∈ Set.Icc a b → T ≤ |z.im| →
      ‖F z‖ ≤ C * (1 + |z.im|) ^ (-1 - δ)) →
    ∀ f : ℝ → ℂ, MellinMem b 1 f → onLine b F = onLine b (mellinTransform f) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ℓ, HasPositiveLebesgueValue f x ℓ →
      let H := fun s : ℂ => (x : ℂ) ^ (-s) * F s
      ℓ = verticalIntegral a H + ∑ z ∈ P, residue H z ∧
      ‖ℓ - ∑ z ∈ P, residue H z‖ ≤ K * x ^ (-a)

/-- A pole of order at most m is specified by a holomorphic extension
of its product with (s-z)^m. The sum uses powers 0 through m-1. -/
def mellinPole : Prop :=
  ∀ (F g : ℂ → ℂ) (z : ℂ) (m : ℕ) (U : Set ℂ),
    1 ≤ m → z ∈ U → D12Complex.HolomorphicOn U g →
    (∀ᶠ s in 𝓝[≠] z, g s = (s - z)^m * F s) →
    ∃ A : ℕ → ℂ, ∀ x : ℝ, 0 < x →
      residue (fun s => (x : ℂ) ^ (-s) * F s) z =
        (x : ℂ) ^ (-z) * ∑ j ∈ Finset.range m, A j * (Real.log x : ℂ)^j

end JointExpansions.AN16.Expected
