import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTAnnulusModulus
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_06
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Function

open MeasureTheory Set
namespace A056.OT.Radial

def annulusSpec : Prop :=
  ∀ {n : ℕ} {a b R : ℝ} {f g : ℝ → ℝ}, 2 ≤ n → 0 < a → a < b → 0 < R →
    Bounds f a b → Bounds g 0 R →
    ∀ (hf : IsProbabilityMeasure (law n f a b)) (hg : IsProbabilityMeasure (law n g 0 R)),
    let μ : ProbabilityMeasure (E n) := ⟨law n f a b, hf⟩
    let ν : ProbabilityMeasure (E n) := ⟨law n g 0 R, hg⟩
    let cost : E n × E n → EReal := fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMonoOn θ (Icc a b) ∧
    (∀ r ≤ a, θ r = 0) ∧ (∀ r ≥ b, θ r = R) ∧ Matches n f g a b R θ ∧
    (∀ r ∈ Icc a b, (∫ s in (0:ℝ)..θ r, g s * s ^ (n - 1)) =
      ∫ s in a..r, f s * s ^ (n - 1)) ∧
    (∀ ψ, Matches n f g a b R ψ → EqOn ψ θ (Icc a b)) ∧
    IsOptimalMap cost μ ν (transport θ) ∧
    (∀ S, IsOptimalMap cost μ ν S → S =ᵐ[law n f a b] transport θ) ∧
    (let φ : E n → ℝ := fun x => ∫ t in (0:ℝ)..‖x‖, θ t
     ConvexOn ℝ univ φ ∧ ∀ x, ‖x‖ ∈ Icc a b → HasGradientAt φ (transport θ x) x) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x y : E n, ‖x‖ ∈ Icc a b → ‖y‖ ∈ Icc a b →
      ‖transport θ x - transport θ y‖ ≤ C * ‖x - y‖ ^ (1 / (n : ℝ))) ∧
    (∀ c d : ℝ, (∀ᵐ t ∂volume.restrict (Ioo a b), f t = c) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 R), g t = d) →
      (∀ r ∈ Icc a b, θ r = R * ((r^n - a^n) / (b^n - a^n)) ^ (1 / (n : ℝ))) ∧
      ∀ u : E n, ‖u‖ = 1 → ∀ α : ℝ, 1 / (n : ℝ) < α →
        ∀ C δ : ℝ, 0 < C → 0 < δ → ∃ r ∈ Ioo a b, r - a < δ ∧
          C * ‖r • u - a • u‖ ^ α < ‖transport θ (r • u) - transport θ (a • u)‖)

end A056.OT.Radial
