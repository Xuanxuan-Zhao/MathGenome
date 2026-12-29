import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ConeSecondVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace A056
open SmoothLink

def linkCutoffRatioSpec : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    η ≠ 0 → ∀ L : ℝ, 0 < L →
    let a := ((m : ℝ) - 2) / 2
    let φ := fun r : ℝ => r ^ (-a) * η (Real.log r / L)
    (∫ r in Ioi (0 : ℝ), deriv φ r ^ 2 * r ^ (m - 1)) /
      (∫ r in Ioi (0 : ℝ), φ r ^ 2 * r ^ ((m : ℝ) - 3)) =
      a ^ 2 + (L ^ 2)⁻¹ * ((∫ t, deriv η t ^ 2) / (∫ t, η t ^ 2))

/-- The squared norm of the spherical second fundamental form is expressed
as the Hilbert-Schmidt norm squared of its shape operator. -/
def linkStabilitySpec : Prop :=
  ∀ {m : ℕ} {s : Set (E (m+1))}
    {C : Varifold (univ : Set (E (m+1))) m},
    2 ≤ m → m ≤ 6 → GloballyMinimizesPerimeter s → C.IsUnitBoundary s →
    C.val ≠ 0 → C.IsCone →
    (∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint m C.weight y) →
    let M := Subtype.val '' C.M
    let S := M ∩ Metric.sphere 0 1
    ∃ (T : E (m+1) → Submodule ℝ (E (m+1))) (ν : E (m+1) → E (m+1)),
      S.Nonempty ∧ IsCompact S ∧ IsLink S T ∧ LinkNormal S T ν ∧
      (∀ x ∈ S, (∑ i, secondForm S T ν x (fun _ => frame T x i)) = 0) ∧
      ∀ ψ : E (m+1) → ℝ,
        (∀ x ∈ S, ∃ (f : E (m+1) → ℝ) (O : Set (E (m+1))),
          O ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ f O ∧ ∀ᶠ y in 𝓝 x, y ∈ S → f y = ψ y) →
        linkIntegral S (fun x => (∑ i, ‖shape S T ν x (frame T x i)‖ ^ 2) * ψ x ^ 2) ≤
          linkIntegral S (fun x => ‖gradient S T ψ x‖ ^ 2) +
          (((m : ℝ) - 2) / 2) ^ 2 * linkIntegral S (fun x => ψ x ^ 2)

end A056
