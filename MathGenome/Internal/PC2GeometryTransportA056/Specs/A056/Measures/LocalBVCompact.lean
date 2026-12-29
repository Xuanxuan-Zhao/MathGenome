import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVData

open MeasureTheory Set Filter
open scoped ENNReal
namespace A056.LocalBVCompactSpec

def compactness : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)}, IsOpen Ω → ∀ v : ℕ → E n → ℝ,
    (∀ j, L1Loc Ω (v j)) →
    (∀ U : Set (E n), IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      ∃ C : ℝ, ∀ j, (∫ x in U, ‖v j x‖ ∂euclideanVolume n) ≤ C ∧
        bvVariation (v j) U ≤ ENNReal.ofReal C) →
    ∃ (φ : ℕ → ℕ) (u : E n → ℝ), StrictMono φ ∧ TendstoL1Loc Ω (v ∘ φ) u

def indicatorLimit : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)}, IsOpen Ω → ∀ {v : ℕ → E n → ℝ} {u : E n → ℝ},
    TendstoL1Loc Ω v u →
    (∀ j, ∀ᵐ x ∂(euclideanVolume n).restrict Ω, v j x = 0 ∨ v j x = 1) →
    ∃ S : Set (E n), MeasurableSet S ∧ S ⊆ Ω ∧
      u =ᵐ[(euclideanVolume n).restrict Ω] S.indicator (fun _ => (1 : ℝ))

end A056.LocalBVCompactSpec
