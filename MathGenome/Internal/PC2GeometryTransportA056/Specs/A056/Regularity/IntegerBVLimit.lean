import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_TOP_DEGREE
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LocalBVCompact

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal
namespace A056.IntegerBVLimitSpec

def bounds : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (S : ℕ → Current U n) (v : ℕ → E n → ℝ),
    (∀ j, L1Loc U (v j) ∧ TopDegree.Integrates (S j) (v j)) →
    (∀ V : Opens (E n), IsCompact (closure (V : Set (E n))) →
      closure (V : Set (E n)) ⊆ U →
      (⨆ j, currentMassOn (S j) V) < ∞ ∧
      (⨆ j, currentMassOn (currentBoundary (S j)) V) < ∞) →
    ∀ W : Set (E n), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∃ C : ℝ, ∀ j, (∫ x in W, ‖v j x‖) ≤ C ∧ bvVariation (v j) W ≤ ENNReal.ofReal C

def limit : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {S : ℕ → Current U n} {T : Current U n},
    currentWeaklyConverges atTop S T →
    (∀ j, ∃ v, L1Loc U v ∧ TopDegree.Integrates (S j) v ∧
      ∀ᵐ x ∂volume.restrict (U : Set (E n)), ∃ z : ℤ, v x = (z : ℝ)) →
    (∀ V : Opens (E n), IsCompact (closure (V : Set (E n))) →
      closure (V : Set (E n)) ⊆ U →
      (⨆ j, currentMassOn (S j) V) < ∞ ∧
      (⨆ j, currentMassOn (currentBoundary (S j)) V) < ∞) →
    ∃ u, IsBVLoc U u ∧ TopDegree.Integrates T u ∧
      ∀ᵐ x ∂volume.restrict (U : Set (E n)), ∃ z : ℤ, u x = (z : ℝ)

end A056.IntegerBVLimitSpec
