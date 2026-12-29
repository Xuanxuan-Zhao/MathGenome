import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMeasure
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonCompactness

open TopologicalSpace Filter
open scoped ENNReal
namespace A056.CurrentsSpec

def representation : Prop := CurrentMeasureSpec.representation
def restriction : Prop := CurrentMeasureSpec.restriction
def outside : Prop := CurrentDataSpec.current_outside
def degreeZero : Prop := CurrentDataSpec.currentBoundary_degreeZero
def square : Prop := CurrentDataSpec.currentBoundary_square

def lowerSemicontinuity : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {S : ℕ → Current U m} {T : Current U m},
    currentWeaklyConverges atTop S T → ∀ V : Opens (E N),
      currentMassOn T V ≤ liminf (fun i => currentMassOn (S i) V) atTop

def compactness : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (S : ℕ → Current U m),
    (∀ V : Opens (E N), IsCompact (closure (V : Set (E N))) →
      closure (V : Set (E N)) ⊆ U →
      (⨆ i, currentMassOn (S i) V) < ∞ ∧
      (⨆ i, currentMassOn (currentBoundary (S i)) V) < ∞) →
    ∃ (φ : ℕ → ℕ) (T : Current U m), StrictMono φ ∧ IsLocallyNormal T ∧
      currentWeaklyConverges atTop (S ∘ φ) T ∧
      currentWeaklyConverges atTop (fun i => currentBoundary (S (φ i))) (currentBoundary T) ∧
      ∀ V : Opens (E N),
        currentMassOn T V ≤ liminf (fun i => currentMassOn (S (φ i)) V) atTop ∧
        currentMassOn (currentBoundary T) V ≤
          liminf (fun i => currentMassOn (currentBoundary (S (φ i))) V) atTop

end A056.CurrentsSpec
