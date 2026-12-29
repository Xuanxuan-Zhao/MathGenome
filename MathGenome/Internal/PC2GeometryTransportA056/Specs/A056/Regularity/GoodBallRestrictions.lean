import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_SLICE
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonCompactness
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open MeasureTheory TopologicalSpace Filter Metric Set
open scoped ENNReal
namespace A056.GoodBallRestrictions
variable {N : ℕ} {U : Opens (E N)} {m : ℤ}

def cut (T : Current U m) (h : HasLocallyFiniteMass T) (x : E N) (r : ℝ) :=
  restrictCurrent T h (ball x r) measurableSet_ball

def bounded (S : ℕ → Current U m) : Prop :=
  ∀ V : Opens (E N), IsCompact (closure (V : Set (E N))) →
    closure (V : Set (E N)) ⊆ U → (⨆ i, currentMassOn (S i) V) < ∞

def extractionSpec : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (S : ℕ → Current U m) (T : Current U m)
    (h : ∀ i, HasLocallyFiniteMass (S i)) (ht : HasLocallyFiniteMass T),
    bounded S → currentWeaklyConverges atTop S T →
    ∃ (φ : ℕ → ℕ) (ν : Measure ↥U), StrictMono φ ∧ IsRadon ν ∧
      VaguelyConverges atTop (fun i => currentMeasure (S (φ i)) (h (φ i))) ν ∧
      currentMeasure T ht ≤ ν ∧
      ∀ x : E N, ∀ᵐ r ∂(volume : Measure ℝ), 0 < r → closedBall x r ⊆ U →
        ν (Subtype.val ⁻¹' sphere x r) = 0 ∧
        currentWeaklyConverges atTop (fun i => cut (S (φ i)) (h (φ i)) x r) (cut T ht x r)

def integralSpec : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (S : ℕ → Current U m)
    (h : ∀ i, IsLocallyIntegral (S i)), bounded S → bounded (fun i => currentBoundary (S i)) →
    ∀ x : E N, ∀ᵐ r ∂(volume : Measure ℝ), 0 < r → closedBall x r ⊆ U →
      let R := fun i => cut (S i) (h i).1.1 x r
      (∀ i, IsIntegralCurrent (R i) ∧ currentSupport (R i) ⊆ closedBall x r) ∧
      (⨆ i, currentMass (R i)) < ∞ ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (⨆ i, currentMass (currentBoundary (R (ψ i)))) < ∞

/-- Agreement on all tests supported in U and support in K determine the extension. -/
def extensionSpec : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (T : Current U m) (K : Set (E N)),
    IsIntegralCurrent T → IsCompact K → K ⊆ U → currentSupport T ⊆ K →
    ∃ R : Current (⊤ : Opens (E N)) m, IsIntegralCurrent R ∧ currentSupport R ⊆ K ∧
      currentMass R = currentMass T ∧ currentMass (currentBoundary R) = currentMass (currentBoundary T) ∧
      ∀ (α : TestForm U m) (β : TestForm (⊤ : Opens (E N)) m),
        (∀ y, α y = β y) → R β = T α

def cycleSpec : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (T : Current U m) (h : IsLocallyNormal T),
    currentBoundary T = 0 → ∀ x : E N, ∀ᵐ r ∂(volume : Measure ℝ),
    0 < r → closedBall x r ⊆ U →
      ∃ d : ℝ, HasDerivAt (fun s => (currentMeasure T h.1 (Subtype.val ⁻¹' ball x s)).toReal) d r ∧
        currentMass (currentBoundary (cut T h.1 x r)) ≤ ENNReal.ofReal d

end A056.GoodBallRestrictions
