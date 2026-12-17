import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Radial
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.DriftSpec

open ShiftSpec

noncomputable section

/-- Rescaling the path of magnitudes by the exponential of the negative centre. -/
def normalizedModulus (c : ℝ) (x : Path ℂ) : Path ℝ :=
  fun h => Real.exp (-c) * ‖x h‖

def normalizedModulusType := type_of% @normalizedModulus

def zeroCentreLimit : Prop :=
  ∀ (laws : ℕ → ProcessLaw ℂ) (centre : ℕ → ℝ) (radius : ProcessLaw ℝ),
    Tendsto (fun j => (laws j).map (normalizedModulus (centre j))) atTop (𝓝 radius) →
    Tendsto centre atTop atBot →
    Tendsto laws atTop (𝓝 (⟨Measure.dirac (0 : Path ℂ), inferInstance⟩ : ProcessLaw ℂ))

def infiniteCentreNotTight : Prop :=
  ∀ (laws : ℕ → ProcessLaw ℂ) (centre : ℕ → ℝ) (radius : ProcessLaw ℝ),
    Tendsto (fun j => (laws j).map (normalizedModulus (centre j))) atTop (𝓝 radius) →
    (radius : Measure (Path ℝ)) {x | 0 < x 0} ≠ 0 →
    Tendsto centre atTop atTop →
    ¬ IsTightMeasureSet (Set.range fun j => (laws j : Measure (Path ℂ)))

/-- A finite radius law with positive mass at a live origin determines its scale. -/
def rescaledRadiusIdentifiable : Prop :=
  ∀ (radius : ProcessLaw ℝ), (radius : Measure (Path ℝ)) {x | 0 < x 0} ≠ 0 →
    Function.Injective (fun c : ℝ => radius.map (fun x h => Real.exp c * x h))

def finiteCentreLimit : Prop :=
  ∀ (laws : ℕ → ProcessLaw ℂ) (centre : ℕ → ℝ) (radius : ProcessLaw ℝ)
    (observed : ProcessLaw ℂ),
    Tendsto (fun j => (laws j).map (normalizedModulus (centre j))) atTop (𝓝 radius) →
    (radius : Measure (Path ℝ)) {x | 0 < x 0} ≠ 0 →
    Tendsto laws atTop (𝓝 observed) →
    observed ≠ (⟨Measure.dirac (0 : Path ℂ), inferInstance⟩ : ProcessLaw ℂ) →
    ∃! c : ℝ, Tendsto centre atTop (𝓝 c)

/-- The centre varies by o(1) uniformly over fixed multiplicative windows. -/
def radialCentreWindow : Prop :=
  ∀ B (a : RadialSpec.RadialLogWeights B), RadialSpec.AdmissibleRadial B a →
    ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → (M : ℝ) ≤ A * N →
        |RadialSpec.radialCentre B a M - RadialSpec.radialCentre B a N| < ε

end
end ComplexShiftLimits.DriftSpec
