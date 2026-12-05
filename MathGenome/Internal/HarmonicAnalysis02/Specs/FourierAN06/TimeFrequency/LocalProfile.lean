import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

/-! The local square profile in the proof of the local size estimate. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

noncomputable section

open Classical in
/-- The squared profile (D_J^2), with the sum restricted to time intervals in (J). -/
def localProfileSq (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (f : ℝ → ℂ)
    (J : DyadicInterval) (x : ℝ) : ℝ :=
  ∑ P ∈ T.filter (fun P => P.time.carrier ⊆ J.carrier),
    P.time.carrier.indicator (fun _ => P.length⁻¹ * ‖coefficient φ f P‖ ^ 2) x

def LocalProfileSqType : Type :=
  SchwartzMap ℝ ℂ → Finset Tile → (ℝ → ℂ) → DyadicInterval → ℝ → ℝ

open Classical in
/-- Integrating the square profile recovers the energy of the tiles inside (J). -/
def LocalProfileIntegral : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (f : ℝ → ℂ) (J : DyadicInterval),
    (∫ x in J.carrier, localProfileSq φ T f J x) =
      ∑ P ∈ T.filter (fun P => P.time.carrier ⊆ J.carrier), ‖coefficient φ f P‖ ^ 2

/-- Weak (L^1) and squared (L^2) estimates on each dyadic subinterval of the top. -/
def LocalProfileBounds : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ, AdmissibleProfile φ →
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (E : Set ℝ) (f : ℝ → ℂ) (τ : ℝ), MeasurableSet E → volume E < ∞ →
        AEStronglyMeasurable f volume → (∀ x, ‖f x‖ ≤ E.indicator (fun _ => (1 : ℝ)) x) →
        0 < τ →
        ∀ (T : Finset Tile) (Q : Tile), IsUpperTree T Q →
          (∀ P ∈ T, ∃ x ∈ P.time.carrier,
            intervalMaximal (E.indicator (fun _ => (1 : ℝ))) x ≤ ENNReal.ofReal τ) →
          ∀ J : DyadicInterval, J.carrier ⊆ Q.time.carrier →
            (∀ t : ℝ, 0 < t →
              volume {x ∈ J.carrier | t < Real.sqrt (localProfileSq φ T f J x)} ≤
                ENNReal.ofReal (C * τ * J.length / t)) ∧
            (∫ x in J.carrier, localProfileSq φ T f J x) ≤ C' * τ ^ 2 * J.length

end

end Specs.FourierAN06.TimeFrequency
