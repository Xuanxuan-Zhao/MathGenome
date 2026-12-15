import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRadon
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCoefficients

open MeasureTheory unitInterval
open scoped ENNReal

namespace Specs.Geo05.MCDIntegrals

universe u

open _root_.Geo05.Specs.MCD _root_.Geo05.Specs.MCouplings
open Specs.Geo05.MDistortion


/-- Both Radon–Nikodym derivatives lie in the positive finite range at the endpoints. -/
def endpointDensitiesPosFinite : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    q ∈ couplingsValue μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    ∀ᵐ z ∂q.toMeasure,
      (0 < μ₀.toMeasure.rnDeriv m.toMeasure z.1 ∧ μ₀.toMeasure.rnDeriv m.toMeasure z.1 < ⊤) ∧
      (0 < μ₁.toMeasure.rnDeriv m.toMeasure z.2 ∧ μ₁.toMeasure.rnDeriv m.toMeasure z.2 < ⊤)

def cdIntegrandMeasurable : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X),
    Measurable (fun z : X × X =>
      tauValue K N (1 - (t : ℝ)) (dist z.1 z.2) *
        reciprocalDensityValue N μ₀.toMeasure m.toMeasure z.1 +
      tauValue K N (t : ℝ) (dist z.1 z.2) *
        reciprocalDensityValue N μ₁.toMeasure m.toMeasure z.2)

/-- One can use any reference-a.e. versions of the densities and give the
reciprocal powers arbitrary values off their positive finite ranges. -/
def cdIntegralVersions : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    q ∈ couplingsValue μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    ∀ (ρ₀ ρ₁ g₀ g₁ : X → ℝ≥0∞),
    ρ₀ =ᵐ[m.toMeasure] μ₀.toMeasure.rnDeriv m.toMeasure →
    ρ₁ =ᵐ[m.toMeasure] μ₁.toMeasure.rnDeriv m.toMeasure →
    (∀ x, 0 < ρ₀ x → ρ₀ x < ⊤ → g₀ x = ENNReal.ofReal ((ρ₀ x).toReal ^ (-(1 / N)))) →
    (∀ x, 0 < ρ₁ x → ρ₁ x < ⊤ → g₁ x = ENNReal.ofReal ((ρ₁ x).toReal ^ (-(1 / N)))) →
    let f := fun z : X × X =>
      tauValue K N (1 - (t : ℝ)) (dist z.1 z.2) * g₀ z.1 +
      tauValue K N (t : ℝ) (dist z.1 z.2) * g₁ z.2
    AEMeasurable f q.toMeasure ∧ (∫⁻ z, f z ∂q.toMeasure) = cdIntegralValue K N t m μ₀ μ₁ q

/-- The reciprocal powers are integrable under a coupling, by marginal substitution. -/
def integralEndpointReciprocal : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (N : ℝ) (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    1 < N → q ∈ couplingsValue μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    let f₀ := fun z : X × X => (reciprocalDensityValue N μ₀.toMeasure m.toMeasure z.1).toReal
    let f₁ := fun z : X × X => (reciprocalDensityValue N μ₁.toMeasure m.toMeasure z.2).toReal
    (Integrable f₀ q.toMeasure ∧
      (∫ z, f₀ z ∂q.toMeasure) = ∫ x, entropyDensity μ₀.toMeasure m.toMeasure x ^ (1 - 1 / N) ∂m.toMeasure) ∧
    (Integrable f₁ q.toMeasure ∧
      (∫ z, f₁ z ∂q.toMeasure) = ∫ x, entropyDensity μ₁.toMeasure m.toMeasure x ^ (1 - 1 / N) ∂m.toMeasure)

/-- Finite essential bounds allow the extended integral to be computed by
ordinary integrals of the real representatives. -/
def cdIntegralBounded : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    1 < N → 0 < (t : ℝ) → (t : ℝ) < 1 →
    q ∈ couplingsValue μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    ∀ C₀ C₁ : ℝ≥0∞, C₀ < ⊤ → C₁ < ⊤ →
    (∀ᵐ z ∂q.toMeasure, tauValue K N (1 - (t : ℝ)) (dist z.1 z.2) ≤ C₀) →
    (∀ᵐ z ∂q.toMeasure, tauValue K N (t : ℝ) (dist z.1 z.2) ≤ C₁) →
    let f₀ := fun z : X × X => (tauValue K N (1 - (t : ℝ)) (dist z.1 z.2)).toReal *
      (reciprocalDensityValue N μ₀.toMeasure m.toMeasure z.1).toReal
    let f₁ := fun z : X × X => (tauValue K N (t : ℝ) (dist z.1 z.2)).toReal *
      (reciprocalDensityValue N μ₁.toMeasure m.toMeasure z.2).toReal
    Integrable f₀ q.toMeasure ∧ Integrable f₁ q.toMeasure ∧
      cdIntegralValue K N t m μ₀ μ₁ q =
        ENNReal.ofReal ((∫ z, f₀ z ∂q.toMeasure) + ∫ z, f₁ z ∂q.toMeasure)

/-- Real continuous replacements may be used when their lifts agree with
the two extended coefficients almost everywhere under the coupling. -/
def cdIntegralContinuous : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
    1 < N → 0 < (t : ℝ) → (t : ℝ) < 1 →
    q ∈ couplingsValue μ₀ μ₁ → μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    ∀ (φ₀ φ₁ : X × X → ℝ), Continuous φ₀ → Continuous φ₁ →
    (∀ᵐ z ∂q.toMeasure, 0 ≤ φ₀ z ∧
      ENNReal.ofReal (φ₀ z) = tauValue K N (1 - (t : ℝ)) (dist z.1 z.2)) →
    (∀ᵐ z ∂q.toMeasure, 0 ≤ φ₁ z ∧
      ENNReal.ofReal (φ₁ z) = tauValue K N (t : ℝ) (dist z.1 z.2)) →
    let f₀ := fun z : X × X => φ₀ z * (reciprocalDensityValue N μ₀.toMeasure m.toMeasure z.1).toReal
    let f₁ := fun z : X × X => φ₁ z * (reciprocalDensityValue N μ₁.toMeasure m.toMeasure z.2).toReal
    Integrable f₀ q.toMeasure ∧ Integrable f₁ q.toMeasure ∧
      cdIntegralValue K N t m μ₀ μ₁ q =
        ENNReal.ofReal ((∫ z, f₀ z ∂q.toMeasure) + ∫ z, f₁ z ∂q.toMeasure)


end Specs.Geo05.MCDIntegrals
