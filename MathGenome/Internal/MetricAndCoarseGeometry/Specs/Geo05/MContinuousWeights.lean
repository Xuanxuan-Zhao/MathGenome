import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDistortion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Specs.Geo05.MContinuousWeights

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]

/-- The density obtained by dividing by the mass of the weighted law. -/
def normalizedDensity (m : ProbabilityMeasure Z) (f : C(Z, ℝ)) (x : Z) : ℝ :=
  f x / (∫ y, f y ∂m.toMeasure)

theorem normalizingMass_pos (m : ProbabilityMeasure Z) (f : C(Z, ℝ))
    (hf : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂m.toMeasure := by
  have hi := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f) (μ := m.toMeasure)
  have hs : Function.support (f : Z → ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun x => (hf x).ne'
  rw [integral_pos_iff_support_of_nonneg (fun x => (hf x).le) hi, hs,
    measure_univ]
  exact zero_lt_one

/-- The probability with density `f / ∫ f dm` with respect to `m`. -/
def normalizedLaw (m : ProbabilityMeasure Z) (f : C(Z, ℝ))
    (hf : ∀ x, 0 < f x) : ProbabilityMeasure Z := by
  let g := normalizedDensity m f
  have hm := normalizingMass_pos m f hf
  have hg : Continuous g := f.continuous.div_const _
  have hgi := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    (μ := m.toMeasure)
  have hgn : 0 ≤ᵐ[m.toMeasure] g :=
    Filter.Eventually.of_forall fun x => div_nonneg (hf x).le hm.le
  refine ⟨m.toMeasure.withDensity (ENNReal.ofReal ∘ g), ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x, ENNReal.ofReal (g x) ∂m.toMeasure) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hgn]
  have hnorm : (∫ x, g x ∂m.toMeasure) = 1 := by
    simp only [g, normalizedDensity, div_eq_mul_inv, integral_mul_const]
    exact mul_inv_cancel₀ hm.ne'
  simp [hnorm]

/-- Normalizing a fixed positive continuous density preserves narrow convergence. -/
def normalizedLaw_tendstoType : Prop :=
  ∀ {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    (ms : ℕ → ProbabilityMeasure Z) (m : ProbabilityMeasure Z)
    (f : C(Z, ℝ)) (hf : ∀ x, 0 < f x),
    Tendsto ms atTop (𝓝 m) →
    (∫ x, f x ∂m.toMeasure) = 1 →
    Tendsto (fun j => normalizedLaw (ms j) f hf) atTop (𝓝 (normalizedLaw m f hf))

/-- A term of the entropy inequality, using the real value of the coefficient
on the range of distances strictly below the cutoff. -/
def coefficientIntegral (K N t : ℝ) (q : ProbabilityMeasure (Z × Z))
    (f : Z → ℝ) (coord : Z × Z → Z) : ℝ :=
  ∫ z, (Specs.Geo05.MDistortion.tauValue K N t (dist z.1 z.2)).toReal *
    f (coord z) ^ (-(1 / N)) ∂q.toMeasure

/-- Narrow convergence gives convergence of both endpoint terms for every
interior time and every dimension at least the fixed dimension. -/
def coefficientIntegrals_tendstoType : Prop :=
  ∀ {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    (ms : ℕ → ProbabilityMeasure Z) (m : ProbabilityMeasure Z)
    (f₀ f₁ : C(Z, ℝ)) (hf₀ : ∀ x, 0 < f₀ x) (hf₁ : ∀ x, 0 < f₁ x)
    (qs : ℕ → ProbabilityMeasure (Z × Z)) (q : ProbabilityMeasure (Z × Z))
    (K N : ℝ),
    Tendsto ms atTop (𝓝 m) →
    (∫ x, f₀ x ∂m.toMeasure) = 1 →
    (∫ x, f₁ x ∂m.toMeasure) = 1 →
    Tendsto qs atTop (𝓝 q) →
    (∀ j, qs j ∈ _root_.Geo05.Specs.MCouplings.couplingsValue
      (normalizedLaw (ms j) f₀ hf₀) (normalizedLaw (ms j) f₁ hf₁)) →
    q ∈ _root_.Geo05.Specs.MCouplings.couplingsValue (normalizedLaw m f₀ hf₀)
      (normalizedLaw m f₁ hf₁) →
    1 < N →
    (0 < K → ∃ L : ℝ, 0 ≤ L ∧ ENNReal.ofReal L < Specs.Geo05.MDistortion.DValue K N ∧
      (∀ j, ∀ᵐ z ∂(qs j).toMeasure, dist z.1 z.2 ≤ L) ∧
      (∀ᵐ z ∂q.toMeasure, dist z.1 z.2 ≤ L)) →
    ∀ t N' : ℝ, 0 < t → t < 1 → N ≤ N' →
      Tendsto
        (fun j => coefficientIntegral K N' (1 - t) (qs j)
          (normalizedDensity (ms j) f₀) Prod.fst)
        atTop (𝓝 (coefficientIntegral K N' (1 - t) q f₀ Prod.fst)) ∧
      Tendsto
        (fun j => coefficientIntegral K N' t (qs j) (normalizedDensity (ms j) f₁) Prod.snd)
        atTop (𝓝 (coefficientIntegral K N' t q f₁ Prod.snd))

end Specs.Geo05.MContinuousWeights
