import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTBLDistance

open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace A056.OT.JKO.Spec

def compact_moment_set : Prop :=
  ∀ (n : ℕ) {M : ℝ≥0∞}, M < ∞ →
    IsCompact {q : ProbabilityMeasure (E n) | secondMoment q ≤ M}

def curve_bounds : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {m : Law n} (T : ℝ), 0 ≤ T →
    ∃ (M : ℝ≥0∞) (C : ℝ), M < ∞ ∧ 0 ≤ C ∧
      ∀ {τ : ℝ} {μ : ℕ → Law n}, IsSequence V τ m μ →
      ∀ t ∈ Icc 0 T, secondMoment (curve τ μ t).law ≤ M ∧
        ∀ s ∈ Icc 0 T, Wp (curve τ μ t) (curve τ μ s) ≤ C * Real.sqrt (|t-s| + τ)

def curve_subsequence : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {m : Law n} {τ : ℕ → ℝ} {μ : ℕ → ℕ → Law n},
    (∀ j, IsSequence V (τ j) m (μ j)) → Tendsto τ atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (g : ℝ → Law n), StrictMono φ ∧
      ContinuousOn (fun t => (g t).law) (Ici 0) ∧
      ∀ T ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T,
        blDist (curve (τ (φ j)) (μ (φ j)) t).law (g t).law < ε

def curve_limit_bounds : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {m : Law n} {τ : ℕ → ℝ} {μ : ℕ → ℕ → Law n}
    {g : ℝ → ProbabilityMeasure (E n)},
    (∀ j, IsSequence V (τ j) m (μ j)) →
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun j => (curve (τ j) (μ j) t).law) atTop (𝓝 (g t))) →
    g 0 = m.law ∧
    (∀ T : ℝ, 0 ≤ T → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ t ∈ Icc 0 T, secondMoment (g t) ≤ M) ∧
    ∀ t : ℝ, 0 ≤ t → HasFiniteMoment 2 (g t) ∧ ⊥ < entropy (g t) ∧
      entropy (g t) < ⊤ ∧ freeEnergy V (g t) ≤ freeEnergy V m.law

end A056.OT.JKO.Spec
