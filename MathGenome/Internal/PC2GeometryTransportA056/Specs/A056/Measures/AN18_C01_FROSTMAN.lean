import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace A056.FrostmanSpec

def growth {n : ℕ} (s : ℝ) (K : Set (E n)) : Prop :=
  ∃ ν : Measure (E n), IsFiniteMeasure ν ∧ ν ≠ 0 ∧ ν Kᶜ = 0 ∧
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x : E n, ∀ r : ℝ, 0 < r →
      ν (ball x r) ≤ C * ENNReal.ofReal r ^ s

def mass_bound : Prop :=
  ∀ {n : ℕ} {s : ℝ} {K : Set (E n)}, 0 < s → IsCompact K →
    ∀ {ν : Measure (E n)} {C : ℝ≥0∞}, C < ∞ →
      (∀ x : E n, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ C * ENNReal.ofReal r ^ s) →
      ν K ≤ C / c s * H s K

def mass_distribution : Prop :=
  ∀ {n : ℕ} {s : ℝ} {K : Set (E n)}, 0 < s → IsCompact K →
    growth s K → 0 < H s K

def frostman : Prop :=
  ∀ {n : ℕ} {s : ℝ} {K : Set (E n)}, 0 < s → s ≤ n → IsCompact K →
    0 < H s K → growth s K

def dimH_growth : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsCompact K →
    dimH K = ⨆ (s : ℝ≥0) (_ : 0 < s) (_ : growth s K), (s : ℝ≥0∞)

end A056.FrostmanSpec
