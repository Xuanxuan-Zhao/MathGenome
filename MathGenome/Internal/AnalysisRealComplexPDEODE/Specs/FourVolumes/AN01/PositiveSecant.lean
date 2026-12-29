import MathGenome.SingleVariableAnalysis.NumericalSeries

open SingleVariableAnalysis Filter
open scoped Topology

namespace Specs.FourVolumes.AN01

def positivePowerSeries_hasSum : Prop :=
  ∀ (a : ℕ → ℝ) (R : ℝ), 0 < R → (∀ n, 0 ≤ a n) →
    RealSeriesConverges (fun n => a n * R ^ n) →
    ∀ x : ℝ, 0 ≤ x → x ≤ R →
      RealSeriesHasSum (fun n => a n * x ^ n) (∑' n, a n * x ^ n)

-- The empty inner sum inserts a zero term at index zero.
def positiveSecant_hasSum : Prop :=
  ∀ (a : ℕ → ℝ) (R : ℝ), 0 < R → (∀ n, 0 ≤ a n) →
    RealSeriesConverges (fun n => a n * R ^ n) →
    ∀ x : ℝ, 0 ≤ x → x < R →
      RealSeriesHasSum (fun n => a n * ∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j))
        (((∑' n, a n * R ^ n) - (∑' n, a n * x ^ n)) / (R - x))

def positiveSecant_bounds : Prop :=
  ∀ (a : ℕ → ℝ) (R : ℝ), 0 < R → (∀ n, 0 ≤ a n) →
    ∀ x : ℝ, 0 ≤ x → x ≤ R → ∀ n : ℕ,
      0 ≤ a n * (∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j)) ∧
      a n * (∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j)) ≤ n * a n * R ^ (n - 1)

def positiveSecant_tendsto : Prop :=
  ∀ (a : ℕ → ℝ) (R : ℝ) (n : ℕ),
    Tendsto (fun x : ℝ => a n * ∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j))
      (𝓝[<] R) (𝓝 (n * a n * R ^ (n - 1)))

end Specs.FourVolumes.AN01
