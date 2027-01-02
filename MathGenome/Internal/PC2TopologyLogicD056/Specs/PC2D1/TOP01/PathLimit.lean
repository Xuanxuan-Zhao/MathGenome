import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.PathMesh
import Mathlib.Topology.Path
import Mathlib.Analysis.SpecificLimits.Basic

namespace PC2D1.TOP01.PathLimit
open PathMesh Set
open scoped unitInterval
universe u

def endpoints {X : Type u} (g : ℕ → Grid X) : Set I :=
  {t | ∃ n i, i ≤ (g n).count ∧ (t : ℝ) = (g n).point i}

noncomputable def tail (r : ℝ) (n : ℕ) : ℝ := ∑' j : ℕ, error r (n+j)

def expected : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {r : ℝ} {δ : ℕ → ℝ}
    {a b : X} {g : ℕ → Grid X}, 0 < r → Mesh r δ a b g →
    Dense (endpoints g) ∧ ∃ p : Path a b,
      UniformContinuous (fun t : endpoints g => p t.val) ∧
      (∀ n i, i ≤ (g n).count → ∀ t : I, (t : ℝ) = (g n).point i →
        p t = (g n).value i) ∧
      (∀ n i, i < (g n).count → ∀ t : I,
        (t : ℝ) ∈ Icc ((g n).point i) ((g n).point (i+1)) →
        dist (p t) ((g n).value i) ≤ tail r n ∧
        dist (p t) ((g n).value (i+1)) ≤ tail r n) ∧
      (∀ n (s t : I), dist s t < 1 / ((g n).count : ℝ) →
        dist (p s) (p t) ≤ 2 * tail r n) ∧
      range p ⊆ Metric.closedBall a (r/4) ∧ Metric.diam (range p) ≤ r/2

end PC2D1.TOP01.PathLimit
