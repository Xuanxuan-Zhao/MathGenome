import MathGenome.Internal.SingleVariableAnalysis.Specs.SingleVariableAnalysis.Ch16.AscoliSubsequence
import Mathlib.Topology.MetricSpace.ProperSpace

namespace Specs.NotesR057.D03.U203
open Filter
open scoped Topology

/-- R057-D03-203. The radii may depend on the point of D. -/
def pointwiseExtraction : Prop :=
  ∀ {K E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (F : ℕ → K → E) (D : Set K), D.Countable →
    (∀ x ∈ D, ∃ M : ℝ, ∀ n, ‖F n x‖ ≤ M) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (D = ∅ → φ = id) ∧
      ∃ L : D → E, ∀ x : D, Tendsto (fun n => F (φ n) x.val) atTop (𝓝 (L x))

/-- R057-D03-203. The original continuous-map specialization. -/
def uniformExtraction : Prop :=
  Specs.SingleVariableAnalysis.Ch16.AscoliSubsequence.countableExtraction

end Specs.NotesR057.D03.U203
