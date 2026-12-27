import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.KadecHilbert
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.KadecUnits

open MeasureTheory Filter ExpandedFA.P1.EquivalentBases.Spec
open scoped ENNReal unitInterval Topology

namespace JointAnalysis.AN08.Kadec.Spec

/-- The entire sequence space maps onto the closed span, with prescribed unit images. -/
def copyOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : ℕ → E) : Prop :=
  ∃ U : lp (fun _ : ℕ => ℝ) q ≃L[ℝ] closedSpan (𝕜 := ℝ) v,
    ∀ i, U (lp.single q i 1) = spanVector v i

def dichotomy : Prop :=
  ∀ (p : ℝ) (_hp : 2 < p),
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
    let E := Lp ℝ (ENNReal.ofReal p) (volume : Measure I)
    ∀ x : ℕ → E, (∀ i, ‖x i‖ = 1) →
      (∀ φ : E →L[ℝ] ℝ, Tendsto (fun i => φ (x i)) atTop (𝓝 0)) →
      ∃ idx : ℕ → ℕ, StrictMono idx ∧
        (copyOf 2 (x ∘ idx) ∨ copyOf (ENNReal.ofReal p) (x ∘ idx)) ∧
        ∃ P : E →L[ℝ] E, P.comp P = P ∧ P.range = closedSpan (x ∘ idx)

def subspace : Prop :=
  ∀ (p : ℝ) (_hp : 2 < p),
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
    let E := Lp ℝ (ENNReal.ofReal p) (volume : Measure I)
    ∀ Y : Submodule ℝ E, IsClosed (Y : Set E) → ¬ FiniteDimensional ℝ Y →
      ∃ v : ℕ → E, closedSpan (𝕜 := ℝ) v ≤ Y ∧
        (copyOf 2 v ∨ copyOf (ENNReal.ofReal p) v) ∧
        ∃ P : E →L[ℝ] E, P.comp P = P ∧ P.range = closedSpan v

end JointAnalysis.AN08.Kadec.Spec
