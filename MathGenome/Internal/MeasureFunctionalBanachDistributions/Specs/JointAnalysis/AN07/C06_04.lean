import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C12BoundedSequences
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C12ConvexClosure
import Mathlib.Topology.Semicontinuity.Basic

namespace JointAnalysis.AN07.C06_04.Spec

open ExpandedFA.P1 C12DualPairSpec Filter
universe u v

def bounded : Prop := C12BoundedSequences.Spec.WeakSequenceBounded.{u,v}

def normLsc : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    @LowerSemicontinuous E ℝ (DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜)
      (topDualPairing 𝕜 E)) inferInstance (fun x => ‖x‖)

def convexClosure : Prop := C12ConvexClosure.Spec.ConvexClosure.{u,v}

def mazur : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    ∀ (s : ℕ → E) (x : E),
      Tendsto s atTop (@nhds E (DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜)
        (topDualPairing 𝕜 E)) x) →
      ∀ n : ℕ, 1 ≤ n → ∃ (F : Finset ℕ) (a : ℕ → ℝ),
        (∀ j ∈ F, n ≤ j) ∧ (∀ j ∈ F, 0 ≤ a j) ∧
        (∑ j ∈ F, a j) = 1 ∧ ‖(∑ j ∈ F, a j • s j) - x‖ < 1 / (n : ℝ)

end JointAnalysis.AN07.C06_04.Spec
