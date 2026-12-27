import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Schur
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C12DualPair
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace JointAnalysis.AN07.C06_08.Spec

open Filter Topology ExpandedFA.P1.C12DualPairSpec
universe u v

def sphereClosure : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    ¬ FiniteDimensional 𝕜 E →
    @closure E (DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜) (topDualPairing 𝕜 E))
      {x : E | ‖x‖ = 1} = {x : E | ‖x‖ ≤ 1}

def nullNet : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜],
    let E := lp (fun _ : ℕ => 𝕜) 1
    ∃ s : Finset (E →L[𝕜] 𝕜) → E, (∀ F, ‖s F‖ = 1) ∧
      Tendsto (fun F => toWeakSpace 𝕜 E (s F)) atTop (𝓝 (toWeakSpace 𝕜 E 0))

def noNullSequence : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜],
    let E := lp (fun _ : ℕ => 𝕜) 1
    ¬ ∃ s : ℕ → E, (∀ n, ‖s n‖ = 1) ∧
      Tendsto (fun n => toWeakSpace 𝕜 E (s n)) atTop (𝓝 (toWeakSpace 𝕜 E 0))

end JointAnalysis.AN07.C06_08.Spec
