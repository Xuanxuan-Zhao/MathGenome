import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C14WeakSubsequence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter ExpandedFA.P1
open scoped Topology
universe u v

namespace FourVolumes.EQ01.DirectMethod

/-- Weak convergence for the continuous dual of the original normed space. -/
def WeakLimit (𝕜 : Type u) {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (a : ℕ → E) (x : E) : Prop :=
  Tendsto a atTop (@nhds E (C12DualPairSpec.DualPairTopologyValue 𝕜 E
    (E →L[𝕜] 𝕜) (topDualPairing 𝕜 E)) x)

/-- Use the complete order only for taking limits and infima. -/
def value (r : WithTop ℝ) : EReal := WithBot.some r

def Attainment : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E],
    C04CanonicalMap.Spec.IsReflexiveValue 𝕜 E →
    ∀ (K : Set E) (J : K → WithTop ℝ), K.Nonempty →
    (∀ (a : ℕ → K) (x : E), WeakLimit 𝕜 (fun n => (a n : E)) x → x ∈ K) →
    (∃ b : ℝ, ∀ x, (b : WithTop ℝ) ≤ J x) →
    (∃ x, J x ≠ ⊤) →
    (∀ (a : ℕ → K) (x : K), WeakLimit 𝕜 (fun n => (a n : E)) (x : E) →
      value (J x) ≤ liminf (fun n => value (J (a n))) atTop) →
    (∃ a : ℕ → K, Bornology.IsBounded (Set.range (fun n => (a n : E))) ∧
      Tendsto (fun n => value (J (a n))) atTop (𝓝 (⨅ x, value (J x)))) →
    ∃ u : K, J u ≠ ⊤ ∧ ∀ x, J u ≤ J x

/-- Real directions, also applicable to the underlying real space of a complex space.
The real representative g need only agree with the energy near zero. -/
def FirstVariation : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (w : E) (Z : Submodule ℝ E),
    K = {x | x - w ∈ Z} →
    ∀ (J : K → WithTop ℝ) (u : K), J u ≠ ⊤ → (∀ x, J u ≤ J x) →
    ∀ z ∈ Z, ∃ line : ℝ → K, (∀ t, (line t : E) = (u : E) + t • z) ∧
      ∀ (g : ℝ → ℝ) (d : ℝ), (∀ᶠ t in 𝓝 (0 : ℝ), J (line t) = (g t : WithTop ℝ)) →
        HasDerivAt g d 0 → d = 0

end FourVolumes.EQ01.DirectMethod
