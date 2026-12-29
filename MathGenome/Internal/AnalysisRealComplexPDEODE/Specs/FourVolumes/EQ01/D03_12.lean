import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DirichletGraph
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_07

noncomputable section
open P102.U4 Filter Topology
open scoped NNReal Classical
namespace FourVolumes.EQ01.D03_12
open Spatial.Spec Triple.Spec Forms.Spec OperatorForm.Spec PositiveOperators.Expected
open DirichletGraph.Spec
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

variable {n : ℕ} (𝕜 : Type) [RCLike 𝕜]

abbrev core (Ω : Domain n) : Set (Energy 𝕜 n) :=
  {v | ∃ φ : Test 𝕜 Ω, P201.hUnderlying ⊤ 1 v = lpZeroExtension Ω 2 (testToDomainLp Ω 2 φ)}

structure Dirichlet (Ω : Domain n) where
  V : ClosedSubmodule 𝕜 (Energy 𝕜 n)
  K : ClosedSubmodule 𝕜 (Pivot 𝕜 n)
  i : HilbertTriple 𝕜 V K
  a : Form 𝕜 V V
  energy : (V : Set (Energy 𝕜 n)) = closure (core 𝕜 Ω)
  pivot : (K : Set (Pivot 𝕜 n)) = Set.range (lpZeroExtensionLI (𝕜 := 𝕜) Ω 2)
  inclusion : ∀ v, (i.val v : Pivot 𝕜 n) = P201.hUnderlying ⊤ 1 v.val
  gradient : ∀ v w, a v w = ∑ α ∈ Finset.univ.erase (zeroSobolevIndex n 1),
    inner 𝕜 (w.val.val α) (v.val.val α)

variable {𝕜}
abbrev flow {Ω : Domain n} (D : Dirichlet 𝕜 Ω) :=
  projectedHeatValue D.K (part D.i D.a)

def Expected (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ n : ℕ, ∃ D : ∀ Ω : Domain n, Dirichlet 𝕜 Ω,
    ∀ (O : ℕ → Domain n) (Ω : Domain n),
    let V := fun j => (D (O j)).V
    let W := (D Ω).V
    let S := fun j => flow (D (O j))
    let T := flow (D Ω)
    ((∀ w ∈ W, ∃ u : ℕ → Energy 𝕜 n, (∀ j, u j ∈ V j) ∧ Tendsto u atTop (𝓝 w)) →
      (∀ (s : ℕ → ℕ), StrictMono s → ∀ u : ℕ → Energy 𝕜 n, (∀ j, u j ∈ V (s j)) →
        ∀ w : Energy 𝕜 n, (∀ f : Energy 𝕜 n →L[𝕜] 𝕜,
          Tendsto (fun j => f (u j)) atTop (𝓝 (f w))) → w ∈ W) →
      StrongAwayFromZeroValue S T) ∧
    (Monotone O → (⋃ j, (O j : Set (Spatial.Spec.Space n))) = (Ω : Set (Spatial.Spec.Space n)) →
      ∀ b : ℝ≥0, StrongUniformOnValue S T (Set.Icc 0 b))

def realStatement := Expected ℝ
def complexStatement := Expected ℂ
end FourVolumes.EQ01.D03_12
