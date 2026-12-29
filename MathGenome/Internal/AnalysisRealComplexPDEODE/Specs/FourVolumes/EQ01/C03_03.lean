import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Hadamard
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Lp.ProdLp

namespace Specs.FourVolumes.EQ01
universe u v w z

def aPrioriEstimate : Prop :=
  ∀ {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {X : Type v} {D : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] [CompleteSpace X] [CompleteSpace D]
    (T : X →L[𝕜] D),
    (Function.Bijective T → ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖T x‖) ∧
    (∀ C : ℝ, (∀ x, ‖x‖ ≤ C * ‖T x‖) →
      Function.Injective T ∧ IsClosed (Set.range T) ∧
      (DenseRange T → WellPosed (fun d x => T x = d)))

def rightShiftExample : Prop :=
  ∀ (𝕜 : Type u) [NontriviallyNormedField 𝕜],
    let H := lp (fun _ : ℕ => 𝕜) 2
    ∃ S : H →ₗᵢ[𝕜] H, (∀ x, S x 0 = 0) ∧ (∀ x n, S x (n+1) = x n) ∧
      (∀ y : H, y 0 ≠ 0 → y ∉ Set.range S) ∧ ¬ Function.Surjective S

def closedGraphDomain : Prop :=
  ∀ {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {X : Type v} {Y : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y]
    (U : Submodule 𝕜 X) (A : U →ₗ[𝕜] Y),
    IsClosed (Set.range fun x : U => ((x : X), A x)) →
    ∃ G : Submodule 𝕜 (WithLp 1 (X × Y)), CompleteSpace G ∧
      ∃ e : U ≃ₗ[𝕜] G, ∀ x, (e x).val = WithLp.toLp 1 ((x : X), A x) ∧
        ‖e x‖ = ‖(x : X)‖ + ‖A x‖

def boundaryBound : Prop :=
  ∀ {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {X : Type v} {Y : Type w} {Z : Type z}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (U : Submodule 𝕜 X) (A : U →ₗ[𝕜] Y) (B : U →ₗ[𝕜] Z),
    (∃ C : ℝ, ∀ x : U, ‖(A x, B x)‖ ≤ C * (‖(x : X)‖ + ‖A x‖)) ↔
    (∃ C : ℝ, ∀ x : U, ‖B x‖ ≤ C * (‖(x : X)‖ + ‖A x‖))

end Specs.FourVolumes.EQ01
