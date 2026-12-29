import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PositiveOperators

noncomputable section
open ExpandedFA.Unbounded Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.D03_07.Expected
open PositiveOperators.Expected
universe u

def Criteria (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (K : ℕ → ClosedSubmodule 𝕜 H) (L : ClosedSubmodule 𝕜 H)
    (A : ∀ n, Operator 𝕜 (K n) (K n)) (B : Operator 𝕜 L L),
    (∀ n, NonnegativeSelfAdjointValue (A n)) → NonnegativeSelfAdjointValue B →
    ∀ r : {r : ℝ // 0 < r},
    let R := StrongConvergenceValue (fun n => projectedResolventValue (K n) (A n) r)
      (projectedResolventValue L B r)
    let S := fun n => projectedHeatValue (K n) (A n)
    let T := projectedHeatValue L B
    (R ↔ StrongAwayFromZeroValue S T) ∧
    (R → (StrongDownToZeroValue S T ↔
      StrongConvergenceValue (fun n => projectionValue (K n)) (projectionValue L)))

abbrev scalar {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (K : ClosedSubmodule 𝕜 H) (n : ℕ) : Operator 𝕜 K K :=
  (n • (LinearMap.id : K →ₗ[𝕜] K)).toPMap ⊤

def Example (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [Nontrivial H],
    let K : ClosedSubmodule 𝕜 H := ⊤
    let L : ClosedSubmodule 𝕜 H := ⊥
    let S := fun n => projectedHeatValue K (scalar K n)
    let T := projectedHeatValue L (scalar L 0)
    (∀ n, NonnegativeSelfAdjointValue (scalar K n)) ∧
    NonnegativeSelfAdjointValue (scalar L 0) ∧
    (∀ n t x, S n t x = (Real.exp (-(n : ℝ) * (t : ℝ)) : 𝕜) • x) ∧
    (∀ t, T t = 0) ∧ StrongAwayFromZeroValue S T ∧
    (∀ r, StrongConvergenceValue (fun n => projectedResolventValue K (scalar K n) r)
      (projectedResolventValue L (scalar L 0) r)) ∧
    ¬ StrongDownToZeroValue S T ∧
    ∀ (n : ℕ) (b : ℝ), 0 < b →
      sSup ((fun t : ℝ => Real.exp (-(n : ℝ) * t)) '' Set.Ioc 0 b) = 1

def realCriteria : Prop := Criteria.{u} ℝ
def complexCriteria : Prop := Criteria.{u} ℂ
def realExample : Prop := Example.{u} ℝ
def complexExample : Prop := Example.{u} ℂ
end FourVolumes.EQ01.D03_07.Expected
