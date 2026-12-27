import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.DiracObstruction

open P102.U4 TopologicalSpace Set
open scoped ContDiff RealInnerProductSpace
namespace JointAnalysis.AN11.Expected

/-- Includes embedded hypersurface parametrizations (d = m+1).
The covector annihilates every parametrized tangent vector. -/
def hypersurfaceRestriction : Prop :=
  ∀ {m d : ℕ} {W : Opens (Space m)} {U : Opens (Space d)}
    (i : Space m → Space d) (u : DistributionSpace ℂ U),
    MapsTo i W U → ContDiffOn ℝ ∞ i W →
    (∀ x ∈ W, ∀ η : Space d, η ≠ 0 →
      (∀ v, ⟪η, fderiv ℝ i x v⟫ = 0) → (i x, η) ∉ wavefrontSetValue u) →
    ∃! w : DistributionSpace ℂ W, IsPullbackLimit i u w

/-- Compare the actual restrictions of both distributions to overlap domains.
The chart carries points from Y to X and tests in the same direction. -/
def restrictionOverlap : Prop :=
  ∀ {m d : ℕ} {W Z X Y : Opens (Space m)} {U : Opens (Space d)}
    (i j : Space m → Space d) (u : DistributionSpace ℂ U)
    (w : DistributionSpace ℂ W) (z : DistributionSpace ℂ Z),
    MapsTo i W U → ContDiffOn ℝ ∞ i W →
    MapsTo j Z U → ContDiffOn ℝ ∞ j Z →
    IsPullbackLimit i u w → IsPullbackLimit j u z →
    ∀ (hx : X ≤ W) (hy : Y ≤ Z) (g : SmoothChart X Y),
    EqOn j (i ∘ g.toFun) Y →
    ∃ A : TestSpace ℂ Y →L[ℂ] TestSpace ℂ X, g.HasTestTransportGraph A ∧
      restrictDistribution hy z = (restrictDistribution hx w).comp A

def restrictionObstruction : Prop :=
  diracWavefront ∧ diracSquares ∧
  ∀ {m d : ℕ}, m < d → ∀ (i : Space m → Space d) (x : Space m), i x = 0 →
    ∃ η : Space d, η ≠ 0 ∧ (∀ v, ⟪η, fderiv ℝ i x v⟫ = 0) ∧
      (i x, η) ∈ wavefrontSetValue (pointMass ℂ (Ambient d) 0)

end JointAnalysis.AN11.Expected
