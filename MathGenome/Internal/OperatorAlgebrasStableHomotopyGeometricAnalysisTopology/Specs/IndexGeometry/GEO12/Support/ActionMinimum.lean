import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLength

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength
namespace IndexGeometry.GEO12.ActionMinimum
variable {M : Manifold} (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (γ : ℝ → M)

def SmoothRoot : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (fun r : ℝ => γ (r ^ 2))
    (Set.Icc 0 (Real.sqrt (backwardTime t₀ t)))

def InitialBound : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ σ ∈ Set.Ioc 0 (backwardTime t₀ t), σ ≤ δ →
    Real.sqrt (speedSq (g (t₀ - σ)) γ (Set.Icc 0 (backwardTime t₀ t)) σ) ≤ C / Real.sqrt σ

/-- Differentiate in the fixed chart centred at γ σ, as in parallelTangent.
The terminal derivative is one-sided. -/
def Equation : Prop :=
  let I := Set.Icc 0 (backwardTime t₀ t)
  let X := velocity γ I
  ∀ σ ∈ Set.Ioc 0 (backwardTime t₀ t),
    let y := γ σ
    let h := g (t₀ - σ)
    HasDerivWithinAt (fun s => components y (γ s) (X s))
      (components y y ((1/2 : ℝ) • gradient h (scalar h) y -
        (2 : ℝ) • sharp h y (ricci h y (X σ)) - (2 * σ)⁻¹ • X σ -
        leviCivita h (extend y (X σ)) y (X σ))) I σ

end IndexGeometry.GEO12.ActionMinimum

namespace Specs.IndexGeometry.GEO12.ActionMinimum
open _root_.IndexGeometry.GEO12.ActionMinimum

def attainment : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T t₀ : ℝ) (p : M) (t : ℝ) (x : M),
    Closed M → IsFlow g (Set.Ico 0 T) → RegularDomain T t₀ p t x →
    ∃ γ, Admissible g t₀ p t x γ ∧ action g t₀ t γ = leastAction g t₀ p t x ∧
      ∀ η, Admissible g t₀ p t x η → action g t₀ t γ ≤ action g t₀ t η

def regularity : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T t₀ : ℝ) (p : M) (t : ℝ) (x : M),
    Closed M → IsFlow g (Set.Ico 0 T) → RegularDomain T t₀ p t x →
    ∀ γ, Admissible g t₀ p t x γ → action g t₀ t γ = leastAction g t₀ p t x →
      SmoothRoot t₀ t γ ∧ InitialBound g t₀ t γ ∧ Equation g t₀ t γ

end Specs.IndexGeometry.GEO12.ActionMinimum
