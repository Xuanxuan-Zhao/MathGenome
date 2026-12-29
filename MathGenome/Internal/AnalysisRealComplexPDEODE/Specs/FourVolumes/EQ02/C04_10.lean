import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Legendre
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch09.OrdinarySeries

namespace FourVolumes.EQ02
open D13Unified.Ch09.HolomorphicDiscLinearIVP D13Unified.Ch09.OrdinarySeries
open Filter
open scoped ENNReal Topology

def solvesForced (R : ℝ≥0∞) (p q g : ℂ → ℂ) (a b : ℂ) (y : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ y (disc R) ∧ y 0 = a ∧ deriv y 0 = b ∧
    ∀ z ∈ disc R, deriv (deriv y) z + p z * deriv y z + q z * y z = g z

def forcedIVPStatement : Prop :=
  ∀ R : ℝ≥0∞, 0 < R → ∀ p q g : ℂ → ℂ,
    DifferentiableOn ℂ p (disc R) → DifferentiableOn ℂ q (disc R) →
    DifferentiableOn ℂ g (disc R) → ∀ a b : ℂ, ∃ y : ℂ → ℂ,
      solvesForced R p q g a b y ∧ HasSeriesOnDisc R y (taylorCoeff y) ∧
      ∀ v, solvesForced R p q g a b v → Set.EqOn v y (disc R)

noncomputable def wr (u v : ℂ → ℂ) (z : ℂ) := u z * deriv v z - deriv u z * v z

def homogeneousAt (p q u : ℂ → ℂ) (z : ℂ) : Prop :=
  deriv (deriv u) z + p z * deriv u z + q z * u z = 0

def ordinaryConverseStatement : Prop :=
  ∀ u v : ℂ → ℂ, AnalyticAt ℂ u 0 → AnalyticAt ℂ v 0 → wr u v 0 ≠ 0 →
    ∃ P Q : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ Q 0 ∧
      (∀ᶠ z in 𝓝 0, homogeneousAt P Q u z ∧ homogeneousAt P Q v z) ∧
      ∀ p q : ℂ → ℂ, (∀ᶠ z in 𝓝[≠] 0, homogeneousAt p q u z ∧ homogeneousAt p q v z) →
        p =ᶠ[𝓝[≠] 0] P ∧ q =ᶠ[𝓝[≠] 0] Q

def singularPairStatement : Prop :=
  let u : ℂ → ℂ := fun _ => 1
  let v : ℂ → ℂ := fun z => z^2
  Differentiable ℂ u ∧ Differentiable ℂ v ∧
  (∀ z, wr u v z = 2*z) ∧
  (∀ z : ℂ, z ≠ 0 → homogeneousAt (fun w => -1/w) 0 u z ∧
    homogeneousAt (fun w => -1/w) 0 v z) ∧
  (∀ a b : ℂ, (∀ᶠ z in 𝓝[≠] 0, a*u z + b*v z = 0) → a = 0 ∧ b = 0) ∧
  ¬ ∃ P : ℂ → ℂ, ContinuousAt P 0 ∧ P =ᶠ[𝓝[≠] 0] (fun z => -1/z)

def ordinaryAndLegendreStatement : Prop :=
  (∀ r : ℝ, 0 < r → 0 < ENNReal.ofReal r ∧ disc (ENNReal.ofReal r) = Metric.ball 0 r) ∧
  forcedIVPStatement ∧ ordinaryConverseStatement ∧ singularPairStatement ∧ legendreStatement

end FourVolumes.EQ02
