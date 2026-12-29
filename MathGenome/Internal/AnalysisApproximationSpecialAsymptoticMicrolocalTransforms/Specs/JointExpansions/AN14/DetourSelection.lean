import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GermChains
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.InfiniteSum

open Filter Metric Set Topology
namespace JointExpansions.AN14.Detour

/-- Use the filled-in value at removable singularities. Poles never qualify. -/
def Hit (γ : ℝ → ℂ) (Y : ℝ → ℂ → ℂ) (κ : ℂ) (r t : ℝ) : Prop :=
  ∃ v, sphericalValue (Y t) (γ t) = some v ∧ ‖v - κ‖ ≤ r/4

def Disk (γ : ℝ → ℂ) (Y : ℝ → ℂ → ℂ) (κ : ℂ) (r t ρ : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, Y t =ᶠ[𝓝[≠] (γ t)] g ∧ AnalyticOnNhd ℂ g (closedBall (γ t) ρ) ∧
    1 ≤ ‖deriv g (γ t)‖ ∧ ρ = r / ‖deriv g (γ t)‖ ∧
    ∀ x ∈ sphere (γ t) ρ, r/2 ≤ ‖g x - κ‖

/-- Padded with (L,0) from the first unsuccessful search onwards. -/
structure Selection (γ : ℝ → ℂ) (Y : ℝ → ℂ → ℂ) (κ : ℂ) (L r s : ℝ)
    (c ρ : ℕ → ℝ) : Prop where
  start : s ∈ Ico (L/2) L
  bounds : ∀ n, c n ∈ Icc s L
  stopped : ∀ n, c n = L → ρ n = 0
  active : ∀ n, c n < L → Hit γ Y κ r (c n) ∧ 0 < ρ n ∧
    0 < c n - ρ n ∧ c n + ρ n < L ∧ Disk γ Y κ r (c n) (ρ n)
  initial : ∀ t ∈ Ico s (c 0), ¬ Hit γ Y κ r t
  gap : ∀ n, ∀ t ∈ Ico (c n + ρ n) (c (n+1)), ¬ Hit γ Y κ r t
  separation : ∀ i j, i < j → c i + ρ i ≤ c j
  sum : Summable ρ
  length : ∑' n, ρ n ≤ L
  limit : Tendsto c atTop (𝓝 L)
  uncovered : ∀ t ∈ Ico s L, (∀ n, t ∉ Ico (c n) (c n + ρ n)) →
    ∀ v, sphericalValue (Y t) (γ t) = some v → r/4 ≤ ‖v - κ‖

end JointExpansions.AN14.Detour

open JointExpansions.AN14
namespace Specs.JointExpansions.AN14

def detourSelectionType : Prop :=
  ∀ {A B C : ℂ × ℂ → ℂ} {κ : ℂ} {L : ℝ} {γ : ℝ → ℂ} {Y : ℝ → ℂ → ℂ},
    0 < L → Isometry γ → MerChain (Ico 0 L) γ Y →
    AnalyticAt ℂ A (γ L,κ) → AnalyticAt ℂ B (γ L,κ) → AnalyticAt ℂ C (γ L,κ) →
    (∃ W ∈ 𝓝 (γ L,κ), ∀ t ∈ Ico 0 L, ∀ y : ℂ → ℂ,
      AnalyticAt ℂ y (γ t) → Y t =ᶠ[𝓝[≠] (γ t)] y → (γ t,y (γ t)) ∈ W →
      ∀ᶠ x in 𝓝 (γ t), HasDerivAt (deriv y)
        (A (x,y x) * (deriv y x)^2 + B (x,y x) * deriv y x + C (x,y x)) x) →
    ExtendsAcross MeromorphicAt (Ico 0 L) γ Y L (γ L) ∨
      ∀ ε : ℝ, 0 < ε → ∃ r s : ℝ, 0 < r ∧ r < ε ∧
        ∃ c ρ : ℕ → ℝ, Detour.Selection γ Y κ L r s c ρ

end Specs.JointExpansions.AN14
