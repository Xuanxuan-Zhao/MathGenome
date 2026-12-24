import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FlowExist
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Specs.YeChenII.Iterate

open FlowExist

/-- Compact-uniform first-order expansion, with eventual domain containment. -/
def ExpansionOn (U : Set ℂ) (D : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ)
    (h : ℕ → ℝ) (V : ℂ → ℂ) : Prop :=
  ∀ C : Set ℂ, IsCompact C → C ⊆ U → ∀ η > 0,
    ∀ᶠ n in atTop, C ⊆ D n ∧
      ∀ z ∈ C, ‖F n z - z - h n • V z‖ ≤ h n * η

def SmallSteps (h : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < h n) ∧ Tendsto h atTop (𝓝 0)

/-- A family of initial points with all its reference trajectories defined
through the given time, with direction `s = 1` or `s = -1`. -/
def TimeFamily (X : Field) (s T : ℝ) (K : Set ℂ) : Prop :=
  IsCompact K ∧ K ⊆ X.domain ∧ 0 ≤ T ∧
    ∀ x ∈ K, ∀ t ∈ Icc 0 T, s * t ∈ (timeInterval X x).carrier

def Trace (X : Field) (s T : ℝ) (K : Set ℂ) : Set ℂ :=
  (fun q : ℝ × ℂ => flow X (s * q.1) q.2) '' (Icc 0 T ×ˢ K)

def UniformIteration (X : Field) (s T : ℝ) (K : Set ℂ)
    (D : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ) (h : ℕ → ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Icc 0 T,
    (∀ j ≤ ⌊t / h n⌋₊, (F n)^[j] x ∈ D n) ∧
    ‖(F n)^[⌊t / h n⌋₊] x - flow X (s * t) x‖ < η

/-- The cumulative error bound also applies at the first exit, if there is one.
The error constant tends to zero independently of the time and initial point. -/
def IterationEstimate : Prop :=
  ∀ (X : Field), DifferentiableOn ℂ (velocity X) X.domain →
    ∀ (s T : ℝ) (K : Set ℂ), (s = 1 ∨ s = -1) → TimeFamily X s T K →
    ∀ (U : Set ℂ), IsOpen U → Trace X s T K ⊆ U → U ⊆ X.domain →
    ∀ (D : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ) (h : ℕ → ℝ), SmallSteps h →
      ExpansionOn U D F h (fun z => s • velocity X z) →
      ∃ (B : Set ℂ) (L : ℝ) (r : ℕ → ℝ), IsCompact B ∧
        Trace X s T K ⊆ interior B ∧ B ⊆ U ∧ 0 ≤ L ∧
        (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, B ⊆ D n ∧
          ∀ x ∈ K, ∀ k : ℕ, k * h n ≤ T →
            (∀ j < k, (F n)^[j] x ∈ B) →
            ‖(F n)^[k] x - flow X (s * (k * h n)) x‖ ≤
              k * h n * r n * Real.exp (L * (k * h n))) ∧
        UniformIteration X s T K D F h

def PositiveTimes : Prop :=
  ∀ (X : Field), DifferentiableOn ℂ (velocity X) X.domain →
    ∀ (F : ℕ → ℂ → ℂ) (h : ℕ → ℝ), SmallSteps h →
    (∀ n, DifferentiableOn ℂ (F n) X.domain) →
    ExpansionOn X.domain (fun _ => X.domain) F h (velocity X) →
    ∀ (T : ℝ) (K : Set ℂ), TimeFamily X 1 T K →
      UniformIteration X 1 T K (fun _ => X.domain) F h

def LocalInverses : Prop :=
  ∀ (X : Field), DifferentiableOn ℂ (velocity X) X.domain →
    ∀ (F : ℕ → ℂ → ℂ) (h : ℕ → ℝ), SmallSteps h →
    (∀ n, DifferentiableOn ℂ (F n) X.domain) →
    ExpansionOn X.domain (fun _ => X.domain) F h (velocity X) →
    ∀ (C : Set ℂ), IsCompact C → C ⊆ X.domain →
    ∃ (W : Set ℂ) (G : ℕ → ℂ → ℂ) (ρ M : ℝ),
      IsOpen W ∧ C ⊆ W ∧ W ⊆ X.domain ∧ 0 < ρ ∧ 0 ≤ M ∧
      (∀ᶠ n in atTop, DifferentiableOn ℂ (G n) W ∧
        ∀ z ∈ W, closedBall z ρ ⊆ X.domain ∧
          G n z ∈ ball z ρ ∧
          (∀ w ∈ closedBall z ρ, F n w = z ↔ w = G n z) ∧
          ‖deriv (F n) z - 1‖ ≤ M * h n) ∧
      ExpansionOn W (fun _ => W) G h (fun z => -velocity X z)

def NegativeTimes : Prop :=
  ∀ (X : Field), DifferentiableOn ℂ (velocity X) X.domain →
    ∀ (F : ℕ → ℂ → ℂ) (h : ℕ → ℝ), SmallSteps h →
    (∀ n, DifferentiableOn ℂ (F n) X.domain) →
    ExpansionOn X.domain (fun _ => X.domain) F h (velocity X) →
    ∀ (T : ℝ) (K : Set ℂ), TimeFamily X (-1) T K →
    ∃ (W : Set ℂ) (G : ℕ → ℂ → ℂ), IsOpen W ∧ Trace X (-1) T K ⊆ W ∧ W ⊆ X.domain ∧
      (∀ᶠ n in atTop, DifferentiableOn ℂ (G n) W ∧ MapsTo (G n) W X.domain ∧
        Set.EqOn (F n ∘ G n) id W) ∧
      UniformIteration X (-1) T K (fun _ => W) G h

end Specs.YeChenII.Iterate
