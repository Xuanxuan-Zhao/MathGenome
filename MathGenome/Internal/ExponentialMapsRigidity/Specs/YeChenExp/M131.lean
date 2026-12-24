import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MChartShrink
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

noncomputable section

open D12Complex Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.M131

open Base (UnivalentOn disk planeArea)
open Specs.YeChenExp.Field (LocallyL1ConvergesOn pullback)
open Limits (CompactConvergesOn FreeUltrafilter freeFilter)

abbrev chartScale (I : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  deriv (I n) (a n)

abbrev normalizedChart (I : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (I n z - I n (a n)) / chartScale I a n

abbrev chartPhase (I : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (μ : ℂ → ℂ) (n : ℕ) : ℂ :=
  μ (I n (a n)) * (starRingEnd ℂ (chartScale I a n) / chartScale I a n)

abbrev limitCoefficient (Q : ℂ → ℂ) (ω : ℂ) (z : ℂ) : ℂ :=
  ω * (starRingEnd ℂ (deriv Q z) / deriv Q z)

/-- Uniform vanishing of the normalized disk errors at all the marks.
The positive disk area is cleared from both sides of the inequality. -/
def UniformDiskError (μ : ℂ → ℂ) (x : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (t : ℝ), 0 < t → t < δ →
      (∫⁻ z in disk (x n) t, ‖μ z - μ (x n)‖ₑ ∂planeArea) <
        ENNReal.ofReal (Real.pi * t ^ 2 * ε)

def ChartPullbackData (l : Filter ℕ) (c : ℂ) (O : ℕ → Set ℂ) (V : Set ℂ)
    (I : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (v : ℂ) (m : ℕ → ℕ) (μ : ℂ → ℂ) : Prop :=
  c ≠ 0 ∧ IsDomain V ∧ v ∈ V ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in l, K ⊆ O n) ∧
  (∀ᶠ n in l, UnivalentOn (O n) (I n)) ∧ Tendsto a l (𝓝 v) ∧
  (∀ᶠ n in l, I n (a n) ∈ Julia.J c) ∧
  (∃ R : ℝ, ∀ᶠ n in l, ‖I n (a n)‖ ≤ R) ∧
  (∃ W : Set ℂ, IsOpen W ∧ v ∈ W ∧
    (TendstoLocallyUniformlyOn (fun n => (Exp.f c)^[m n] ∘ I n)
      (fun _ => (0 : ℂ)) l W ∨
      (Tendsto m l atTop ∧ ∀ᶠ n in l, UnivalentOn W ((Exp.f c)^[m n] ∘ I n)))) ∧
  AEMeasurable μ planeArea ∧ (∀ n, ‖μ (I n (a n))‖ = 1) ∧
  UniformDiskError μ (fun n => I n (a n))

def PullbackLimit (l : Filter ℕ) (O : ℕ → Set ℂ) (V : Set ℂ)
    (I : ℕ → ℂ → ℂ) (v : ℂ) (μ Q : ℂ → ℂ) (ω : ℂ) : Prop :=
  UnivalentOn V Q ∧ Q v = 0 ∧ deriv Q v = 1 ∧ ‖ω‖ = 1 ∧
    LocallyL1ConvergesOn l O V (fun n => pullback (I n) μ) (limitCoefficient Q ω)

/-- Lemma 13.1. The convergence assertion applies to every choice of limits,
including when convergence takes place along a subsequence or free ultrafilter. -/
def lebesgue_chart_pullback_type : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (c : ℂ) (O : ℕ → Set ℂ) (V : Set ℂ)
    (I : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (v : ℂ) (m : ℕ → ℕ) (μ : ℂ → ℂ),
    ChartPullbackData l c O V I a v m μ →
    Tendsto (chartScale I a) l (𝓝 0) ∧
    ∀ (Q : ℂ → ℂ) (ω : ℂ),
      CompactConvergesOn l O V (normalizedChart I a) Q →
      Tendsto (chartPhase I a μ) l (𝓝 ω) →
      PullbackLimit l O V I v μ Q ω

def lebesgue_chart_pullback_ultralimit_type : Prop :=
  ∀ (U : FreeUltrafilter) (c : ℂ) (O : ℕ → Set ℂ) (V : Set ℂ)
    (I : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (v : ℂ) (m : ℕ → ℕ) (μ : ℂ → ℂ),
    ChartPullbackData (freeFilter U) c O V I a v m μ →
    ∃ (Q : ℂ → ℂ) (ω : ℂ),
      CompactConvergesOn (freeFilter U) O V (normalizedChart I a) Q ∧
      Tendsto (chartPhase I a μ) (freeFilter U) (𝓝 ω) ∧
      PullbackLimit (freeFilter U) O V I v μ Q ω

def lebesgue_chart_pullback_subsequence_type : Prop :=
  ∀ (c : ℂ) (O : ℕ → Set ℂ) (V : Set ℂ) (I : ℕ → ℂ → ℂ)
    (a : ℕ → ℂ) (v : ℂ) (m : ℕ → ℕ) (μ : ℂ → ℂ),
    ChartPullbackData atTop c O V I a v m μ →
    ∃ (φ : ℕ → ℕ) (Q : ℂ → ℂ) (ω : ℂ), StrictMono φ ∧
      CompactConvergesOn atTop (O ∘ φ) V (normalizedChart I a ∘ φ) Q ∧
      Tendsto (chartPhase I a μ ∘ φ) atTop (𝓝 ω) ∧
      PullbackLimit atTop (O ∘ φ) V (I ∘ φ) v μ Q ω

end Specs.YeChenExp.M131
