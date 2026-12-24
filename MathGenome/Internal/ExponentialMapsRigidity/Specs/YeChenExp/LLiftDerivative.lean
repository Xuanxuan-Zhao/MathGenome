import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftImage
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section

open Filter Set
open scoped Topology Asymptotics

namespace Specs.YeChenExp.LLiftDerivative

open Base CPuzzleDef Limits M131 MRegime MSingularSet Scales

/-- The positive iterate in the common rescaled coordinate. -/
abbrev liftMap (c : ℂ) (r : ℕ → ℝ) (J : ℕ → ℂ → ℂ) (m : ℕ → ℕ)
    (n : ℕ) (z : ℂ) : ℂ :=
  (Exp.f c)^[m n] (J n z) / (r n : ℂ)

/-- The source and lift hypotheses, including eventual definition on compact subsets. -/
structure LiftSetting (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (V : Set ℂ) (O : ℕ → Set ℂ) (J : ℕ → ℂ → ℂ)
    (m : ℕ → ℕ) : Prop where
  regime : MRegime c μ
  boundary : PuzzleBoundary c Γ
  scale : IsScale U r
  domain : D12Complex.IsDomain V
  one_mem : (1 : ℂ) ∈ V
  source_bounded : ∃ R : ℝ, ∀ᶠ n in freeFilter U, ‖J n 1‖ ≤ R
  field_norm : ∀ n, ‖μ (J n 1)‖ = 1
  disk_error : UniformDiskError μ (fun n => J n 1)
  exhaustion : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in freeFilter U, K ⊆ O n
  univalent : ∀ᶠ n in freeFilter U,
    1 ≤ m n ∧ UnivalentOn (O n) (J n) ∧ UnivalentOn (O n) (liftMap c r J m n)

/-- The marked disk has fixed radius and the inner scale has positive lower limit. -/
structure DerivativeMark (U : FreeUltrafilter) (V : Set ℂ) (F : ℕ → ℂ → ℂ)
    (v : ℕ → ℂ) (ρ : ℝ) (d : ℕ → ℝ) : Prop where
  compact : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ V ∧ ∀ᶠ n in freeFilter U, v n ∈ K
  disk : ∀ᶠ n in freeFilter U, disk (v n) ρ ⊆ V
  value_bounded : ∃ R : ℝ, ∀ᶠ n in freeFilter U, ‖F n (v n)‖ ≤ R
  scale_lower : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in freeFilter U, δ ≤ d n

/-- The inner derivative estimate (16.4), including existence of the finite
limits of both quotients when the scale is allowed to diverge. -/
def liftDerivative_bound_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (V : Set ℂ) (O : ℕ → Set ℂ) (J : ℕ → ℂ → ℂ) (m : ℕ → ℕ)
    (v : ℕ → ℂ) (ρ : ℝ) (d : ℕ → ℝ),
    let F := liftMap c r J m
    let B := closedSingularSet c U r
    LiftSetting c μ Γ U r V O J m → 0 < ρ → DerivativeMark U V F v ρ d →
    ∃ a b : ℝ,
      Tendsto (fun n => ‖deriv (F n) (v n)‖ / d n) (freeFilter U) (𝓝 a) ∧
      Tendsto (fun n => Metric.infDist (F n (v n)) B / d n) (freeFilter U) (𝓝 b) ∧
      ρ * a ≤ 4 * b ∧ (Tendsto d (freeFilter U) atTop → a = 0 ∧ b = 0)

/-- The product-limit consequences of (16.4), with a common radius and a
scale lower bound that may depend on the outer row. -/
def liftDerivative_product_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (W U : FreeUltrafilter) (r : ℕ → ℝ)
    (V : ℕ → Set ℂ) (O : ℕ → ℕ → Set ℂ) (J : ℕ → ℕ → ℂ → ℂ) (m : ℕ → ℕ → ℕ)
    (v w : ℕ → ℕ → ℂ) (ρ : ℝ) (d : ℕ → ℕ → ℝ),
    let F := fun h => liftMap c r (J h) (m h)
    let B := closedSingularSet c U r
    let l := jointFilter (freeFilter W) (freeFilter U)
    let a := fun p : ℕ × ℕ => ‖deriv (F p.1 p.2) (v p.1 p.2)‖
    let b := fun p : ℕ × ℕ => ‖F p.1 p.2 (v p.1 p.2) - w p.1 p.2‖
    let s := fun p : ℕ × ℕ => d p.1 p.2
    0 < ρ →
    (∀ᶠ h in freeFilter W,
      LiftSetting c μ Γ U r (V h) (O h) (J h) (m h) ∧
      DerivativeMark U (V h) (F h) (v h) ρ (d h) ∧
      ∀ᶠ n in freeFilter U, w h n ∈ B) →
    ((b =o[l] s) → a =o[l] s) ∧ ((b =O[l] s) → a =O[l] s)

end Specs.YeChenExp.LLiftDerivative
