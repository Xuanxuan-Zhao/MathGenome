import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

open Set Function Metric

namespace Specs.YeChenExp.NoTrapping

/-- A holomorphic map taking a closed disk into its interior has a strictly
attracting fixed point in that disk. -/
def attracting_fixed_point_of_mapsTo_closedBall_type : Prop :=
  ∀ {U : Set ℂ} {F : ℂ → ℂ} {x : ℂ} {r : ℝ},
    0 < r → closedBall x r ⊆ U → D12Complex.HolomorphicOn U F →
    MapsTo F (closedBall x r) (ball x r) →
    ∃ z ∈ ball x r, F z = z ∧ ‖deriv F z‖ < 1

def attracting_of_mapsTo_closedBall_type : Prop :=
  ∀ {c : Exp.Parameter} {n : ℕ} {x : ℂ} {r : ℝ},
    0 < n → 0 < r → MapsTo ((Exp.f c)^[n]) (closedBall x r) (ball x r) →
    ∃ z ∈ ball x r, Exp.Attracting c n z

/-- A disk parametrized by a univalent chart traps an attracting fixed point.
The multiplier is the same in the chart and in the plane. -/
def attracting_of_mapsTo_chart_disk_type : Prop :=
  ∀ {c : Exp.Parameter} {n : ℕ} {U : Set ℂ} {φ : ℂ → ℂ} {x : ℂ} {r : ℝ},
    0 < n → 0 < r → closedBall x r ⊆ U → Base.UnivalentOn U φ →
    MapsTo ((Exp.f c)^[n]) (φ '' closedBall x r) (φ '' ball x r) →
    ∃ G : ℂ → ℂ, ∃ w ∈ ball x r,
      EqOn (φ ∘ G) (((Exp.f c)^[n]) ∘ φ) (closedBall x r) ∧
      G w = w ∧ deriv G w = Exp.multiplier c n (φ w) ∧ Exp.Attracting c n (φ w)

def no_trapping_closedBall_type : Prop :=
  ∀ {c : Exp.Parameter}, ¬ Exp.Hyperbolic c →
    ∀ {n : ℕ} {x : ℂ} {r : ℝ}, 0 < n → 0 < r →
      ¬ MapsTo ((Exp.f c)^[n]) (closedBall x r) (ball x r)

def no_trapping_chart_disk_type : Prop :=
  ∀ {c : Exp.Parameter}, ¬ Exp.Hyperbolic c →
    ∀ {n : ℕ} {U : Set ℂ} {φ : ℂ → ℂ} {x : ℂ} {r : ℝ},
      0 < n → 0 < r → closedBall x r ⊆ U → Base.UnivalentOn U φ →
      ¬ MapsTo ((Exp.f c)^[n]) (φ '' closedBall x r) (φ '' ball x r)

def no_trapping_affine_type : Prop :=
  ∀ {c : Exp.Parameter}, ¬ Exp.Hyperbolic c →
    ∀ {n : ℕ} {a b x : ℂ} {r : ℝ}, 0 < n → b ≠ 0 → 0 < r →
      ¬ MapsTo (fun z => ((Exp.f c)^[n] (a + b * z) - a) / b)
        (closedBall x r) (ball x r)

def not_hyperbolic_of_all_repelling_type : Prop :=
  ∀ {c : Exp.Parameter},
    (∀ n z, Exp.PeriodicPoint c n z → Exp.Repelling c n z) → ¬ Exp.Hyperbolic c

end Specs.YeChenExp.NoTrapping
