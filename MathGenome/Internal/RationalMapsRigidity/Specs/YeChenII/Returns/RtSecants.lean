import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtIdentityData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs

noncomputable section

open Set Filter Metric
open scoped Topology

namespace YeChenII.RtSecantsSpec

open DiskSpec RatdefsSpec DegreeDefsSpec RtIdentityDataSpec
open D12Complex.Mobius (Coefficients Regular mobiusMap)

/-- The local analytic data of the short-return argument. The fixed Möbius coordinate places the chosen critical point
at infinity. The fields are used upstream to choose the marked centers. -/
structure Data where
  degree : ℕ
  degree_ge : 2 ≤ degree
  f : Rat degree
  l : Filter ℕ
  U : ℕ → Set ℂ
  Y : ℕ → ℂ → S
  h : ℕ → ℕ
  p : ℕ → ℕ
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  z₀ : ℕ → ℂ
  pole : S
  pole_critical : pole ∈ criticalSet Set.univ f.val
  coord : Coefficients
  coord_regular : Regular coord
  coord_pole : mobiusMap coord pole = sphereInfty

abbrev Data.D (s : Data) := closedBall s.center s.radius
abbrev Data.M (s : Data) (n j : ℕ) := identityReturnMap s.f (s.U n) (s.Y n) j
abbrev Data.dom (s : Data) (n j : ℕ) := identityReturnDomain s.f (s.U n) (s.Y n) j
abbrev Data.H (s : Data) (n : ℕ) := s.M n (s.h n)
abbrev Data.Dh (s : Data) (n : ℕ) := identityReturnDisplacement s.f (s.U n) (s.Y n) (s.z₀ n) (s.h n)
abbrev Data.d (s : Data) (n : ℕ) := identityReturnDisplacement s.f (s.U n) (s.Y n) (s.z₀ n) (s.p n)
abbrev Data.eps (s : Data) (n : ℕ) := identityReturnEpsilon s.f (s.U n) (s.Y n) s.D (s.z₀ n) (s.h n)
abbrev Data.rho (s : Data) (n : ℕ) := identityReturnScale s.f (s.U n) (s.Y n) s.D (s.z₀ n) (s.h n) (s.p n)

def Data.ValidAt (s : Data) (n : ℕ) : Prop :=
  s.z₀ n ∈ ball s.center (s.radius / 2) ∧
  PlaneSphereUnivalentOn (s.U n) (s.Y n) ∧
  IsMinimizingIdentityReturn s.f (s.U n) (s.Y n) s.D (s.z₀ n) (s.h n) (s.p n) ∧
  (∃ W, s.D ⊆ W ∧ W ⊆ s.dom n (s.h n) ∧ HolomorphicOn W (s.H n)) ∧
  (∀ j < s.h n,
    PlaneSphereUnivalentOn (ball s.center s.radius) (ratIterate s.f j ∘ s.Y n) ∧
    s.pole ∉ (ratIterate s.f j ∘ s.Y n) '' ball s.center s.radius) ∧
  0 < ‖s.d n‖ ∧ ‖s.d n‖ ≤ ‖s.Dh n‖

def Data.Valid (s : Data) : Prop :=
  (∀ᶠ n in s.l, s.ValidAt n) ∧ Tendsto s.eps s.l (𝓝 0)

/-- Secant estimates for strict prefixes, uniform over admissible inputs
and intermediate times. The multiplicative error is complex. -/
def shortReturnSecants_type : Prop :=
  ∀ s : Data, s.Valid → ∀ A > (0 : ℝ),
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in s.l,
      ∀ (j : ℕ) (a b : ℂ), 0 < j → j < s.h n →
        b ∈ s.U n → a ∈ s.dom n j → s.M n j a = b →
        ‖a - s.z₀ n‖ + ‖b - s.z₀ n‖ ≤ A * s.rho n →
        s.H n a ≠ a ∧
        (∃ e : ℂ, ‖e‖ ≤ C * ‖s.Dh n‖ ∧
          deriv (s.M n j) a = (s.H n b - b) / (s.H n a - a) * (1 + e)) ∧
        ‖deriv (s.M n j) a - 1‖ ≤ C * Real.sqrt (s.eps n) ∧
        ball a r ⊆ s.dom n j ∧ HolomorphicOn (ball a r) (s.M n j) ∧
        ∀ z ∈ ball a r, ‖iteratedDeriv 2 (s.M n j) z‖ ≤ C

/-- The sharper derivative estimate for a minimizer, including the full return. -/
def minimizingReturnDerivatives_type : Prop :=
  ∀ s : Data, s.Valid →
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in s.l,
      ‖deriv (s.M n (s.p n)) (s.z₀ n) - 1‖ ≤ C * s.eps n ∧
      ball (s.z₀ n) r ⊆ s.dom n (s.p n) ∧
      HolomorphicOn (ball (s.z₀ n) r) (s.M n (s.p n)) ∧
      ∀ z ∈ ball (s.z₀ n) r, ‖iteratedDeriv 2 (s.M n (s.p n)) z‖ ≤ C

/-- The rescaled first-order expansion on every compact plane set. -/
def minimizingReturnZoom_type : Prop :=
  ∀ s : Data, s.Valid → ∀ v : ℂ,
    Tendsto (fun n => s.d n / (‖s.d n‖ : ℂ)) s.l (𝓝 v) →
    LimitSpec.TendstoLocallyUniformlyOn s.l dist
      (fun n => (fun u : ℂ => s.z₀ n + (s.rho n : ℂ) * u) ⁻¹' s.dom n (s.p n))
      (fun n u => (((s.M n (s.p n) (s.z₀ n + (s.rho n : ℂ) * u) - s.z₀ n) /
        (s.rho n : ℂ)) - u) / (Real.sqrt (s.eps n) : ℂ))
      univ (fun _ => v)

end YeChenII.RtSecantsSpec
