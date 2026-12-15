import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

open Complex Filter Metric Set
open scoped Topology

namespace OrdinaryV89.ApContourSpec

/-- Cauchy's integral formula on a disk whose closure is in the holomorphic domain. -/
def cauchyIntegralFormula : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {a z : ℂ} {r : ℝ},
    IsOpen U → DifferentiableOn ℂ f U → 0 < r → closedBall a r ⊆ U → z ∈ ball a r →
    f z = (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(a, r), f w / (w - z))

/-- The Taylor series on the whole open disk and Cauchy's bound using the boundary maximum. -/
def taylorSeriesAndEstimate : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ} {r : ℝ},
    IsOpen U → DifferentiableOn ℂ f U → 0 < r → closedBall a r ⊆ U →
    let c : ℕ → ℂ := fun j ↦ iteratedDeriv j f a / j.factorial
    (∀ z ∈ ball a r, HasSum (fun j ↦ c j * (z - a) ^ j) (f z)) ∧
    (∀ j, c j = (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ w in C(a, r), f w / (w - a) ^ (j + 1))) ∧
    ∃ w₀ ∈ sphere a r,
      (∀ w ∈ sphere a r, ‖f w‖ ≤ ‖f w₀‖) ∧
      ∀ j, ‖c j‖ ≤ ‖f w₀‖ / r ^ j

/-- Local vanishing gives infinite order. In finite order the first nonzero Taylor
coefficient and the local factorization describe the same order. -/
def zeroOrder : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ},
    IsOpen U → DifferentiableOn ℂ f U → a ∈ U →
    let c : ℕ → ℂ := fun j ↦ iteratedDeriv j f a / j.factorial
    (analyticOrderAt f a = ⊤ ↔ ∃ r > 0, ball a r ⊆ U ∧ EqOn f 0 (ball a r)) ∧
    ∀ n : ℕ, analyticOrderAt f a = n ↔
      (∀ j < n, c j = 0) ∧ c n ≠ 0 ∧
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
        f =ᶠ[𝓝 a] fun z ↦ (z - a) ^ n * g z

/-- The identity principle on a connected holomorphic domain. -/
def identityPrinciple : Prop :=
  ∀ {U : Set ℂ} {f g : ℂ → ℂ} {a : ℂ},
    IsOpen U → IsPreconnected U → DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
    a ∈ U → (∃ᶠ z in 𝓝[≠] a, f z = g z) → EqOn f g U

/-- A nowhere-zero holomorphic function on a disk has a holomorphic logarithm
with any compatible value at the chosen point. -/
def holomorphicLogOnDisk : Prop :=
  ∀ {f : ℂ → ℂ} {a b v : ℂ} {r : ℝ},
    DifferentiableOn ℂ f (ball a r) → (∀ z ∈ ball a r, f z ≠ 0) →
    b ∈ ball a r → exp v = f b →
    ∃ g : ℂ → ℂ, g b = v ∧
      (∀ z ∈ ball a r, HasDerivAt g (deriv f z / f z) z) ∧
      EqOn (exp ∘ g) f (ball a r)

end OrdinaryV89.ApContourSpec
