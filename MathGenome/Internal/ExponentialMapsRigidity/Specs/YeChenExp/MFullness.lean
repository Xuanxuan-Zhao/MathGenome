import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Jordan
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCompactSetup

open Set Filter Function
open scoped Topology

namespace Specs.YeChenExp.MFullness

open Jordan (JordanBoundarySides)

/-- The boundary-to-interior distance estimate has a modulus independent of the curve. -/
def jordanFillNear_type : Prop :=
  ∀ (K : Set ℂ), IsCompact K → K.Nonempty → IsConnected Kᶜ →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (C D E : Set ℂ), JordanBoundarySides C D E →
        (∀ z ∈ C, Metric.infDist z K < δ) →
        ∀ z ∈ closure D, Metric.infDist z K < ε

/-- Uniform boundary control through a variable number of iterates gives uniform
control of all closed bounded sides and identifies their images under the iterates. -/
def jordanOrbitFill_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} (d : MCompactSetup.CompactData c μ)
    (u : Limits.FreeUltrafilter) (P : ℕ → ℕ) (h : ℂ → ℂ)
    (C D E : ℕ → ℕ → Set ℂ),
    (h = Exp.f c ∨ h = d.g) →
    (∀ᶠ n in Limits.freeFilter u,
      (∀ k ≤ P n, JordanBoundarySides (C n k) (D n k) (E n k)) ∧
      (∀ k < P n, h '' C n k = C n (k + 1))) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Limits.freeFilter u,
      ∀ k ≤ P n, ∀ z ∈ C n k, Metric.infDist z d.K < ε) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Limits.freeFilter u,
      ∀ k ≤ P n, ∀ z ∈ closure (D n k), Metric.infDist z d.K < ε) ∧
    (∀ᶠ n in Limits.freeFilter u,
      (∀ k ≤ P n, closure (D n k) ⊆ MCompactSetup.stepDomain d) ∧
      (∀ k < P n, h '' D n k = D n (k + 1) ∧
        BijOn h (closure (D n k)) (closure (D n (k + 1)))) ∧
      (∀ k ≤ P n, (h^[k]) '' D n 0 = D n k ∧
        BijOn (h^[k]) (closure (D n 0)) (closure (D n k))))

end Specs.YeChenExp.MFullness
