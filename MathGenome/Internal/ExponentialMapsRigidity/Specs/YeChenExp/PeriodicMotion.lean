import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch01.Basic
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch07.Sphere

open Set Metric D12Complex

namespace Specs.YeChenExp.PeriodicMotion

open Exp

/-- Motion of the entire periodic locus of the exponential family on an
all-repelling parameter disk, with the point at infinity adjoined. -/
def periodicMotion_type : Prop :=
  ∀ (a : ℂ) (r : ℝ), 0 < r →
    closure (ball a r) ⊆ ({0} : Set ℂ)ᶜ →
    (∀ c ∈ ball a r, ∀ (n : ℕ) (z : ℂ), PeriodicPoint c n z → Repelling c n z) →
    ∀ c₀ ∈ ball a r,
    let U := ball a r
    let P := fun c => {z : ℂ | ∃ n, PeriodicPoint c n z}
    let Q := fun c => insert sphereInfty (sphereFinite '' P c)
    ∃ (h : ℂ → ℂ → ℂ) (H : ℂ → RiemannSphere → RiemannSphere),
      (∀ z ∈ P c₀, h c₀ z = z ∧ HolomorphicOn U (fun c => h c z)) ∧
      (∀ c ∈ U, BijOn (h c) (P c₀) (P c)) ∧
      (∀ c ∈ U, ∀ n z, PeriodicPoint c₀ n z → PeriodicPoint c n (h c z)) ∧
      (∀ c ∈ U, ∀ z ∈ P c₀, h c (f c₀ z) = f c (h c z)) ∧
      (∀ c ∈ U, H c sphereInfty = sphereInfty ∧
        (∀ z ∈ P c₀, H c (sphereFinite z) = sphereFinite (h c z)) ∧
        BijOn (H c) (Q c₀) (Q c))

end Specs.YeChenExp.PeriodicMotion
