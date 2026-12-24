import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open Filter Function Set

namespace Specs.YeChenExp.NoIdentity

/-- A disk meeting the Julia set contains a point that reaches a nonzero
preimage of the given fixed point and whose positive orbit misses itself. -/
def preperiodic_point_in_disk_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (p : ℂ), p ≠ 0 → Exp.f c p = p →
    ∀ (w : ℂ) (r : ℝ), (Base.disk w r ∩ Julia.J c).Nonempty →
      ∃ (x q : ℂ) (n : ℕ), x ∈ Base.disk w r ∧ x ≠ p ∧
        q ≠ 0 ∧ q ≠ p ∧ Exp.f c q = p ∧ 0 < n ∧
        (Exp.f c)^[n] x = q ∧ (Exp.f c)^[n + 1] x = p ∧
        ((fun j : ℕ => (Exp.f c)^[j] x) '' Ioi (0 : ℕ)).Finite ∧
        x ∉ ((fun j : ℕ => (Exp.f c)^[j] x) '' Ioi (0 : ℕ))

/-- A sequence of strictly positive iterates cannot converge locally uniformly
to the identity on a disk meeting the Julia set. -/
def no_identity_limit_on_disk_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (w : ℂ) (r : ℝ),
    (Base.disk w r ∩ Julia.J c).Nonempty →
    ∀ n : ℕ → ℕ, (∀ j, 0 < n j) →
      ¬ TendstoLocallyUniformlyOn (fun j => (Exp.f c)^[n j]) id atTop (Base.disk w r)

/-- In the full-plane Julia case the conclusion holds on every open disk of
positive radius. -/
def no_identity_limit_of_julia_eq_univ_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → Julia.J c = univ →
    ∀ (w : ℂ) (r : ℝ), 0 < r →
    ∀ n : ℕ → ℕ, (∀ j, 0 < n j) →
      ¬ TendstoLocallyUniformlyOn (fun j => (Exp.f c)^[n j]) id atTop (Base.disk w r)

end Specs.YeChenExp.NoIdentity
