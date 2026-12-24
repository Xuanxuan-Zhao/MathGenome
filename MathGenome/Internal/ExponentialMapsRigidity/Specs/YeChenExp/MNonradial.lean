import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MInverseRadius

open D12Complex Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.MNonradial

abbrev IsRadial_type := ℂ → ℂ → Prop

/-- Radial Julia points admit univalent pullbacks of a fixed-radius spherical
disk along their orbit at arbitrarily late times. The pullback is expressed in
the finite chart. The targets omit infinity because plane iterates are entire. -/
def IsRadial : IsRadial_type := fun c x =>
  x ∈ Julia.J c ∧ ∃ δ > 0, ∀ N : ℕ, ∃ j ≥ N, ∃ g : ℂ → ℂ,
    let F := (Exp.f c)^[j]
    let U := {z : ℂ | Base.chordal (sphereFinite z) (sphereFinite (F x)) < δ}
    δ ≤ Base.chordal sphereInfty (sphereFinite (F x)) ∧
    Base.UnivalentOn U g ∧ RightInvOn g F U ∧ g (F x) = x ∧
    g '' U = connectedComponentIn (F ⁻¹' U) x

abbrev HasBoundedInverseDisks_type := ℂ → ℂ → Prop

/-- A common positive Euclidean inverse radius at unboundedly many times with
endpoints in a fixed bounded region. -/
def HasBoundedInverseDisks : HasBoundedInverseDisks_type := fun c x =>
  ∃ R : ℝ, ∃ r > 0, ∀ N : ℕ, ∃ j ≥ N,
    ‖(Exp.f c)^[j] x‖ ≤ R ∧ ∃ g, MInverseRadius.IsMarkedInverseBranch c j x r g

def radial_iff_bounded_inverse_disks_type : Prop :=
  ∀ (c x : ℂ), x ∈ Julia.J c → (IsRadial c x ↔ HasBoundedInverseDisks c x)

def nonradial_inverse_radius_tendsto_zero_type : Prop :=
  ∀ (c x : ℂ), x ∈ Julia.J c → ¬IsRadial c x →
    ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      Bornology.IsBounded (range fun j => (Exp.f c)^[n j] x) →
      Tendsto (fun j => MInverseRadius.inverseRadius c (n j) x) atTop (𝓝 0) ∧
      Tendsto (fun j => MInverseRadius.truncatedInverseRadius c (n j) x) atTop (𝓝 0)

/-- The restrictions on typical field points used in the bounded-return argument. -/
def ae_field_nonradial_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (μ : ℂ → ℂ),
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    ∀ᵐ x ∂Base.planeArea, ‖μ x‖ = 1 →
      x ∈ Julia.J c ∧ x ≠ 0 ∧
      ¬Tendsto (fun j : ℕ => ‖(Exp.f c)^[j] x‖) atTop atTop ∧
      ¬IsRadial c x ∧
      (¬∃ m p : ℕ, Exp.PeriodicPoint c p ((Exp.f c)^[m] x)) ∧
      ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
        Bornology.IsBounded (range fun j => (Exp.f c)^[n j] x) →
        Tendsto (fun j => MInverseRadius.inverseRadius c (n j) x) atTop (𝓝 0) ∧
        Tendsto (fun j => MInverseRadius.truncatedInverseRadius c (n j) x) atTop (𝓝 0)

end Specs.YeChenExp.MNonradial
