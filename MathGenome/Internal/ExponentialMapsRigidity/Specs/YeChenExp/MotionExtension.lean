import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionQuotients

open D12Complex Metric Set

namespace Specs.YeChenExp.MotionExtension

open Specs.YeChenExp.MotionQuotients

/-- The plane motion, its extension fixing infinity, and the metric distortion
bound on the finite circles of each slice. -/
def IsMotionExtension (U : Set ℂ) (param₀ : ℂ) (h H : ℂ → ℂ → ℂ) : Prop :=
  H param₀ = id ∧
  (∀ z, HolomorphicOn U (fun param => H param z)) ∧
  (∀ param ∈ U,
    EqOn (H param) (h param) (periodicLocus param₀) ∧
    (∀ g : ℂ → ℂ, Continuous g → EqOn g (h param) (periodicLocus param₀) → g = H param) ∧
    (∃ e : ℂ ≃ₜ ℂ, ∃ E : RiemannSphere ≃ₜ RiemannSphere,
      (∀ z, e z = H param z) ∧ E sphereInfty = sphereInfty ∧
      ∀ z, E (sphereFinite z) = sphereFinite (H param z)) ∧
    (∀ z, H param (Exp.f param₀ z) = Exp.f param (H param z))) ∧
  ∀ K : Set ℂ, IsCompact K → K ⊆ U →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ param ∈ K, ∀ (z : ℂ) (s : ℝ), 0 < s →
      ∀ u ∈ sphere z s, ∀ v ∈ sphere z s,
        dist (H param u) (H param z) ≤ C * dist (H param v) (H param z)

/-- Any periodic motion conjugating the dynamics on the dense periodic loci
has a unique continuous extension in each slice. -/
def extend_periodicMotion_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (param₀ : ℂ) (h : ℂ → ℂ → ℂ),
    let U := ball a r
    param₀ ∈ U →
    IsPeriodicMotion U param₀ h →
    (∀ param ∈ U, Dense (periodicLocus param)) →
    (∀ param ∈ U, ∀ z ∈ periodicLocus param₀,
      h param (Exp.f param₀ z) = Exp.f param (h param z)) →
    ∃ H, IsMotionExtension U param₀ h H

/-- On the all-repelling disk of the parameter reduction, the motion of
periodic points extends to the whole plane. -/
def exists_extended_periodicMotion_type : Prop :=
  ∀ (a : ℂ) (r : ℝ), 0 < r →
    closure (ball a r) ⊆ ({0} : Set ℂ)ᶜ →
    (∀ param ∈ ball a r, ∀ n z, Exp.PeriodicPoint param n z → Exp.Repelling param n z) →
    ∀ param₀ ∈ ball a r,
    ∃ h H, IsPeriodicMotion (ball a r) param₀ h ∧
      IsMotionExtension (ball a r) param₀ h H

end Specs.YeChenExp.MotionExtension
