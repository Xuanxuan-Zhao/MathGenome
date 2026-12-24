import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Defs

namespace YeChenII.ClRankSpec

open Set Metric

universe u v

section
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The complex dimension of the image of the derivative. -/
noncomputable def complexDerivativeRank (P : E → F) (x : E) : ℕ :=
  Module.finrank ℂ (LinearMap.range (fderiv ℂ P x).toLinearMap)

end

/-- A nonempty parameter ball has a subball on which the derivative attains
its maximum rank over the original ball. -/
def holomorphicMaxRankBall_type : Prop :=
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {P : E → F} {c : E} {R : ℝ},
    0 < R → DifferentiableOn ℂ P (ball c R) →
    ∃ (a : E) (ρ : ℝ) (r : ℕ), 0 < ρ ∧ ball a ρ ⊆ ball c R ∧
      r ≤ Module.finrank ℂ F ∧
      (∀ x ∈ ball c R, complexDerivativeRank P x ≤ r) ∧
      (∀ x ∈ ball a ρ, complexDerivativeRank P x = r)

/-- In an open constant-rank region, a local level is a holomorphic coordinate
slice modeled on the derivative kernel. Each vector in the kernel is the
velocity of a holomorphic disk in that level. -/
def holomorphicRankLevel_type : Prop :=
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {P : E → F} {U : Set E} {a : E} {r : ℕ},
    IsOpen U → a ∈ U → DifferentiableOn ℂ P U →
    (∀ x ∈ U, complexDerivativeRank P x = r) →
    let D := fderiv ℂ P a
    let I := LinearMap.range D.toLinearMap
    let K := LinearMap.ker D.toLinearMap
    Module.finrank ℂ K = Module.finrank ℂ E - r ∧
    ∃ e : OpenPartialHomeomorph E (I × K),
      a ∈ e.source ∧ e.source ⊆ U ∧
      DifferentiableOn ℂ e e.source ∧ DifferentiableOn ℂ e.symm e.target ∧
      (∀ x ∈ e.source, P x = P a ↔ (e x).1 = (e a).1) ∧
      LinearMap.ker (fderiv ℂ (fun x => (e x).1) a).toLinearMap = K ∧
      ∀ v ∈ K, ∃ (ε : ℝ) (γ : ℂ → E), 0 < ε ∧ γ 0 = a ∧
        DifferentiableOn ℂ γ (ball 0 ε) ∧
        MapsTo γ (ball 0 ε) e.source ∧
        (∀ t ∈ ball 0 ε, P (γ t) = P a) ∧ HasDerivAt γ v 0

end YeChenII.ClRankSpec
