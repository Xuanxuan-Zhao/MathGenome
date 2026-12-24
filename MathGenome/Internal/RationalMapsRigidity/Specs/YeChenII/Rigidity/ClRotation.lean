import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles

namespace YeChenII.ClRotationSpec

open DiskSpec (S PlaneSphereHolomorphicOn SpherePlaneHolomorphicOn)
open DynSpec (fatouSet fatouComponent)
open RatdefsSpec (Rat ratIterate)
open CyclesSpec (Cycle immediateBasinComponents)

abbrev roundAnnulus_type := ℝ → ℝ → Set ℂ

/-- The inner boundary is excluded also when the inner radius is zero. -/
def roundAnnulus : roundAnnulus_type := fun r R => {z | r < ‖z‖ ∧ ‖z‖ < R}

abbrev HasExactFatouPeriod_type := {d : ℕ} → Rat d → Set S → ℕ → Prop

/-- A Fatou component with least positive setwise return time. -/
def HasExactFatouPeriod : HasExactFatouPeriod_type := fun f U m =>
  (∃ a ∈ fatouSet f, U = fatouComponent f a) ∧
    0 < m ∧ ratIterate f m '' U = U ∧
    ∀ k : ℕ, 0 < k → k < m → ratIterate f k '' U ≠ U

abbrev IsRotationAnnulus_type := {d : ℕ} → Rat d → Set S → ℕ → Prop

/-- The first return is conjugate by a conformal isomorphism to an irrational
rotation of a finite round annulus, which may be a punctured disk. -/
def IsRotationAnnulus : IsRotationAnnulus_type := fun f U m =>
  HasExactFatouPeriod f U m ∧
    ∃ (r R : ℝ) (φ : ℂ → S) (ψ : S → ℂ) (multiplier : ℂ),
      0 ≤ r ∧ r < R ∧
      PlaneSphereHolomorphicOn (roundAnnulus r R) φ ∧
      SpherePlaneHolomorphicOn U ψ ∧
      Set.MapsTo φ (roundAnnulus r R) U ∧
      Set.MapsTo ψ U (roundAnnulus r R) ∧
      Set.InvOn ψ φ (roundAnnulus r R) U ∧
      ‖multiplier‖ = 1 ∧ (∀ k : ℕ, 0 < k → multiplier ^ k ≠ 1) ∧
      ∀ z ∈ roundAnnulus r R, ratIterate f m (φ z) = φ (multiplier * z)

abbrev IsImmediateAttractingBasin_type := {d : ℕ} → Rat d → Set S → Prop

/-- The component belongs to the immediate basin of some attracting cycle. -/
def IsImmediateAttractingBasin : IsImmediateAttractingBasin_type := fun f U =>
  ∃ C : Cycle f, U ∈ immediateBasinComponents C

end YeChenII.ClRotationSpec
