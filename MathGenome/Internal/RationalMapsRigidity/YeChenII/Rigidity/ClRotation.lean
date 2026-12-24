import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRotation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Cycles

namespace YeChenII

@[inherit_doc ClRotationSpec.roundAnnulus]
def roundAnnulus (r R : ℝ) : Set ℂ :=
  {z | r < ‖z‖ ∧ ‖z‖ < R}

@[inherit_doc ClRotationSpec.HasExactFatouPeriod]
def HasExactFatouPeriod {d : ℕ} (f : Rat d) (U : Set S) (m : ℕ) : Prop :=
  (∃ a ∈ fatouSet f, U = fatouComponent f a) ∧
    0 < m ∧ ratIterate f m '' U = U ∧
    ∀ k : ℕ, 0 < k → k < m → ratIterate f k '' U ≠ U

@[inherit_doc ClRotationSpec.IsRotationAnnulus]
def IsRotationAnnulus {d : ℕ} (f : Rat d) (U : Set S) (m : ℕ) : Prop :=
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

@[inherit_doc ClRotationSpec.IsImmediateAttractingBasin]
def IsImmediateAttractingBasin {d : ℕ} (f : Rat d) (U : Set S) : Prop :=
  ∃ C : Cycle f, U ∈ immediateBasinComponents C

end YeChenII
