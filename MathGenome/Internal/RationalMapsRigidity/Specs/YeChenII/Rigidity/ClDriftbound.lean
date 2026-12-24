import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Annulus
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ParamEarlymotion
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Moving

noncomputable section

namespace YeChenII.ClDriftboundSpec

open Set
open DiskSpec RatdefsSpec ClBallSpec ClAnnulusdefsSpec ClSectionSpec ClQuadSpec

abbrev annulusDriftIntegral_type :=
  ∀ {d m : ℕ}, Rat d → Fin m → (ℂ → S) → ℝ → ℝ → ℝ → (ℂ → S → S) → ℂ

/-- The normalized contraction integral for a parameter family of iterates.
Its numerator differentiates in the parameter at a fixed source point. -/
def annulusDriftIntegral : annulusDriftIntegral_type :=
  fun f j φ r R s G =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      annulusContourIntegral (annulusCycleChart f φ j) s
        (sphereQuadraticContract (annulusCycleQuadratic f φ r R j)
          (sectionVectorField (fun p => familyDerivative G 0 p / sphereDifferential (G 0) p)))

/-- The minimum and maximum on the parameter circle bound every return from below
in the spherical metric, including at points in a reciprocal chart. -/
def annulusReturn_derivativeLower_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {multiplier : ℂ}, IsRotationAnnulusChart f U m r R φ ψ multiplier →
    IsAnnulusContourRadius f m φ r R s →
    ∃ a b : ℝ, 0 < a ∧
      IsLeast (planeSphericalDeriv φ '' Metric.sphere 0 s) a ∧
      IsGreatest (planeSphericalDeriv φ '' Metric.sphere 0 s) b ∧
      ∀ N : ℕ, 1 ≤ N → ∀ p ∈ annulusCircle φ s,
        a / b ≤ sphereSphericalDeriv (ratIterate f (m * N)) p

/-- A single bound controls all iterated drifts along the fixed initial circle
for every coefficient-holomorphic parameter disk in the ball. -/
def annulusDriftIntegral_bounded_type : Prop :=
  ∀ {d m : ℕ} (B : ParameterBall d) (t₀ : B.ball)
    {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {multiplier : ℂ},
    IsRotationAnnulusChart (B.rat t₀) U m r R φ ψ multiplier →
    IsAnnulusContourRadius (B.rat t₀) m φ r R s →
    ∀ (j : Fin m), j.val = 0 →
    ∀ (ρ : ℝ), 0 < ρ → ∀ (g : ℂ → B.ball), g 0 = t₀ →
    DifferentiableOn ℂ (fun τ => (g τ).val) (Metric.ball 0 ρ) →
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ‖annulusDriftIntegral (B.rat t₀) j φ r R s
        (fun τ => ratIterate (B.rat (g τ)) (m * N))‖ ≤ C

end YeChenII.ClDriftboundSpec
