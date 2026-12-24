import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClFold
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClOnto
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Winding

open Set MeasureTheory
open scoped unitInterval

noncomputable section

namespace YeChenII.ClWindingSpec

open DiskSpec GermSpec CoefficientSpec CoefficientLawsSpec
open WindingSpec (Avoids circleParam circleImageLoop windingNumber)

/-- A continuous nonvanishing factor on the full disk times the indicated
power of the positive radial phase on the punctured disk. -/
def AngularModel (μ : ℂ → ℂ) (c : ℂ) (R : ℝ) (k : ℤ) : Prop :=
  ∃ τ : ℂ → ℂ, ContinuousOn τ (disk c R) ∧ (∀ z ∈ disk c R, τ z ≠ 0) ∧
    μ =ᵐ[planeArea.restrict (disk c R \ {c})]
      (fun z => ((z - c) / (‖z - c‖ : ℂ)) ^ k * τ z)

def angularModel_winding_type : Prop :=
  ∀ (μ : ℂ → ℂ) (c : ℂ) (R : ℝ) (k : ℤ),
    AngularModel μ c R k →
    ∀ (g : ℂ → ℂ) (hg : ContinuousOn g (disk c R \ {c})),
      (∀ z ∈ disk c R \ {c}, g z ≠ 0) →
      μ =ᵐ[planeArea.restrict (disk c R \ {c})] g →
    ∀ (s : ℝ), 0 < s → s < R →
      ∀ (hc : ∀ t : I, circleParam c s t ∈ disk c R \ {c})
        (hn : Avoids (circleImageLoop _ g hg c s hc) 0),
        windingNumber _ 0 hn = k

/-- Every conformal parameter centered at the marked point exhibits the same
local model. The model determines the windings of all punctured representatives. -/
def cl_winding_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : RatdefsSpec.Rat d) (v : SphereCoefficient univ)
    (U : Set S), FieldsSpec.JuliaField hd f v → IsOpen U → U.Nonempty →
    ClOntoSpec.HasContinuousNonvanishingRepresentative v U →
    ∃ k : S → ℤ,
      (∀ x, k x = 0 ∨ k x = 1) ∧
      (∀ (x : S) (a : ℂ → S) (R : ℝ),
        0 < R → a 0 = x → PlaneSphereUnivalentOn (disk 0 R) a →
        ∃ s : ℝ, 0 < s ∧ s ≤ R ∧
          AngularModel (coefficientPull (M := .plane) (N := .sphere) a v) 0 s (k x)) ∧
      {x | k x = 1}.Finite ∧
      ClOntoSpec.HasContinuousNonvanishingRepresentative v {x | k x ≠ 1} ∧
      (∀ x : S,
        let e : ℤ := (degree (M := .sphere) (N := .sphere) f.val x : ℕ)
        k x = e * k (f.val x) - 2 * (e - 1)) ∧
      (∀ x : S,
        let r (y : S) : ℚ := 2 / (2 - (k y : ℚ))
        r (f.val x) = (degree (M := .sphere) (N := .sphere) f.val x : ℕ) * r x)

end YeChenII.ClWindingSpec
