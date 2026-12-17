import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiveKernel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.HaarDisplacement
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskCoset
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WrappedTop

open MeasureTheory ProbabilityTheory
open ShiftLimits.ProcessSpec (circleHaar)

namespace ComplexShiftLimits.MaskNecessitySpec

open AbstractMaskSpec LiveKernelSpec MaskAdmissibilitySpec ResidueSpec
open TopLawSpec ShiftSpec StationaryCoupling.Specs

noncomputable section

/-- The classified marginal of the last binomial coefficient. -/
def classifiedTop : PhaseModel → ProbabilityMeasure Circle
  | .fixed t η => PolynomialSpec.unitIntervalUniform.map
      (fun u => η * Circle.exp (t * Real.log u))
  | .moving d β => if β = 0 then circleHaar else
      PolynomialSpec.unitIntervalUniform.map (fun u =>
        Circle.exp ((-1 : ℝ) ^ ((d : ℕ) - 1) * (((d : ℕ) - 1).factorial : ℝ) * β /
          u ^ (d : ℕ)))

abbrev classifiedTopType := type_of% classifiedTop

/-- The fixed branch uses the point noise at one. -/
def ClassifiedNoise (m : PhaseModel) (ρ : MaskNoise) : Prop :=
  match m with
  | .fixed .. => ρ.val = pointOne
  | .moving .. => True

abbrev ClassifiedNoiseType := type_of% ClassifiedNoise

def haarNecessityStatement : Prop :=
  ∀ M N : ResidueMask, haarMaskLaw M = haarMaskLaw N →
    ∃ a : ProfiniteInt, ∀ᵐ z ∂residueHaar, M.radius z = N.radius (z + a)

def haarRootedDistinctStatement : Prop :=
  ∀ (M N : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (τ : ProbabilityMeasure Circle),
    haarMaskLaw M ≠ maskLaw N r ρ k τ

/-- For aligned noise the actual displacement and padded top ratio are admissible
almost surely in a stationary coupling of independent conditional samples. -/
def admissibleCouplingStatement : Prop :=
  ∀ (M N : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (k l : ℕ) (τ υ : ProbabilityMeasure Circle),
    maskLaw M r ρ k τ = maskLaw N r ρ l υ →
    let B := Branch.rooted r ρ k τ
    let C := Branch.rooted r ρ l υ
    let μ : Measure B.Sample := B.joint M
    let ν : Measure C.Sample := C.joint N
    let d := max k l
    ∃ (κ : Kernel (Path ℂ) B.Sample) (η : Kernel (Path ℂ) C.Sample),
      IsMarkovKernel κ ∧ IsMarkovKernel η ∧
      HasRelativeProduct μ ν B.observe C.observe κ η ∧
      let π := relativeProduct (μ.map B.observe) κ η
      MeasurePreserving (Prod.map B.step C.step) π π ∧
      ∀ᵐ p ∂π, maskAdmissible d M N (C.residue p.2 - B.residue p.1)
        (maskTopAtDegree l d p.2.1 / maskTopAtDegree k d p.1.1)

/-- Compare the powers after choosing a common permitted noise representative. -/
def classifiedNecessityStatement : Prop :=
  ∀ (M N : ResidueMask) (r s : ℕ+) (ρ σ : MaskNoise) (u v : PhaseModel),
    ClassifiedNoise u ρ → ClassifiedNoise v σ →
    maskLaw M r ρ u.degree (classifiedTop u) = maskLaw N s σ v.degree (classifiedTop v) →
    r = s ∧ u.degree = v.degree ∧
    (∃ w : Circle, σ.val = NoiseSpec.rotateLaw w ρ.val) ∧
    (∃ ω : MaskNoise, ClassifiedNoise u ω ∧ ClassifiedNoise v ω ∧
      maskLaw M r ω u.degree (classifiedTop u) = maskLaw M r ρ u.degree (classifiedTop u) ∧
      maskLaw N s ω v.degree (classifiedTop v) = maskLaw N s σ v.degree (classifiedTop v)) ∧
    (maskLeadingSet u.degree M N).Nonempty ∧
    let m := (maskLeadingSet u.degree M M).ncard
    ∀ ξ ∈ maskLeadingSet u.degree M N,
      (classifiedTop v).map (fun t => t ^ m) =
        (classifiedTop u).map (fun t => ξ ^ m * t ^ m)

def observablePowerStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (τ : ProbabilityMeasure Circle),
    let B := Branch.rooted r ρ k τ
    let m := (maskLeadingSet k M M).ncard
    ∃ f : Path ℂ → Circle, Measurable f ∧
      ∀ᵐ x ∂(B.joint M : Measure B.Sample), f (B.observe x) = x.1 ^ m

end
end ComplexShiftLimits.MaskNecessitySpec
