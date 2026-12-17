import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData

open MeasureTheory ProbabilityTheory Set

namespace ComplexShiftLimits.LinearMarksSpec

noncomputable section

/-- Evaluate the angle kernel at a real size. The fallback is outside the size interval. -/
def angleLawAt (κ : Kernel NoiseSpec.PartSize NoiseDataSpec.Angle) (x : ℝ) :
    Measure NoiseDataSpec.Angle :=
  if hx : x ∈ Ioc (0 : ℝ) 1 then κ ⟨x, hx⟩
  else Measure.dirac (NoiseDataSpec.principalAngle 1)

/-- The product of two independently sampled phases is constant for almost every
split of the total. Lebesgue measure on `(0,s)` has the same null sets as the
uniform probability there when `s > 0`. -/
def IsConstantPairMark (κ : Kernel NoiseSpec.PartSize NoiseDataSpec.Angle) (s : ℝ) : Prop :=
  ∃ c : Circle, ∀ᵐ x ∂(volume.restrict (Ioo 0 s)),
    ∀ᵐ (θ : NoiseDataSpec.Angle) ∂(angleLawAt κ x), ∀ᵐ (ψ : NoiseDataSpec.Angle) ∂(angleLawAt κ (s - x)),
      Circle.exp (θ : ℝ) * Circle.exp (ψ : ℝ) = c

def linearMarksStatement : Prop :=
  ∀ (a : ℝ), 0 < a → a ≤ 1 →
    ∀ (μ : Measure NoiseDataSpec.MarkedPart)
      (κ : Kernel NoiseSpec.PartSize NoiseDataSpec.Angle) [IsMarkovKernel κ],
      NoiseDataSpec.IsNoiseIntensity μ →
      NoiseDataSpec.IsNoiseDisintegration μ κ →
      (∀ᵐ s ∂(volume.restrict (Ioo 0 a)), IsConstantPairMark κ s) →
      ∃ b : ℝ, ∀ᵐ x ∂(volume.restrict (Ioo 0 a)),
        (angleLawAt κ x).map (fun (θ : NoiseDataSpec.Angle) => Circle.exp (θ : ℝ)) =
          Measure.dirac (Circle.exp (b * x))

abbrev angleLawAtType := type_of% @angleLawAt
abbrev IsConstantPairMarkType := type_of% @IsConstantPairMark

end
end ComplexShiftLimits.LinearMarksSpec
