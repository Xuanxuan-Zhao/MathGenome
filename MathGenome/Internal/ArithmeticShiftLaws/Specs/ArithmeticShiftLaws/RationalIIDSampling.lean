import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalLimitBridges

open MeasureTheory ProbabilityTheory Set

namespace ArithmeticShiftLaws.RationalIIDSamplingSpec

open RetainedModuleSpec ScaleEquationSpec RotatedScaleSpec
open PartialDilationsSpec ExtendedOrbitSpec RationalProductsSpec RationalNoiseSpec
open UnitCocycleSpec

set_option synthInstance.maxSize 2048

/-- The positive-line sampling rule for a joint primitive rational sample. -/
def commonNoiseStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    (V : ℕ → A) {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)),
    (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀ (C : Nat.Primes → Torus D G) (P : ProbabilityMeasure (RationalSample D G m r))
      (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ],
      Measure.map Prod.fst (P : Measure (RationalSample D G m r)) =
        ambientMeasure.restrict (window 1) →
      HasRationalProduct P ρ →
      (∀ᵐ x ∂(P : Measure (RationalSample D G m r)), ∀ s : ℚ,
        vector x s = coordinateAction b act (scalarUnits D G (x.2 s).2.2.2) (rotated x s)) →
      ∀ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1),
        (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
          ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
            ρ (dilation c d x) =
              Measure.map (coordinateAction b act
                (rescalingMultiplier (primePowerLabels D G hH hOne C) c d x.1)) (ρ x)) →
        CommonRationalNoise V b C P ρ

end ArithmeticShiftLaws.RationalIIDSamplingSpec
