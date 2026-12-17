import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalLimitBridges

open MeasureTheory ProbabilityTheory
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.RationalReadingsDescentSpec

open RetainedModuleSpec ExtendedOrbitSpec RationalNoiseSpec RationalProductsSpec
open RotatedScaleSpec ScaleEquationSpec PartialDilationsSpec ScaleReadingsSpec

set_option synthInstance.maxSize 2048

/-- The product of the decoded rational readings in the entire background,
and its descent to the Pinsker field of the grouped observation process. -/
def observedPinskerProductStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (Q : Finset Nat.Primes)
    (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)),
    (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀ (P : ProbabilityMeasure (RationalSample D G m r))
      (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ],
    Measure.map Prod.fst (P : Measure (RationalSample D G m r)) =
      ambientMeasure.restrict (window 1) →
    HasRationalProduct P ρ →
    (∀ᵐ x ∂(P : Measure (RationalSample D G m r)), ∀ s : ℚ,
      vector x s = coordinateAction b act (scalarUnits D G (x.2 s).2.2.2) (rotated x s)) →
    CoreSpec.IsMultiplicative G →
    (∀ᵐ x ∂(P : Measure (RationalSample D G m r)), ∀ (s : ℚ) (c d : ℕ+),
      readings x s c d = ScaleDecodeSpec.decode D G V Q c d (primitiveResidue s x.1.1)
        (b.constr ℂ (vector x s))) →
    Stationary (P.map (fun x => pairPaths (background x) (observed x))) →
    processEntropy (P.map background) = 0 →
    ∃ K : RationalSample D G m r → Path (ProbabilityMeasure (Fraction → Readings r)),
      RecoveryBridgeSpecs.RealizationProduct (P : Measure (RationalSample D G m r))
        background observed K ∧
      ∃ k : Path (Fraction → Readings r) → Path (ProbabilityMeasure (Fraction → Readings r)),
        KernelRecoverySpecs.RecoveredKernel (P.map observed) k ∧
        K =ᵐ[(P : Measure (RationalSample D G m r))] k ∘ observed ∧
        GroupDescentSpecs.GroupProduct (P.map observed) (fun s a => a s) k

end ArithmeticShiftLaws.RationalReadingsDescentSpec
