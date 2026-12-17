import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleTight
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleDecode
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Extract

open Filter MeasureTheory
open scoped Topology
open ArithmeticShiftLaws.ResidueSpecs

namespace ArithmeticShiftLaws.VectorRecoverySpec

open CoreSpec RetainedModuleSpec ScaleDecodeSpec ShiftLawSpec StableSpanSpec

noncomputable section

abbrev Readings (r : ℕ) := ℕ+ → ℕ+ → Fin r → ℂ

def extractionStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (V : ℕ → A) {r : ℕ},
    IsMultiplicative V →
    ∀ (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (xiDefault : E D G V r)
      (default : Readings r) (N : ℕ → ℕ+) (Q : Finset Nat.Primes)
      (hN : IsCutoffSequence (fun i => (N i).val)),
    IsMultiplicative G →
    IsStablePrimeSet V (Q.image (fun p => p.val)) →
    W.toSubmodule = primeAvoidingSpan V (Q.image (fun p => p.val)) →
    (∀ n, 0 < n → (G n : A) = primeReducedMap V (Q.image (fun p => p.val)) n) →
    PhaseClassSpec.IsTight _ hN (fun i => observe V (L i)) →
    (∀ (C : ℝ) (hC : 1 ≤ C),
      PhaseClassSpec.IsTight _ (RecoverDilatesSpec.enlargedCutoff _ hN C hC)
        (fun i n => coordinates D G V (xi D G V L i n))) ∧
    ExtractSpec.TightLaws (empiricalLaw D G V L xiDefault default N) ∧
    (∃ μ, IsPrefixLimit N (empiricalLaw D G V L xiDefault default N) μ) ∧
    (∀ {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      [T2Space (ProbabilityMeasure Y)]
      (f : JointSpace D G V (r := r) → Y), Continuous f →
      ∀ ν : ProbabilityMeasure Y,
        IsPrefixLimit N (fun i => (empiricalLaw D G V L xiDefault default N i).map f) ν →
        ∃ μ, IsPrefixLimit N (empiricalLaw D G V L xiDefault default N) μ ∧ μ.map f = ν)

/-- Both directions use the same empirical limit and one full event for every shift. -/
def interrecoveryStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (V : ℕ → A) (Q : Finset Nat.Primes) {r : ℕ},
    IsMultiplicative V → IsMultiplicative G →
    IsStablePrimeSet V (Q.image (fun p => p.val)) →
    W.toSubmodule = primeAvoidingSpan V (Q.image (fun p => p.val)) →
    (∀ n, 0 < n → (G n : A) = primeReducedMap V (Q.image (fun p => p.val)) n) →
    ∃ recover : profiniteIntValue × Readings r → Coordinates D G V (r := r),
      Measurable recover ∧
      ∀ (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (xiDefault : E D G V r)
        (default : Readings r) (N : ℕ → ℕ+)
        (μ : ProbabilityMeasure (JointSpace D G V (r := r))),
        IsPrefixLimit N (empiricalLaw D G V L xiDefault default N) μ →
        (∀ᵐ x ∂(μ : Measure (JointSpace D G V (r := r))), ∀ h : ℤ,
          (∀ c d : ℕ+, x.2.2 (h, c, d) =
            decode D G V Q c d (translateValue h x.1) (ofCoordinates D G V (x.2.1 h))) ∧
          x.2.1 h = recover (translateValue h x.1, fun c d => x.2.2 (h, c, d))) ∧
        (IsEmpty (Retained D G) →
          ∀ᵐ x ∂(μ : Measure (JointSpace D G V (r := r))), x.2.1 = 0 ∧ x.2.2 = 0)

/-- In the zero algebra every positive-argument reading is zero at every scale. -/
def zeroAlgebraStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [Subsingleton A]
    (V : ℕ → A) {r : ℕ} (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (i n : ℕ) (c d : ℕ+),
    ScaleReadingsSpec.scaleReading c d (observe V (L i)) n = 0

end
end ArithmeticShiftLaws.VectorRecoverySpec
