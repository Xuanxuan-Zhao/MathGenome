import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TruncationPrescription
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalNoise

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.ConvolutionExtensionSpec

open CoreSpec RationalNoiseSpec ScaleReadingsSpec

noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000


def affineBoundsStatement : Prop :=
  TruncationPrescriptionSpec.affineTruncationBoundsStatement

def affineLimitsStatement.{a,b,c} : Prop :=
  TruncationPrescriptionSpec.extendAffineConvolutionLimitsStatement.{a,b,c}

/-- Each filter specifies a kernel and an ordered scale pair. The same filters
are available at all primitive positions, and all coordinates are retained. -/
def filterMap.{w} {I : Type w} {r : ℕ}
    (L : I → Fin r → Readings r → ℂ) (w : Readings r) : I → Fin r → ℂ :=
  fun i k => L i k w

/-- Apply the truncation rule coordinatewise to the vector input of the rational
sampling theorem. The original lift law and every filtered lift converge jointly.
The resulting groups have a product rule over the background and over their own
observed Pinsker field. -/
def rationalConvolutionsStatement.{u,v} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative V →
    StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)) →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)) →
    IsMultiplicative G →
    (∀ n : ℕ, 0 < n →
      (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (RetainedModuleSpec.M D G V))
      (N : ℕ → ℕ+) (obs : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (hN : IsCutoffSequence (fun j => (N j : ℕ))),
    PhaseClassSpec.IsTight _ hN (fun j => observe V (obs j)) →
    APhaseEstimatesSpec.PhaseInverseEstimate →
    APhaseEstimatesSpec.PhaseResidualFactorization →
    ∀ ν : ProbabilityMeasure (ℚ → Readings r),
    Tendsto (readingsEmpirical V obs N) atTop (𝓝 ν) →
    ∀ {I : Type v} [Countable I] (c d : I → ℕ+) (J : I → ℕ → ℂ),
    (∀ i k, TruncationPrescriptionSpec.KernelConditions (fun j => (N j : ℕ))
      (J i) (fun j n => observe V (obs j) n k)) →
    ∃ L : ℚ → I → Fin r → Readings r → ℂ, (∀ s i k, Measurable (L s i k)) ∧
      (∀ (s : ℚ) i k, TendstoInMeasure (ν : Measure (ℚ → Readings r))
        (fun D w => TruncationPrescriptionSpec.liftTruncation (J i) (c i) (d i) D
          (fun p => w s p.1 p.2 k)) atTop (fun w => L s i k (w s))) ∧
      (let μ := fun j =>
        (uniformPrefix (N j : ℕ) (N j).pos).map fun n =>
          ((fun s c d => primitiveReading 0 (observe V (obs j)) s c d n),
            fun s i k => primitiveReading 0
              (dirichletConvolution (J i) (fun n => observe V (obs j) n k)) s (c i) (d i) n)
       Tendsto μ atTop (𝓝 (ν.map (fun w => (w, fun s => filterMap (L s) (w s)))))) ∧
      ∃ (φ : ℕ → ℕ) (t : ℕ → RetainedModuleSpec.Retained D G → ℝ)
        (P : ProbabilityMeasure (RationalProductsSpec.RationalSample D G m r)),
        StrictMono φ ∧
        Tendsto (RationalProductsSpec.rationalEmpirical b (N ∘ φ) (obs ∘ φ) t 1) atTop (𝓝 P) ∧
        P.map readings = ν ∧ processEntropy (P.map background) = 0 ∧
        let Y := fun x j s => filterMap (L s.val) (observed x j s)
        (∀ᵐ x ∂(P : Measure _), ∀ j s,
          filterMap (L (site j s)) (readings x (site j s)) = Y x j s) ∧
        ∃ K : RationalProductsSpec.RationalSample D G m r →
            Path (ProbabilityMeasure (Fraction → I → Fin r → ℂ)),
          RecoveryBridgeSpecs.RealizationProduct (P : Measure _) background Y K ∧
          (∀ᵐ x ∂(P : Measure _), ∀ j, iIndepFun (fun (s : Fraction) (a : Fraction → I → Fin r → ℂ) => a s) (K x j : Measure _)) ∧
          ∃ k : Path (Fraction → I → Fin r → ℂ) → Path
              (ProbabilityMeasure (Fraction → I → Fin r → ℂ)),
            KernelRecoverySpecs.RecoveredKernel (P.map Y) k ∧
            K =ᵐ[(P : Measure _)] k ∘ Y ∧
            GroupDescentSpecs.GroupProduct (P.map Y) (fun s a => a s) k

end
end ArithmeticShiftLaws.ConvolutionExtensionSpec
