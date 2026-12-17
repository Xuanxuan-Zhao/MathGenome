import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RotatedScale
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueLimits
import Mathlib.Probability.Kernel.Disintegration.Unique

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.ScaleEquationSpec

noncomputable section

open CoreSpec ResidueSpecs PartialDilationsSpec RetainedModuleSpec RotatedScaleSpec

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}

abbrev Coordinates (m r : ℕ) := Fin m → Fin r → ℂ

/-- Evaluation on a basis of the retained module identifies its observation
space with a finite-dimensional complex coordinate space. -/
def empirical {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (t : ℕ → Retained D G → ℝ) (i : ℕ) : ProbabilityMeasure (Space × Coordinates m r) :=
  (uniformPrefix (N i) (N i).pos).map (fun n : ℕ =>
    (((n : profiniteIntValue), (n : ℝ) / (N i : ℕ)),
      fun k => rotatedObservation D G V L t i n (b k)))

/-- The pushforward action on the same coordinates, using multiplication on
the retained module before applying the observation. -/
def coordinateAction {V : ℕ → A} {m r : ℕ}
    (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (a : (B D G)ˣ) (y : Coordinates m r) : Coordinates m r :=
  fun k => ∑ j, (b.repr (act (a : B D G) (b k)) j) • y j

def rotationBoundStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    {m : ℕ} (b : Module.Basis (Fin m) ℂ A),
    ∃ K : ℝ, ∀ (t : ℕ → Retained D G → ℝ) i n,
      ‖fun j => b.repr (embed D G (rotation D G t i n) : A) j‖ ≤ K ∧
      ‖fun j => b.repr (embed D G ↑((rotation D G t i n)⁻¹) : A) j‖ ≤ K

def primeRotationExtractionStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (t : ℕ → Retained D G → ℝ),
    ∃ (φ : ℕ → ℕ) (χ : Nat.Primes → Torus D G), StrictMono φ ∧
      ∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t (φ i) p) atTop (𝓝 (χ p))

/-- For every jointly extracted weak limit, every regular conditional law
satisfies the rescaling equation, separately almost everywhere on each rational
domain. Joint convergence is expressed after reindexing the extraction. -/
def rescalingEquationStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), StableSpanSpec.IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    ∀ (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
      (act : B D G →+* Module.End ℂ (M D G V)),
      (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀ (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (t : ℕ → Retained D G → ℝ) (χ : Nat.Primes → Torus D G)
      (μ : ProbabilityMeasure (Space × Coordinates m r)),
      Tendsto (fun i => (N i : ℕ)) atTop atTop →
      (∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (χ p))) →
      Tendsto (empirical b N L t) atTop (𝓝 μ) →
      let ν := (μ : Measure (Space × Coordinates m r)).fst
      ν = (residuePositionLawValue : Measure Space) ∧
      (∃ ρ : Kernel Space (Coordinates m r), IsMarkovKernel ρ ∧
        ν ⊗ₘ ρ = (μ : Measure (Space × Coordinates m r))) ∧
      ∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1),
      ∀ (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ],
        ν ⊗ₘ ρ = (μ : Measure (Space × Coordinates m r)) →
        ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
          ∀ᵐ x ∂(ambientMeasure.restrict (domain c d 1)),
            ρ (dilation c d x) =
              Measure.map (coordinateAction b act
                (UnitCocycleSpec.rescalingMultiplier
                  (primePowerLabels D G hH hOne χ) c d x.1)) (ρ x)

end
end ArithmeticShiftLaws.ScaleEquationSpec
