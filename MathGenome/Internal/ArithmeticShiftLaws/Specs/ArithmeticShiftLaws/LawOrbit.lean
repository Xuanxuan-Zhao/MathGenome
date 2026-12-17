import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SupportModule
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LawOrbitClosure
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleEquation
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace ArithmeticShiftLaws.LawOrbitSpec

noncomputable section

open PartialDilationsSpec

abbrev baseMeasure : Measure Space :=
  ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) 1)

section Action

variable {B E : Type*} [CommRing B] [Algebra ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Module B E] [IsScalarTower ℂ B E]

/-- The action restricted to the module, with its continuous operator norm. -/
def actionHom (S : Submodule B E) : B →ₐ[ℂ] (S →L[ℂ] S) := by
  letI : FiniteDimensional ℂ S := (inferInstance : FiniteDimensional ℂ ↥(S.restrictScalars ℂ))
  exact (Module.End.toContinuousLinearMap (𝕜 := ℂ) S).toAlgHom.comp (Algebra.lsmul ℂ ℂ S)

abbrev imageAlgebra (S : Submodule B E) := (actionHom S).range

def imageUnit (S : Submodule B E) (a : Bˣ) : (imageAlgebra S)ˣ :=
  Units.map (actionHom S).rangeRestrict.toMonoidHom a

end Action

section Conditional

variable {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]

/-- The common orbit and coset solution for a one-site conditional law. -/
def FixedLawConclusion (A : UnitCocycleSpec.PrimePowerLabels B) (ρ : Kernel Space E) : Prop :=
  ∃ S : Submodule B E,
    (∀ᵐ x ∂baseMeasure, SupportModuleSpec.supportModule B (ρ x) = S) ∧
    (S = ⊥ → ∀ᵐ x ∂baseMeasure, ρ x = Measure.dirac 0) ∧
    (S ≠ ⊥ →
      let D := imageAlgebra S
      ∃ (ν : ProbabilityMeasure S) (K : Subgroup Dˣ) (hK : K.Normal),
        letI := hK
        let Orbit := Set.range (fun g : Dˣ => translate D ν (g : D))
        Generates D ν ∧
        (∀ g : Dˣ, g ∈ K ↔ translate D ν (g : D) = ν) ∧
        IsCompact (K : Set Dˣ) ∧
        ∃ e : Dˣ ⧸ K ≃ₜ Orbit,
          (∀ g : Dˣ, (e (QuotientGroup.mk g)).val = translate D ν (g : D)) ∧
          ∃ b : Space → Dˣ ⧸ K,
            @Measurable _ _ _ (borel _) b ∧
            (∀ᵐ x ∂baseMeasure, ρ x = Measure.map Subtype.val ((e (b x)).val : Measure S)) ∧
            (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
              ∀ᵐ x ∂(ambientMeasure.restrict (domain c d 1)),
                b (dilation c d x) =
                  b x * QuotientGroup.mk (s := K) (imageUnit S (UnitCocycleSpec.rescalingMultiplier A c d x.1))) ∧
            ∀ ν' : ProbabilityMeasure S,
              (∀ᵐ x ∂baseMeasure, ∃ g : Dˣ,
                ρ x = Measure.map Subtype.val (translate D ν' (g : D) : Measure S)) →
              Set.range (fun g : Dˣ => translate D ν' (g : D)) = Orbit ∧
              ∀ g : Dˣ, g ∈ K ↔ translate D ν' (g : D) = ν')

def fixedLawStatement : Prop :=
  ∀ {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (A : UnitCocycleSpec.PrimePowerLabels B) (ρ : Kernel Space E) [IsMarkovKernel ρ],
    UnitCocycleSpec.SatisfiesRescaling A ρ → FixedLawConclusion A ρ

end Conditional

open CoreSpec RetainedModuleSpec RotatedScaleSpec ScaleEquationSpec ResidueSpecs

/-- The fixed-law conclusion for every one-site limit of the possibly rotated observations. -/
def oneSiteFixedLawStatement : Prop :=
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
      let η := (μ : Measure (Space × Coordinates m r)).fst
      η = (residuePositionLawValue : Measure Space) ∧
      (∃ ρ : Kernel Space (Coordinates m r), IsMarkovKernel ρ ∧
        η ⊗ₘ ρ = (μ : Measure (Space × Coordinates m r))) ∧
      ∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
        (M₀ : Module (B D G) (Coordinates m r)),
        letI := M₀
        ∃ tower : IsScalarTower ℂ (B D G) (Coordinates m r),
          letI := tower
          (∀ (a : (B D G)ˣ) (y : Coordinates m r), (a : B D G) • y = coordinateAction b act a y) ∧
          ∀ (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ],
            η ⊗ₘ ρ = (μ : Measure (Space × Coordinates m r)) →
            FixedLawConclusion (primePowerLabels D G hH hOne χ) ρ

end

end ArithmeticShiftLaws.LawOrbitSpec
