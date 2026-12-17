import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedPhases
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleTight

namespace ArithmeticShiftLaws.RestrictedApproxSpec

open CoreSpec PhaseClassSpec RetainedModuleSpec RestrictedPhasesSpec

/-- The observation after division by the completely multiplicative scalar
rotation, expressed as multiplication by the inverse in each retained factor. -/
noncomputable def rotatedXi {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W) (V : ℕ → A)
    {r : ℕ} (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (i n : ℕ) : E D G V r :=
  (L i).comp ((LinearMap.mulRight ℂ
    (embed D G (fun j => H D G n j *
      algebraMap ℂ _ (((phase D G j n)⁻¹ : Circle) : ℂ)) : A)).comp (M D G V).subtype)

/-- Bounded continuous tests of the rotated observation have restricted phase
approximations. Evaluation on a basis endows the observation space with its
finite-dimensional coordinates. The sampling cutoff can also be a fixed
enlargement, using the corresponding tightness of the unrotated observation. -/
def restrictedApproxStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), StableSpanSpec.IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    ∀ (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n) →
    ∀ (r : ℕ) (N : ℕ → ℕ) (hN : IsCutoffSequence N)
      (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (m : ℕ) (b : Module.Basis (Fin m) ℂ (M D G V)),
      IsTight N hN (fun i n k => xi D G V L i n (b k)) →
      RestrictedPhaseApproximationTests N (fun i n k => rotatedXi D G V L i n (b k))

end ArithmeticShiftLaws.RestrictedApproxSpec
