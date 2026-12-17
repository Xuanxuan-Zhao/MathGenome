import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConvolutionRules
import Mathlib.RingTheory.TensorProduct.Basic

open scoped TensorProduct BigOperators

namespace ArithmeticShiftLaws.RepresentationClosureSpec

open CoreSpec ConvolutionRulesSpec

def scalarClass_multiplicativeStatement : Prop :=
  ∀ {f : ℕ → ℂ}, IsMultiplicative f → InScalarClass f

def scalarClass_additiveStatement : Prop :=
  ∀ {f : ℕ → ℂ}, IsAdditive f → InScalarClass f

def scalarClass_primePowerSupportedStatement : Prop :=
  ∀ {f : ℕ → ℂ}, SupportedOnPrimePowers f → InScalarClass f

def scalarClass_linearCombinationStatement : Prop :=
  ∀ (c d : ℂ) {f g : ℕ → ℂ}, InScalarClass f → InScalarClass g →
    InScalarClass (fun n => c * f n + d * g n)

def scalarClass_pointwiseMulStatement : Prop :=
  ∀ {f g : ℕ → ℂ}, InScalarClass f → InScalarClass g →
    InScalarClass (fun n => f n * g n)

def scalarClass_convolutionStatement : Prop :=
  ∀ {f g : ℕ → ℂ}, InScalarClass f → InScalarClass g →
    InScalarClass (dirichletConvolution f g)

def tensorPointwise_isMultiplicativeStatement : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {V : ℕ → A} {W : ℕ → B}, IsMultiplicative V → IsMultiplicative W →
      IsMultiplicative (fun n => V n ⊗ₜ[ℂ] W n)

def tensorConvolution_isMultiplicativeStatement : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {V : ℕ → A} {W : ℕ → B}, IsMultiplicative V → IsMultiplicative W →
      IsMultiplicative (fun n => ∑ d ∈ n.divisors, V d ⊗ₜ[ℂ] W (n / d))

def tensorObservation_existsStatement : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (L : A →ₗ[ℂ] ℂ) (M : B →ₗ[ℂ] ℂ),
    ∃ T : A ⊗[ℂ] B →ₗ[ℂ] ℂ, ∀ a b, T (a ⊗ₜ[ℂ] b) = L a * M b

def generatedConvolution_subset_scalarClassStatement : Prop :=
  ∀ {f : ℕ → ℂ}, InGeneratedConvolutionClass f → InScalarClass f

def primePowerConvolution_subset_generatedConvolutionStatement : Prop :=
  ∀ {f : ℕ → ℂ}, InPrimePowerConvolutionClass f → InGeneratedConvolutionClass f

def primePowerConvolution_subset_scalarClassStatement : Prop :=
  ∀ {f : ℕ → ℂ}, InPrimePowerConvolutionClass f → InScalarClass f

end ArithmeticShiftLaws.RepresentationClosureSpec
