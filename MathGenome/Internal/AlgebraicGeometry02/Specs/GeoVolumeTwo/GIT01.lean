import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitAverage
import Mathlib.RingTheory.Localization.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

open LinearAlgebraicGroups RationalRepresentations RepTheorySurvey.Invariants.Specs
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GIT
variable {k : Type u} [Field k] (H : HopfAlgebraCategory k)

/-- The image of each equivariant map on fixed vectors is the fixed part of its image. -/
def exactInvariants : Prop :=
  ∀ {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : RightComodule k H V) (σ : RightComodule k H W) (f : V →ₗ[k] W),
    isComoduleMap ρ σ f →
    (invariants H ρ).map f = LinearMap.range f ⊓ invariants H σ

/-- The coaction extends, and the induced algebra hom satisfies all three
localization axioms, including the equality criterion with zero divisors. -/
def localizeInvariants : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A)
    (S : Submonoid (rationalFixedSubalgebra ρ))
    (L : Type u) [CommRing L] [Algebra k L] [Algebra A L] [IsScalarTower k A L]
    [IsLocalization (S.map (rationalFixedSubalgebra ρ).val.toMonoidHom) L],
    ∃ σ : RationalAlgebraAction H L,
      isComoduleMap (rationalToRightComodule ρ) (rationalToRightComodule σ)
        (IsScalarTower.toAlgHom k A L).toLinearMap ∧
      ∃ i : rationalFixedSubalgebra ρ →ₐ[k] rationalFixedSubalgebra σ,
        (∀ x, (i x : L) = algebraMap A L (x : A)) ∧ S.IsLocalizationMap i

def hilbert : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (ρ : RationalAlgebraAction H A), Algebra.FiniteType k (rationalFixedSubalgebra ρ)

def invariantTheorems : Prop := hilbert H ∧ exactInvariants H ∧ localizeInvariants H
end GeoVolumeTwo.GIT

namespace Specs.GeoVolumeTwo.GIT01
open _root_.GeoVolumeTwo.GIT
def reynoldsHilbert : Prop :=
  ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k}, rationalLinearlyReductive H →
    invariantTheorems H ∧ ∀ (K : Type u) [Field K] [Algebra k K],
      invariantTheorems (scalarExtension H K)

/-- Kernel in the scalar-extended coaction, using the tensor reassociation
that identifies its codomain with the extension of the original codomain. -/
def changeField : Prop :=
  ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k}
    {V : Type u} [AddCommGroup V] [Module k V] (ρ : RightComodule k H V)
    (K : Type u) [Field K] [Algebra k K],
    LinearMap.ker ((invariantDifference H ρ).baseChange K) =
      (invariants H ρ).baseChange K
end Specs.GeoVolumeTwo.GIT01
