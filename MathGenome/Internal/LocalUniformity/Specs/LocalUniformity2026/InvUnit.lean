import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvExtension
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMultidegreeData

open scoped BigOperators

namespace LocalUniformity.InvUnitSpec

universe u v w

open InvSizeSpec InvExtensionSpec InvMultidegreeDataSpec

/-- A controlled rational basis of the central space in the ambient lattice coordinates. -/
def ControlledCentralBasis {N : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (A : ℝ) (c : ℕ)
    {T : Submodule ℝ N.Algebra} (a : Module.Basis (Fin e) ℝ T) : Prop :=
  ControlledCount A c e ∧
  (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (Q A c)) ∧
  ∀ (Z : T) (X : N.Algebra), ⁅(Z : N.Algebra), X⁆ = 0

/-- The intrinsic central torus uses the actual intersection lattice. Its orbit
at every base point carries a uniformly comparable induced distance. -/
def orbitComparisonStatement.{a,b} : Prop :=
  ∀ s k c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{a,b}) (d e : ℕ) (M : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis M d) (T : Submodule ℝ N.Algebra)
      (a : Module.Basis (Fin e) ℝ T),
      N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
      ControlledCentralBasis B A c a →
      ∃ (P : NilpotentLieGroup.{a,b}) (Y : FilteredNilmanifold P k)
        (E : AdaptedIntegralBasis Y e) (f : P.G →* N.G)
        (L : P.Algebra ≃ₗ[ℝ] T),
        Function.Injective f ∧ (∀ z, f (P.exp z) = N.exp (L z : N.Algebra)) ∧
        (∀ g h, Commute (f g) h) ∧ Y.lattice = M.lattice.comap f ∧
        ControlledModel E A C ∧
        ∀ (g h : P.G) (x : M.Quotient),
          let y : Y.Quotient := QuotientGroup.mk g
          let z : Y.Quotient := QuotientGroup.mk h
          E.quotientDistance y z ≤ Q A C * B.quotientDistance (f g • x) (f h • x) ∧
          B.quotientDistance (f g • x) (f h • x) ≤ Q A C * E.quotientDistance y z

/-- A unit vector of the specified integral frequency on the given model.
Frequency values are bounded in the controlled rational basis of the central space. -/
def existsUnitVectorStatement.{a,b} : Prop :=
  ∀ s k c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{a,b}) (d e : ℕ) (M : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis M d) (T : Submodule ℝ N.Algebra)
      (a : Module.Basis (Fin e) ℝ T) (η : T →ₗ[ℝ] ℝ),
      N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
      ControlledCentralBasis B A c a →
      InvPolySpec.IntegralFrequency M η → (∀ j, |η (a j)| ≤ Q A c) →
      ∃ (m : ℕ) (Θ : M.Quotient → EuclideanSpace ℂ (Fin m)),
        ControlledVectorObservable B A C Θ ∧
        IsUnitVectorObservable Θ ∧ HasVectorVerticalFrequency η Θ

/-- Pointwise insertion uses all coordinates of one unit vector on the same space.
The scalar can vanish and no regularity of it is needed for the equality. -/
def insertionStatement.{a} : Prop :=
  ∀ (X : Type a) (m : ℕ) (F : X → ℂ) (Θ : X → EuclideanSpace ℂ (Fin m)),
    (∀ x, ‖Θ x‖ = 1) →
    ∀ x, F x = ∑ j, (F x * conjugate (Θ x j)) * Θ x j

/-- Repeated insertions use one common domain. For fixed number of insertions,
the count of coordinate choices is still controlled by one exponent. -/
def repeatedInsertionStatement.{a} : Prop :=
  ∀ n c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (X : Type a) (m : Fin n → ℕ) (F : X → ℂ)
      (Θ : ∀ i, X → EuclideanSpace ℂ (Fin (m i))),
      (∀ i, (m i : ℝ) ≤ Q A c) → (∀ i x, ‖Θ i x‖ = 1) →
      (Fintype.card (∀ i, Fin (m i)) : ℝ) ≤ Q A C ∧
      ∀ x, F x = ∑ j : (∀ i, Fin (m i)),
        (F x * ∏ i, conjugate (Θ i x (j i))) * ∏ i, Θ i x (j i)

end LocalUniformity.InvUnitSpec
