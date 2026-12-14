import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Data.Nat.Factorial.Basic

open scoped Manifold ContDiff
open Function

namespace LocalUniformity.ExpDerivativeSpec

universe u v

/-- The unshifted Lie algebra series starts with the whole algebra at paper index one. -/
def lowerCentralStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u, v},
  N.lowerCentral 1 = ⊤ ∧
    ∀ i : ℕ, 0 < i →
      N.lowerCentral (i + 1) = ⁅(⊤ : LieIdeal ℝ N.Algebra), N.lowerCentral i⁆

def nilpotentAlgebraStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u, v},
  LieRing.IsNilpotent N.Algebra

/-- In dimension zero the connected Lie group and its tangent algebra are trivial. -/
def zeroDimensionStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u, v},
  Subsingleton N.Model → Subsingleton N.G ∧ Subsingleton N.Algebra

/-- The epsilon-selected map really is the uniquely determined exponential. -/
def exponentialStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u, v},
  N.IsExponential N.exp ∧ ∀ e : N.Algebra → N.G, N.IsExponential e → e = N.exp

def oneParameterStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u, v},
  ∀ X : N.Algebra,
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, N.Model) ∞ (fun t : ℝ => N.exp (t • X)) ∧
    ∀ t u : ℝ, N.exp ((t + u) • X) = N.exp (t • X) * N.exp (u • X)

def smoothExponentialStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u, v},
  ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ (fun X : N.Model => N.exp X)

/-- Allowed truncation at the index where the lower-central terms become zero.
This includes the zero-dimensional case, where the empty sum is zero. -/
def logarithmicDerivativeStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u, v},
  ∀ s : ℕ, N.lowerCentral (s + 1) = ⊥ → ∀ X V : N.Algebra,
    mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model)
      (fun g : N.G => (N.exp X)⁻¹ * g) (N.exp X)
      (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (fun Y : N.Model => N.exp Y) (X : N.Model)
        (show TangentSpace (M := N.Model) (𝓘(ℝ, N.Model)) (X : N.Model) from V)) =
      ∑ j ∈ Finset.range s,
        ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
          ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V

/-- The adjoint action is the derivative at the identity of conjugation. -/
def adjointExponentialStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u, v},
  ∀ s : ℕ, N.lowerCentral (s + 1) = ⊥ → ∀ X V : N.Algebra,
    mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model)
      (fun g : N.G => N.exp X * g * (N.exp X)⁻¹) (1 : N.G) V =
      ∑ j ∈ Finset.range s,
        (1 / (j.factorial : ℝ)) • ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V

def localInverseStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u, v},
  IsLocalDiffeomorph 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ (fun X : N.Model => N.exp X)

end LocalUniformity.ExpDerivativeSpec
