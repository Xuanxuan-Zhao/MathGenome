import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

namespace Specs.JointGeometry.GEO13

open scoped BigOperators

variable {n : ℕ}

local notation "P" => MvPolynomial (Fin n) ℝ

/-- The radical of the symmetric bilinear form `(a,b) ↦ L (a * b)`. -/
noncomputable def stateRadical (L : P →ₗ[ℝ] ℝ) : Submodule ℝ P :=
  ⨅ b : P, LinearMap.ker (L.comp (LinearMap.mul ℝ P b))

def stateRadicalType :=
  ∀ {n : ℕ}, (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) → Submodule ℝ (MvPolynomial (Fin n) ℝ)

abbrev StateQuotient (L : P →ₗ[ℝ] ℝ) := P ⧸ stateRadical L

/-- The inner product and multiplication operators on polynomial classes. -/
structure StateQuotientData (L : P →ₗ[ℝ] ℝ) (B : ℝ) where
  core : InnerProductSpace.Core ℝ (StateQuotient L)
  coord : Fin n → (StateQuotient L →ₗ[ℝ] StateQuotient L)
  inner_mk : ∀ a b : P, core.inner ((stateRadical L).mkQ a) ((stateRadical L).mkQ b) = L (a * b)
  coord_mk : ∀ j (a : P), coord j ((stateRadical L).mkQ a) =
    (stateRadical L).mkQ (MvPolynomial.X j * a)
  coord_symmetric : ∀ j u v, core.inner (coord j u) v = core.inner u (coord j v)
  coord_commute : ∀ i j, Commute (coord i) (coord j)
  norm_one :
    letI := core.toNormedAddCommGroup
    ‖(stateRadical L).mkQ 1‖ = 1
  coord_norm_sq_le :
    letI := core.toNormedAddCommGroup
    ∀ j u, ‖coord j u‖ ^ 2 ≤ B * ‖u‖ ^ 2

def mem_stateRadical_iff : Prop :=
  ∀ {n : ℕ} (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (_ : ∀ a, 0 ≤ L (a ^ 2)) (a : MvPolynomial (Fin n) ℝ),
    a ∈ stateRadical L ↔ L (a ^ 2) = 0

def state_coordinate_sq_bound : Prop :=
  ∀ {n : ℕ} (M : Set (MvPolynomial (Fin n) ℝ)) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (B : ℝ), IsQuadraticModule M → (∀ a ∈ M, 0 ≤ L a) →
    MvPolynomial.C B - (∑ i : Fin n, MvPolynomial.X i ^ 2) ∈ M →
    (∀ a : MvPolynomial (Fin n) ℝ, (∑ i : Fin n, L ((MvPolynomial.X i * a) ^ 2)) ≤
      B * L (a ^ 2)) ∧
    (∀ (a : MvPolynomial (Fin n) ℝ) (j : Fin n),
      L ((MvPolynomial.X j * a) ^ 2) ≤ ∑ i : Fin n, L ((MvPolynomial.X i * a) ^ 2))

def state_quotient_exists : Prop :=
  ∀ {n : ℕ} (M : Set (MvPolynomial (Fin n) ℝ)) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (B : ℝ), IsQuadraticModule M → L 1 = 1 → (∀ a ∈ M, 0 ≤ L a) → 0 < B →
    MvPolynomial.C B - (∑ i : Fin n, MvPolynomial.X i ^ 2) ∈ M →
    Nonempty (StateQuotientData L B)

end Specs.JointGeometry.GEO13
