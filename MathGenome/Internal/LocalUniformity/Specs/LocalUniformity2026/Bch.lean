import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.BchPolynomial
import Mathlib.Topology.Covering.Basic
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Basic

open scoped Manifold ContDiff
open Function

namespace LocalUniformity.BchSpec

universe u v

/-- Lie algebra filtration with the same indexing and terminal convention as
the shared group filtration. -/
structure LieFiltration (N : NilpotentLieGroup.{u,v}) (k : ℕ) where
  layer : ℕ → LieSubalgebra ℝ N.Algebra
  layer_zero : layer 0 = ⊤
  layer_one : layer 1 = ⊤
  decreasing : Antitone layer
  trivial : ∀ i, k < i → layer i = ⊥
  bracket_mem : ∀ i j ⦃x y : N.Algebra⦄,
    x ∈ layer i → y ∈ layer j → ⁅x, y⁆ ∈ layer (i + j)

def coveringStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u,v}, IsCoveringMap N.exp

def diffeomorphismStatement : Prop :=
  ∀ N : NilpotentLieGroup.{u,v},
    LeftInverse N.log N.exp ∧ RightInverse N.log N.exp ∧
    ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ (fun X : N.Model => N.exp X) ∧
    ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ (show N.G → N.Model from N.log)

def coordinateLawStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (s : ℕ), N.lowerCentral (s + 1) = ⊥ →
    ∀ g h : N.G, N.log (g * h) = BchPolynomialSpec.lawValue s (N.log g) (N.log h)

def adjointStatement : Prop :=
  ExpDerivativeSpec.adjointExponentialStatement.{u,v}

def subalgebraStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (S : LieSubalgebra ℝ N.Algebra),
    ∃ H : Subgroup N.G, (H : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
      IsClosed (H : Set N.G) ∧ IsConnected (H : Set N.G)

def subgroupStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (H : Subgroup N.G),
    IsClosed (H : Set N.G) → IsConnected (H : Set N.G) →
    ∃ S : LieSubalgebra ℝ N.Algebra, (S : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G) ∧
      N.exp '' (S : Set N.Algebra) = (H : Set N.G)

def idealStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (I : LieIdeal ℝ N.Algebra),
    ∃ H : Subgroup N.G, (H : Set N.G) = N.exp '' (I : Set N.Algebra) ∧
      H.Normal ∧ IsClosed (H : Set N.G) ∧ IsConnected (H : Set N.G)

def quotientStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (I : LieIdeal ℝ N.Algebra)
    (H : Subgroup N.G) [H.Normal],
    (H : Set N.G) = N.exp '' (I : Set N.Algebra) →
    letI : TopologicalSpace (N.Algebra ⧸ I) :=
      inferInstanceAs (TopologicalSpace (N.Algebra ⧸ I.toSubmodule))
    ∃ e : (N.G ⧸ H) ≃ₜ (N.Algebra ⧸ I),
      (∀ g : N.G, e (QuotientGroup.mk g) = I.mkQ (N.log g)) ∧
      ∀ (s : ℕ), N.lowerCentral (s + 1) = ⊥ → ∀ a b : N.G ⧸ H,
        e (a * b) = BchPolynomialSpec.lawValue s (e a) (e b)

def idealCommutatorStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (I : LieIdeal ℝ N.Algebra) (H : Subgroup N.G),
    (H : Set N.G) = N.exp '' (I : Set N.Algebra) →
    (↑⁅(⊤ : Subgroup N.G), H⁆ : Set N.G) =
      N.exp '' (↑⁅(⊤ : LieIdeal ℝ N.Algebra), I⁆ : Set N.Algebra)

def bracketBridgeStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (H K M : Subgroup N.G)
    (S T : LieSubalgebra ℝ N.Algebra) (U : LieIdeal ℝ N.Algebra),
    (H : Set N.G) = N.exp '' (S : Set N.Algebra) →
    (K : Set N.G) = N.exp '' (T : Set N.Algebra) →
    (M : Set N.G) = N.exp '' (U : Set N.Algebra) →
    (⁅H, K⁆ ≤ M ↔ ∀ ⦃x y : N.Algebra⦄, x ∈ S → y ∈ T → ⁅x, y⁆ ∈ U)

def exponentiateFiltrationStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (L : LieFiltration N k),
    ∃ F : FilteredLieGroup N k, ∀ i,
      (F.layer i : Set N.G) = N.exp '' (L.layer i : Set N.Algebra) ∧
      F.lieLayer i = (L.layer i : Set N.Algebra)

def logarithmFiltrationStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k : ℕ) (F : FilteredLieGroup N k),
    ∃ L : LieFiltration N k, ∀ i,
      (L.layer i : Set N.Algebra) = F.lieLayer i ∧
      N.exp '' (L.layer i : Set N.Algebra) = (F.layer i : Set N.G)

def integerPowerStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (g : N.G) (z : ℤ),
    N.realPower g (z : ℝ) = g ^ z

end LocalUniformity.BchSpec
