import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Basis
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open scoped Manifold ContDiff

namespace LocalUniformity.HaarSubgroupGeometrySpec

universe u v w

def exponentialTopologyStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (_B : AdaptedIntegralBasis M d),
    Continuous N.exp ∧ Continuous N.log ∧ Function.LeftInverse N.log N.exp ∧
      Function.RightInverse N.log N.exp

def orderedChartContinuousStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d), Continuous B.orderedChart

def expContMDiffTwoStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (_B : AdaptedIntegralBasis M d),
    ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) 2 (fun X : N.Model => N.exp X)

def subgroupLogLieSubalgebraStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (_B : AdaptedIntegralBasis M d) (H : Subgroup N.G),
    IsClosed (H : Set N.G) → IsConnected (H : Set N.G) →
    ∃ S : LieSubalgebra ℝ N.Algebra, (S : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G)

def subgroupExponentialHomeomorphStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} (H : Subgroup N.G) (S : LieSubalgebra ℝ N.Algebra),
    (S : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G) →
    Function.LeftInverse N.log N.exp → Function.RightInverse N.log N.exp →
    Continuous N.exp → Continuous N.log →
    ∃ e : S ≃ₜ H, ∀ X : S, (e X : N.G) = N.exp (X : N.Algebra)

def rationalSubgroupIsClosedStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} (M : FilteredNilmanifold N k)
    (H : Subgroup N.G), IsRationalSubgroup M.lattice H → IsClosed (H : Set N.G)

def correctionCongrStatement : Prop :=
  ∀ {ι : Type w} {d : ℕ} {p : MvPolynomial (ι × Fin d) ℝ} {j : Fin d},
    (∀ a ∈ p.support, ∀ q, a q ≠ 0 → q.2 < j) →
    ∀ {t s : ι × Fin d → ℝ}, (∀ q, q.2 < j → t q = s q) → p.eval t = p.eval s

/-- A closed connected subgroup with its actual topology, modeled on its
ambient logarithmic Lie subalgebra. The two exponential maps are those
selected by the respective left-invariant differential equations. -/
def closedConnectedSubgroupGeometryStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (_B : AdaptedIntegralBasis M d) (H : Subgroup N.G),
    IsClosed (H : Set N.G) → IsConnected (H : Set N.G) →
    ∃ (S : LieSubalgebra ℝ N.Algebra) (N_H : NilpotentLieGroup.{u,v})
      (f : N_H.G ≃* H) (A : N_H.Algebra ≃ₗ[ℝ] S),
      (S : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G) ∧
      Continuous f ∧ Continuous f.symm ∧
      ∀ X : N_H.Algebra, ((f (N_H.exp X) : H) : N.G) =
        N.exp ((A X : S) : N.Algebra)

end LocalUniformity.HaarSubgroupGeometrySpec
