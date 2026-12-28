import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SWhitehead
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open KTheoryFoundations
open scoped MonoidAlgebra

namespace JointTopology.Surgery.SCharacter.Expected
universe u

/-- The fifth-root evaluation, its absolute determinant on K₁, and descent
to Whitehead classes, with formulas on finite matrices and individual units. -/
def Character : Prop :=
  ∀ {G : Type u} [Group G] (t : G), Nat.card G = 5 →
    (∀ x, x ∈ Subgroup.zpowers t) →
    ∃ (ρ : G →* ℂˣ) (f : ℤ[G] →+* ℂ)
      (d : KOne ℤ[G] →* {r : ℝ // 0 < r})
      (χ : WhiteheadGroup G →* {r : ℝ // 0 < r}),
      (ρ t).val = Complex.exp (2 * Real.pi * Complex.I / 5) ∧
      (∀ (g : G) (a : ℤ), f (MonoidAlgebra.single g a) = (a : ℂ) * (ρ g).val) ∧
      (∀ x, (d x).val = ‖(KOne.det ℂ (KOne.map f x)).val‖) ∧
      (∀ a, d (WhiteheadGroup.signedClass G a) = 1) ∧
      χ.comp (WhiteheadGroup.mk G) = d ∧
      (∀ {n : ℕ} (A : FiniteGL ℤ[G] n),
        (χ (Whitehead.matrixClass A)).val = ‖(A.val.map f).det‖) ∧
      (∀ {n m : ℕ} (h : n ≤ m) (A : FiniteGL ℤ[G] n),
        ‖((blockGL h A).val.map f).det‖ = ‖(A.val.map f).det‖) ∧
      (∀ a : (ℤ[G])ˣ, (χ (WhiteheadGroup.mk G
        (KOne.of (StableGL.ofUnit ℤ[G] a)))).val = ‖f a.val‖)

end JointTopology.Surgery.SCharacter.Expected
