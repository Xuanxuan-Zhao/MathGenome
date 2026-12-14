import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CircleModel

namespace LocalUniformity.RealizeShiftProductsSpec

open InvRankDataSpec

universe u v a b

/-- The product uses the component group, Lie algebra, lattice, filtrations,
ordered basis, log coefficients and observable under the specified identifications. -/
def IsShiftTestProduct {t : ℕ} (φ : ShiftTest.{u,v} t) (ψ : ShiftTest.{a,b} t)
    (ω : ShiftTest.{max u a,max v b} t) : Prop :=
  ω.ambientDegree = max φ.ambientDegree ψ.ambientDegree ∧
  ∃ (e : ω.group.G ≃* φ.group.G × ψ.group.G)
    (E : ω.group.Algebra ≃ₗ[ℝ] φ.group.Algebra × ψ.group.Algebra)
    (order : Fin ω.dimension ≃ Fin φ.dimension ⊕ Fin ψ.dimension)
    (π₁ : ω.manifold.Quotient → φ.manifold.Quotient)
    (π₂ : ω.manifold.Quotient → ψ.manifold.Quotient),
    Continuous e ∧ Continuous e.symm ∧
    (∀ X, e (ω.group.exp X) = (φ.group.exp (E X).1, ψ.group.exp (E X).2)) ∧
    (∀ x, x ∈ ω.manifold.lattice ↔ (e x).1 ∈ φ.manifold.lattice ∧
      (e x).2 ∈ ψ.manifold.lattice) ∧
    (∀ i x, x ∈ ω.manifold.layer i ↔ (e x).1 ∈ φ.manifold.layer i ∧
      (e x).2 ∈ ψ.manifold.layer i) ∧
    (∀ α X, X ∈ ω.filtration.layer α ↔ (E X).1 ∈ φ.filtration.layer α ∧
      (E X).2 ∈ ψ.filtration.layer α) ∧
    StrictMono (fun i => order.symm (.inl i)) ∧
    StrictMono (fun i => order.symm (.inr i)) ∧
    (∀ i, E (ω.basis.basis i) =
      Sum.elim (fun j => (φ.basis.basis j, 0)) (fun j => (0, ψ.basis.basis j)) (order i)) ∧
    (∀ x, π₁ (QuotientGroup.mk x) = QuotientGroup.mk (e x).1) ∧
    (∀ x, π₂ (QuotientGroup.mk x) = QuotientGroup.mk (e x).2) ∧
    (∀ x y, φ.basis.quotientDistance (π₁ x) (π₁ y) ≤ ω.basis.quotientDistance x y ∧
      ψ.basis.quotientDistance (π₂ x) (π₂ y) ≤ ω.basis.quotientDistance x y) ∧
    (∀ x, ω.test.observable x = φ.test.observable (π₁ x) * ψ.test.observable (π₂ x)) ∧
    (∀ α, E (ω.test.trajectory.coefficient α) =
      (φ.test.trajectory.coefficient α, ψ.test.trajectory.coefficient α)) ∧
    ∀ (Z : ω.filtration.layer (shiftDegree t))
      (X : φ.filtration.layer (shiftDegree t)) (Y : ψ.filtration.layer (shiftDegree t)),
      E (Z : ω.group.Algebra) = ((X : φ.group.Algebra), (Y : ψ.group.Algebra)) →
      ω.frequency Z = φ.frequency X + ψ.frequency Y

def shiftTestProductStatement : Prop :=
  ∀ (t C : ℕ), ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (φ : ShiftTest.{u,v} t) (ψ : ShiftTest.{a,b} t),
      φ.IsControlled A C → ψ.IsControlled A C →
      ∃ ω : ShiftTest.{max u a,max v b} t, ω.IsControlled A D ∧
        IsShiftTestProduct φ ψ ω ∧
        ∀ h n : ℤ, ω.eval h n = φ.eval h n * ψ.eval h n

def linearPhaseShiftTestStatement : Prop :=
  ∃ (C : ℕ) (S : CircleModelSpec.StandardCircle 1), ∀ (t : ℕ), 1 ≤ t → ∀ s : ℝ,
    ∃ φ : ShiftTest.{0,0} t, φ.ambientDegree = 1 ∧ φ.frequency = 0 ∧
      (∀ A : ℝ, 2 ≤ A → φ.IsControlled A C) ∧
      (∀ h n : ℤ, φ.eval h n = additivePhase (s * (n : ℝ))) ∧
      (∀ h₁ h₂ h₃ h₄ n x : ℤ,
        φ.eval h₁ n * φ.eval h₂ (n+x) *
          conjugate (φ.eval h₃ n * φ.eval h₄ (n+x)) = 1) ∧
      HEq φ.manifold S.manifold ∧ HEq φ.basis S.basis

end LocalUniformity.RealizeShiftProductsSpec
