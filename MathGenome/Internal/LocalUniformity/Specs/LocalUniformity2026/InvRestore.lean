import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvOutside

namespace LocalUniformity.InvRestoreSpec

open InvPolySpec InvSizeSpec

universe u v

/-- Lift a factorization from a realized central quotient. The linear section
preserves filtration layers, and the bounds use the adapted integral bases. -/
def quotientLiftStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (N P : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
      (Y : FilteredNilmanifold P k) (d m n : ℕ)
      (B : AdaptedIntegralBasis M d) (B' : AdaptedIntegralBasis Y m) (A : ℝ)
      (π : N.G →* P.G) (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra)
      (S : P.Algebra →ₗ[ℝ] N.Algebra)
      (e : ℕ) (a : Module.Basis (Fin e) ℝ L.toLinearMap.ker)
      (T : Submodule ℝ N.Algebra) (T' : Submodule ℝ P.Algebra)
      (ξ : T →ₗ[ℝ] ℝ) (ξ' : T' →ₗ[ℝ] ℝ)
      (g : AdaptedPolynomial M.toFilteredLieGroup r),
      2 ≤ A → ControlledCount A C d → m ≤ d →
      B.structureConstantsHeightAtMost (Q A C) →
      (∀ Z ∈ L.toLinearMap.ker, ∀ X : N.Algebra, ⁅Z, X⁆ = 0) →
      (∀ z, π (N.exp z) = P.exp (L z)) →
      Function.RightInverse S L →
      (∀ i z, z ∈ Y.lieLayer i → S z ∈ M.lieLayer i) →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (S (B'.basis i)) j) (Q A C)) →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (Q A C)) →
      (∀ Z : T, L (Z : N.Algebra) ∈ T') →
      (∀ (Z : T) (Z' : T'), L (Z : N.Algebra) = (Z' : P.Algebra) → ξ Z = ξ' Z') →
      ∀ (H' : Subgroup P.G) (ε' p' γ' : AdaptedPolynomial Y.toFilteredLieGroup r),
      B'.subgroupHeightAtMost H' (Q A C) →
      SmoothAtScale B' A C n ε' → RationalPolynomial B' A C γ' →
      (∀ x, π (g.eval x) = ε'.eval x * p'.eval x * γ'.eval x) →
      (∀ x, p'.eval x ∈ H') →
      (∀ Z : T', P.exp (Z : P.Algebra) ∈ H' → ξ' Z = 0) →
      (g.eval 0 = 1 → ε'.eval 0 = 1 ∧ p'.eval 0 = 1 ∧ γ'.eval 0 = 1) →
      ∃ ε p γ : AdaptedPolynomial M.toFilteredLieGroup r,
        B.subgroupHeightAtMost (H'.comap π) (Q A D) ∧
        SmoothAtScale B A D n ε ∧ RationalPolynomial B A D γ ∧
        (∀ β, ε.coefficient β = S (ε'.coefficient β) ∧
          γ.coefficient β = S (γ'.coefficient β)) ∧
        (∀ x, g.eval x = ε.eval x * p.eval x * γ.eval x) ∧
        (∀ x, p.eval x ∈ H'.comap π) ∧
        (∀ Z : T, N.exp (Z : N.Algebra) ∈ H'.comap π → ξ Z = 0) ∧
        (g.eval 0 = 1 → ε.eval 0 = 1 ∧ p.eval 0 = 1 ∧ γ.eval 0 = 1)

/-- Work in the realized first middle group L with the controlled restriction
lattice Λ = L ∩ r₀Γr₀⁻¹. The factors are in the coordinates obtained after
reversing the progression substitution. -/
def restoreInitialStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d n : ℕ)
      (B : AdaptedIntegralBasis M d) (A : ℝ)
      (J : Subgroup N.G) (u e₀ v r₁ : AdaptedPolynomial M.toFilteredLieGroup r),
      2 ≤ A → ControlledCount A C d →
      B.structureConstantsHeightAtMost (Q A C) →
      B.subgroupHeightAtMost J (Q A C) →
      SmoothAtScale B A C n e₀ → RationalPolynomial B A C r₁ →
      u.eval 0 = 1 →
      (∀ x, u.eval x = e₀.eval x * v.eval x * r₁.eval x) →
      (∀ x, v.eval x ∈ J) →
      ∃ (a γ₀ b : N.G) (e p γ : AdaptedPolynomial M.toFilteredLieGroup r),
        a ∈ J ∧ γ₀ ∈ J ⊓ M.lattice ∧ v.eval 0 = a * γ₀ ∧
        (∀ j, |B.basis.repr (N.log a) j| ≤ Q A D) ∧
        b = γ₀ * r₁.eval 0 ∧ b = (e₀.eval 0 * a)⁻¹ ∧
        (∀ j, RationalEntryHeightAtMost (B.basis.repr (N.log b) j) (Q A D)) ∧
        let H := J.comap (MulAut.conj b).toMonoidHom
        B.subgroupHeightAtMost H (Q A D) ∧
        (∀ Z : N.Algebra, (∀ X : N.Algebra, ⁅Z, X⁆ = 0) →
          (N.exp Z ∈ H ↔ N.exp Z ∈ J)) ∧
        SmoothAtScale B A D n e ∧ RationalPolynomial B A D γ ∧
        (∀ x, e.eval x = e₀.eval x * a * b ∧
          p.eval x = b⁻¹ * a⁻¹ * v.eval x * γ₀⁻¹ * b ∧
          γ.eval x = b⁻¹ * γ₀ * r₁.eval x) ∧
        (∀ x, u.eval x = e.eval x * p.eval x * γ.eval x) ∧
        (∀ x, p.eval x ∈ H) ∧
        e.eval 0 = 1 ∧ p.eval 0 = 1 ∧ γ.eval 0 = 1

end LocalUniformity.InvRestoreSpec
