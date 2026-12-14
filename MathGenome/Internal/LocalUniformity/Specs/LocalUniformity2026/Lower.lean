import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvFreeze

namespace LocalUniformity.LowerSpec

open InvSizeSpec InvPolySpec InvFreezeSpec

noncomputable section

universe u v

/-- Smoothness in coordinates based at the left corner of a subbox. Its
coefficient scale is the side of the subbox. -/
def SmoothOnSubbox {N : NilpotentLieGroup.{u,v}} {k d r : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (A : ℝ) (C : ℕ) (m : ℝ) (corner : Fin r → ℝ)
    (ε : AdaptedPolynomial M.toFilteredLieGroup r) : Prop :=
  ∃ p : AdaptedPolynomial M.toFilteredLieGroup r,
    0 < m ∧ (∀ β j, |B.basis.repr (p.coefficient β) j| ≤
      Q A C / m ^ totalDegree β.val) ∧ ∀ x, p.eval x = ε.eval (x + corner)

/-- Common logarithmic denominators allow one grid, subordinate to all
of the conjugate lattices, including when there are many residues. -/
def commonGridStatement.{a,b} : Prop :=
  ∀ s k C : ℕ, ∃ C' : ℕ, ∀ (N : NilpotentLieGroup.{a,b}) (d : ℕ)
    (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d) (A : ℝ) (D : ℕ),
    N.lowerCentral (s + 1) = ⊥ → 2 ≤ A →
    ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
    0 < D → (D : ℝ) ≤ Q A C →
    ∃ (q : ℕ) (Λ : Subgroup N.G),
      0 < q ∧ (q : ℝ) ≤ Q A C' ∧
      (Λ : Set N.G) = GridsSpec.expCoords B.basis '' GridsSpec.Grid d q ∧
      ∀ a : N.G, ChartSpec.logCoords B.basis a ∈ GridsSpec.DenominatorGrid d D →
        ∀ z ∈ Λ, a⁻¹ * z * a ∈ M.lattice

/-- Exact degree reduction on a fixed multiple of a box. The polynomial in the
output is in coordinates relative to `origin`. A smooth coefficient bound
on a smaller subbox with a controlled displacement and relative side suffices. -/
def lowerStatement.{a,b} : Prop :=
  ∀ s k r C R : ℕ, 2 ≤ k → ∃ C' : ℕ,
    ∀ (N : NilpotentLieGroup.{a,b}) (d n : ℕ) (m : ℝ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d) (A : ℝ)
      (origin : ZPoint r) (offset : Fin r → ℝ)
      (H : Subgroup N.G) (g ε w γ : AdaptedPolynomial M.toFilteredLieGroup r)
      (T : Submodule ℝ N.Algebra) (η : T →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
      N.lowerCentral (s + 1) = ⊥ → 2 ≤ A → 0 < n →
      ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      B.subgroupHeightAtMost H (Q A C) →
      (T : Set N.Algebra) = M.lieLayer k → HasVerticalFrequency M η F →
      (∀ Z : T, N.exp (Z : N.Algebra) ∈ H → η Z = 0) →
      B.LipschitzObservable F → B.lipschitzNorm F ≤ Q A C →
      (∀ x, g.eval x = ε.eval x * w.eval x * γ.eval x) →
      (∀ x, w.eval x ∈ H) → RationalPolynomial B A C γ →
      (n : ℝ) / Q A C ≤ m →
      (∀ i, |offset i| ≤ (R : ℝ) * n) →
      SmoothOnSubbox B A C m (toReal origin + offset) ε →
      ∃ (P : NilpotentLieGroup.{a,a}) (e : ℕ) (Y : FilteredNilmanifold P (k - 1))
        (E : AdaptedIntegralBasis Y e) (p : AdaptedPolynomial Y.toFilteredLieGroup r)
        (F' : Y.Quotient → ℂ),
        ControlledCount A C' e ∧ E.structureConstantsHeightAtMost (Q A C') ∧
        E.LipschitzObservable F' ∧ E.lipschitzNorm F' ≤ Q A C' ∧
        ∀ z : ZPoint r, (∀ i, |(z i : ℝ)| ≤ (R : ℝ) * n) →
          F (QuotientGroup.mk (g.eval (toReal (origin + z)))) =
            F' (QuotientGroup.mk (p.eval (toReal z)))

end

end LocalUniformity.LowerSpec
