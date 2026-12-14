import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPair

open scoped BigOperators

namespace LocalUniformity.InvPairModelSpec

open InvPairSpec InvPolySpec InvSizeSpec

noncomputable section

universe u v

def translatedEvalStatement : Prop :=
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {r k : ℕ}
    (b : Point r) (c : MultiIndex r k → E) (x : Fin r → ℝ),
    (∑ j, monomial j.val x • translatedCoefficients b c j) =
      ∑ a, monomial a.val (x + realPoint b) • c a

/-- The relative square with its inherited filtration and actual intersection lattice.
The recovery map takes ambient logarithmic coordinates in the two components. -/
def modelStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v}) (d s : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
      2 ≤ A → ControlledCount A C d → 2 ≤ s →
      N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      ∀ (p : AdaptedPolynomial M.toFilteredLieGroup r)
        (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ),
        p.eval 0 = 1 →
        (∀ β, ‖B.basis.equivFun (p.coefficient β)‖ ≤ Q A C) →
        η ≠ 0 →
      ∃ (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) (U : Subgroup (N.G × N.G))
        (P : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold P k)
        (e : ℕ) (BX : AdaptedIntegralBasis X e)
        (f : P.G ≃* U) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
        (J : ((Fin d → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin e → ℝ)),
        (S : Set (N.Algebra × N.Algebra)) = pairLayer M 0 ∧
        Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
        ControlledCount A D e ∧ BX.structureConstantsHeightAtMost (Q A D) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (l (BX.basis i)).val.1 j) (Q A D) ∧
          RationalEntryHeightAtMost (B.basis.repr (l (BX.basis i)).val.2 j) (Q A D)) ∧
        (∀ j i, RationalEntryHeightAtMost (J (Pi.single j 1, 0) i) (Q A D) ∧
          RationalEntryHeightAtMost (J (0, Pi.single j 1) i) (Q A D)) ∧
        (∀ z, J (B.basis.equivFun (l z).val.1, B.basis.equivFun (l z).val.2) =
          BX.basis.equivFun z) ∧
        (∀ z, (f (P.exp z)).val = (N.exp (l z).val.1, N.exp (l z).val.2)) ∧
        X.lattice.map f.toMonoidHom = (productLattice M).subgroupOf U ∧
        (∀ i z, z ∈ X.lieLayer i ↔ (l z).val ∈ pairLayer M i) ∧
        ∀ h : Point r, ∃ (a γ : N.G) (gₕ : AdaptedPolynomial X.toFilteredLieGroup r),
          a ∈ HaarBoxSpec.unitRegion (orderedExponential fun j => B.basis j) ∧
          γ ∈ M.lattice ∧ p.eval (realPoint h) = a * γ ∧
          ‖ChartSpec.logCoords B.basis a‖ ≤ Q A D ∧
          (∀ j (hj : j ≤ d), M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra) →
            ∀ i, firstLayerCoords B hj (N.log a) i =
              Int.fract (firstLayerCoords B hj (linearPartAt p h) i)) ∧
          gₕ.eval 0 = 1 ∧ (∀ x, (f (gₕ.eval x)).val = pairTrajectory p h a γ x)

end

end LocalUniformity.InvPairModelSpec
