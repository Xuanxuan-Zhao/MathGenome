import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPairModel
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsQuotient

namespace LocalUniformity.InvPairCentralQuotientSpec

open InvPairSpec InvPolySpec InvSizeSpec

universe u v

/-- The actual central quotient of a controlled relative square and the character
induced by the difference of the two original frequencies. -/
def quotientStatement : Prop :=
  ∀ k C : ℕ, ∃ D : ℕ,
    ∀ (A : ℝ) (N P : NilpotentLieGroup.{u,v}) (d e s : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (X : FilteredNilmanifold P k) (BX : AdaptedIntegralBasis X e)
      (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
      (J₀ : ((Fin d → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin e → ℝ))
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ),
      2 ≤ A → ControlledCount A C d → ControlledCount A C e → 2 ≤ s →
      N.lowerCentral (s + 1) = ⊥ → P.lowerCentral (s + 1) = ⊥ →
      B.structureConstantsHeightAtMost (Q A C) → BX.structureConstantsHeightAtMost (Q A C) →
      (S : Set (N.Algebra × N.Algebra)) = pairLayer M 0 →
      (∀ j i, RationalEntryHeightAtMost (J₀ (Pi.single j 1, 0) i) (Q A C) ∧
        RationalEntryHeightAtMost (J₀ (0, Pi.single j 1) i) (Q A C)) →
      (∀ z, J₀ (B.basis.equivFun (l z).val.1, B.basis.equivFun (l z).val.2) =
        BX.basis.equivFun z) →
      η ≠ 0 → ControlledFrequency B A C η → IntegralFrequency M η →
      ∃ (I : LieIdeal ℝ P.Algebra) (m : ℕ) (b : Module.Basis (Fin m) ℝ I)
        (R : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold R k) (t : ℕ)
        (BY : AdaptedIntegralBasis Y t)
        (q : P.G →* R.G) (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
        (J : R.Algebra →ₗ[ℝ] P.Algebra)
        (T : Submodule ℝ R.Algebra) (ξ : T →ₗ[ℝ] ℝ),
        (∀ z, z ∈ I ↔ (l z).val ∈ centralKernel N s η) ∧
        (∀ (z : I) (x : P.Algebra), ⁅z.val, x⁆ = 0) ∧
        ControlledCount A D m ∧
        (∀ i j, RationalEntryHeightAtMost (BX.basis.repr (b i : P.Algebra) j) (Q A D)) ∧
        Continuous q ∧ Function.Surjective q ∧ Function.Surjective L ∧
        R.lowerCentral (s + 1) = ⊥ ∧ t ≤ e ∧ ControlledCount A D t ∧
        BY.structureConstantsHeightAtMost (Q A D) ∧
        (∀ i j, RationalEntryHeightAtMost (BY.basis.repr (L (BX.basis i)) j) (Q A D)) ∧
        (∀ i j, RationalEntryHeightAtMost (BX.basis.repr (J (BY.basis i)) j) (Q A D)) ∧
        Function.RightInverse J L ∧
        (∀ i z, z ∈ Y.lieLayer i → J z ∈ X.lieLayer i) ∧
        (∀ z, q (P.exp z) = R.exp (L z)) ∧
        (∀ z, L z = 0 ↔ (l z).val ∈ centralKernel N s η) ∧
        Y.lattice = X.lattice.map q ∧ (∀ i, Y.layer i = (X.layer i).map q) ∧
        (T : Set R.Algebra) = {w | ∃ z : P.Algebra,
          (l z).val.1 ∈ (N.lowerCentral s).toSubmodule ∧
          (l z).val.2 ∈ (N.lowerCentral s).toSubmodule ∧ L z = w} ∧
        (∀ (z : P.Algebra) (Z₁ Z₂ : (N.lowerCentral s).toSubmodule) (hw : L z ∈ T),
          (l z).val = (Z₁.val, Z₂.val) → ξ ⟨L z, hw⟩ = η (Z₁ - Z₂)) ∧
        ControlledFrequency BY A D ξ

end LocalUniformity.InvPairCentralQuotientSpec
