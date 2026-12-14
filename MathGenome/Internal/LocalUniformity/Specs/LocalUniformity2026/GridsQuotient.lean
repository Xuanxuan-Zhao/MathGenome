import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsInducedCoordinates

namespace LocalUniformity.GridsQuotientSpec

universe u v

open GridsInducedCoordinatesSpec

/-- The common budget has the varying-dimensional and fixed-dimensional bounds
of the geometric size convention. -/
def budgetBoundsStatement : Prop :=
  (∀ d M C : ℕ, 1 ≤ M →
    (budget d M C : ℝ) ≤
      Real.exp ((1 + (d : ℝ) + Real.log (2 * (M : ℝ))) ^ (6 * C + 4 : ℕ))) ∧
  ∀ d C : ℕ, ∃ A : ℕ, ∀ M : ℕ, 1 ≤ M → budget d M C ≤ (2 * M) ^ A

/-- The projection onto the quotient by a rational ideal. The chosen linear
section lifts each induced filtration layer back into its original layer. -/
def quotientGridsStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
    (I : LieIdeal ℝ N.Algebra) (e : ℕ) (a : Module.Basis (Fin e) ℝ I),
    N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
    (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M) →
    let H := budget d M C
    ∃ (U : Subgroup N.G) (_ : U.Normal),
      (U : Set N.G) = N.exp '' (I : Set N.Algebra) ∧
      let π := QuotientGroup.mk' U
      IsLattice (X.lattice.map π) ∧ (∀ i, IsLattice ((X.lattice.map π).subgroupOf
        ((X.layer i).map π))) ∧
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
        (f : P.G ≃* (N.G ⧸ U)) (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra)
        (J : P.Algebra →ₗ[ℝ] N.Algebra)
        (r : ℕ) (b : Module.Basis (Fin r) ℝ P.Algebra),
        r ≤ d ∧ Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
        L.toLinearMap.ker = I.toSubmodule ∧ Function.RightInverse J L ∧
        (∀ z, f (P.exp (L z)) = π (N.exp z)) ∧
        (∀ x, P.log (f.symm (π x)) = L (N.log x)) ∧
        (∀ i z, z ∈ Y.lieLayer i → J z ∈ X.lieLayer i) ∧
        Y.lattice.map f.toMonoidHom = X.lattice.map π ∧
        (∀ i, (Y.layer i).map f.toMonoidHom = (X.layer i).map π) ∧
        (∀ i j, RationalEntryHeightAtMost (b.repr (L (B.basis i)) j) H) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (b i)) j) H) ∧
        IsAdaptedFlag Y.toFilteredLieGroup b ∧ ChartSpec.RationalBasis b H ∧
        (∃ inner outer : ℕ, inner ≤ H ∧ outer ≤ H ∧
          GridsSpec.HasLogarithmicGrids b Y.lattice outer inner) ∧
        ∃ A : AdaptedIntegralBasis Y r,
          BoundedChange b A.basis H ∧ ChartSpec.RationalBasis A.basis H ∧
          (∀ j, basisTail (fun i => A.basis i) j = basisTail (fun i => b i) j) ∧
          let E := orderedExponential (fun j => A.basis j)
          let box := E '' {t : Fin r → ℝ | ∀ j, t j ∈ Set.Ico (0 : ℝ) 1}
          (∀ x : Y.Quotient, ∃! g : P.G, g ∈ box ∧ QuotientGroup.mk g = x) ∧
          ∀ g ∈ box, ‖ChartSpec.logCoords A.basis g‖ ≤ (H : ℝ)

end LocalUniformity.GridsQuotientSpec
