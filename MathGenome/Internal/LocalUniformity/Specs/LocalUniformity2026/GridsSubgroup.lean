import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsInducedCoordinates

namespace LocalUniformity.GridsSubgroupSpec

universe u v

open GridsInducedCoordinatesSpec

/-- The half-open ordered box represents each right coset once and has
bounded size in logarithmic coordinates. -/
def BoundedFundamentalBox {P : NilpotentLieGroup.{u,v}} {k e : ℕ}
    {Y : FilteredNilmanifold P k} (A : AdaptedIntegralBasis Y e) (H : ℕ) : Prop :=
  let E := orderedExponential (fun i => A.basis i)
  let box := {x : Fin e → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  Set.BijOn (fun x => QuotientGroup.mk (s := Y.lattice) (E x)) box Set.univ ∧
  ∀ x ∈ box, ‖ChartSpec.logCoords A.basis (E x)‖ ≤ (H : ℝ)

/-- Restriction to the actual exponential subgroup, with its intersection
lattice and the induced filtration. -/
def subgroupGridsStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
    (S : LieSubalgebra ℝ N.Algebra) (e : ℕ) (a : Module.Basis (Fin e) ℝ S),
    N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
    (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M) →
    let H := budget d M C
    ∃ (U : Subgroup N.G),
      (U : Set N.G) = N.exp '' (S : Set N.Algebra) ∧ IsClosed (U : Set N.G) ∧
      IsRationalSubgroup X.lattice U ∧
      (∀ i, IsLattice ((X.lattice.subgroupOf U).subgroupOf ((X.layer i).subgroupOf U))) ∧
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
        (f : P.G ≃* U) (L : P.Algebra ≃ₗ⁅ℝ⁆ S)
        (b : Module.Basis (Fin e) ℝ P.Algebra) (J : N.Algebra →ₗ[ℝ] P.Algebra),
        let incl := S.toSubmodule.subtype.comp L.toLinearEquiv.toLinearMap
        Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧ e ≤ d ∧
        (∀ z, (f (P.exp z) : N.G) = N.exp (L z : S)) ∧
        Y.lattice.map f.toMonoidHom = X.lattice.subgroupOf U ∧
        (∀ i, (Y.layer i).map f.toMonoidHom = (X.layer i).subgroupOf U) ∧
        (∃ inner outer : ℕ, inner ≤ H ∧ outer ≤ H ∧
          GridsSpec.HasLogarithmicGrids (a.map L.toLinearEquiv.symm) Y.lattice outer inner) ∧
        Function.LeftInverse J incl ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (incl (b i)) j) H) ∧
        (∀ i j, RationalEntryHeightAtMost (b.repr (J (B.basis i)) j) H) ∧
        BoundedChange a (b.map L.toLinearEquiv) H ∧
        IsAdaptedFlag Y.toFilteredLieGroup b ∧ ChartSpec.RationalBasis b H ∧
        (∃ inner outer : ℕ, inner ≤ H ∧ outer ≤ H ∧
          GridsSpec.HasLogarithmicGrids b Y.lattice outer inner) ∧
        ∃ A : AdaptedIntegralBasis Y e,
          (∀ j, basisTail (fun i => A.basis i) j = basisTail (fun i => b i) j) ∧
          BoundedChange b A.basis H ∧ ChartSpec.RationalBasis A.basis H ∧
          BoundedFundamentalBox A H

end LocalUniformity.GridsSubgroupSpec
