import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsCore
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsInducedCoordinates
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ChainMetric
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.HaarBox

open scoped BigOperators Manifold ContDiff

namespace LocalUniformity.GridsSpec

universe u v

noncomputable section

abbrev budget := RationalOpsSpec.iteratedBudget

/-- The integral grid with spacing q. Negative and arbitrarily large
integer coordinates are allowed. -/
def Grid (d q : ℕ) : Set (Fin d → ℝ) :=
  Set.range (fun z : Fin d → ℤ => fun i => (q : ℝ) * (z i : ℝ))

/-- Coordinates with one common positive denominator q. -/
def DenominatorGrid (d q : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, ∃ z : ℤ, (q : ℝ) * x i = (z : ℝ)}

def expCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (x : Fin d → ℝ) : N.G :=
  N.exp (b.equivFun.symm x)

abbrev BoundedChange {V : Type u} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (b a : Module.Basis (Fin d) ℝ V) (H : ℕ) : Prop :=
  GridsInducedCoordinatesSpec.BoundedChange b a H

/-- The fixed-depth budget in the section's two equivalent size regimes.
The polynomial-in-height exponent may depend on the fixed dimension. -/
def budgetStatement : Prop :=
  (∀ d M C : ℕ, 1 ≤ M →
    (budget d M C : ℝ) ≤
      Real.exp ((1 + (d : ℝ) + Real.log (2 * (M : ℝ))) ^ (6 * C + 4 : ℕ))) ∧
  (∀ d C : ℕ, ∃ A : ℕ, ∀ M : ℕ, 1 ≤ M →
    budget d M C ≤ (2 * M) ^ A) ∧
  (∀ C a b : ℕ, ∃ c : ℕ, ∀ (t : ℝ) (d M : ℕ), 2 ≤ t → 1 ≤ M →
    (d : ℝ) ≤ t ^ a → (M : ℝ) ≤ Real.exp (t ^ b) →
    (budget d M C : ℝ) ≤ Real.exp (t ^ c))

def ambientGridsStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d),
    N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
    ∃ inner outer : ℕ, inner ≤ budget d M C ∧ outer ≤ budget d M C ∧
      HasLogarithmicGrids B.basis X.lattice outer inner ∧
      ∀ g ∈ X.lattice, ChartSpec.logCoords B.basis g ∈ DenominatorGrid d outer

/-- The order of the reference basis is part of the flag. -/
abbrev IsAdaptedFlag {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ N.Algebra) : Prop :=
  GridsInducedCoordinatesSpec.IsAdaptedFlag F b

/-- The given subgroup and the given filtration are retained by reduction.
For input grids with distinct spacings one can first use their product. -/
def adaptedBasisFromGridsStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (F : FilteredLieGroup N k) (Γ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra),
    N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis b M →
    IsAdaptedFlag F b →
    ∀ inner outer : ℕ, inner ≤ M → outer ≤ M →
      HasLogarithmicGrids b Γ outer inner →
    ∃ (Y : FilteredNilmanifold N k) (B : AdaptedIntegralBasis Y d),
      Y.lattice = Γ ∧ (∀ i, Y.layer i = F.layer i) ∧
      (∀ j, basisTail (fun i => B.basis i) j = basisTail (fun i => b i) j) ∧
      BoundedChange b B.basis (budget d M C) ∧
      ChartSpec.RationalBasis B.basis (budget d M C)

/-- Quantitative data in a realized subgroup or quotient. The reference
basis must respect the inherited flag. The integral basis is for the
actual lattice, identified by the maps in the enclosing theorem. -/
def ControlledLattice {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    (X : FilteredNilmanifold N k) (b : Module.Basis (Fin d) ℝ N.Algebra) (H : ℕ) : Prop :=
  IsAdaptedFlag X.toFilteredLieGroup b ∧ ChartSpec.RationalBasis b H ∧
  (∃ inner outer : ℕ, inner ≤ H ∧ outer ≤ H ∧ HasLogarithmicGrids b X.lattice outer inner) ∧
  ∃ B : AdaptedIntegralBasis X d,
    BoundedChange b B.basis H ∧ ChartSpec.RationalBasis B.basis H

/-- The restriction of an ambient lattice to the connected subgroup of a
rational Lie subalgebra, with the intersection filtration. -/
def subgroupGridsStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
    (S : LieSubalgebra ℝ N.Algebra) (e : ℕ) (a : Module.Basis (Fin e) ℝ S),
    N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
    (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M) →
    let H := budget d M C
    ∃ (U : Subgroup N.G),
      (U : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
      IsRationalSubgroup X.lattice U ∧ (∀ i, IsLattice ((X.lattice.subgroupOf U).subgroupOf
        ((X.layer i).subgroupOf U))) ∧
      (∃ inner outer : ℕ, 0 < inner ∧ 0 < outer ∧ inner ≤ H ∧ outer ≤ H ∧
        (∀ x ∈ Grid e inner, N.exp (a.equivFun.symm x : S) ∈ X.lattice) ∧
        ∀ x, N.exp (a.equivFun.symm x : S) ∈ X.lattice → x ∈ DenominatorGrid e outer) ∧
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
        (f : P.G ≃* U) (L : P.Algebra ≃ₗ⁅ℝ⁆ S)
        (b : Module.Basis (Fin e) ℝ P.Algebra),
        Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
        (∀ z, (f (P.exp z) : N.G) = N.exp (L z : S)) ∧
        Y.lattice.map f.toMonoidHom = X.lattice.subgroupOf U ∧
        (∀ i, (Y.layer i).map f.toMonoidHom = (X.layer i).subgroupOf U) ∧
        BoundedChange a (b.map L.toLinearEquiv) H ∧ ControlledLattice Y b H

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
        (∀ i z, z ∈ Y.lieLayer i → J z ∈ X.lieLayer i) ∧
        Y.lattice.map f.toMonoidHom = X.lattice.map π ∧
        (∀ i, (Y.layer i).map f.toMonoidHom = (X.layer i).map π) ∧
        (∀ i j, RationalEntryHeightAtMost (b.repr (L (B.basis i)) j) H) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (b i)) j) H) ∧
        ControlledLattice Y b H

/-- The half-open unit region has the specified Haar and representative
properties, and all its points lie in controlled log and chain balls. -/
def fundamentalBoxStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d),
    N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
    let E := orderedExponential (fun j => B.basis j)
    let H := (budget d M C : ℝ)
    HaarBoxSpec.HaarBoxLaws X.lattice (expCoords B.basis) E ∧
    (∀ g ∈ HaarBoxSpec.unitRegion E,
      ‖ChartSpec.logCoords B.basis g‖ ≤ H ∧ B.chainDistance 1 g ≤ H) ∧
    ∀ x y : X.Quotient, B.quotientDistance x y ≤ H

end

end LocalUniformity.GridsSpec
