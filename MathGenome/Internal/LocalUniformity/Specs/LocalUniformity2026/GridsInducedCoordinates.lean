import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsCore
import Mathlib.LinearAlgebra.Matrix.Basis

open scoped BigOperators Manifold ContDiff Matrix

namespace LocalUniformity.GridsInducedCoordinatesSpec

open GridsSpec

universe u v

noncomputable section

set_option linter.unusedVariables false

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

def BoundedChange {V : Type u} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (b a : Module.Basis (Fin d) ℝ V) (H : ℕ) : Prop :=
  (∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) H) ∧
  (∀ i j, RationalEntryHeightAtMost (a.repr (b i) j) H)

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
def IsAdaptedFlag {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ N.Algebra) : Prop :=
  (∀ j (x y : N.Algebra), y ∈ basisTail (fun i => b i) j →
    ⁅x, y⁆ ∈ basisTail (fun i => b i) (j + 1)) ∧
  ∀ n, ∃ j ≤ d, F.lieLayer n = (basisTail (fun i => b i) j : Set N.Algebra)

/-- The given subgroup and the given filtration are retained by reduction.
For input grids with distinct spacings one can first use their product. -/
def adaptedBasisFromGridsStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (F : FilteredLieGroup N k) (Γ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra),
    N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis b M →
    IsAdaptedFlag F b →
    ∀ inner outer : ℕ, inner ≤ M → outer ≤ M → HasLogarithmicGrids b Γ outer inner →
    ∃ (Y : FilteredNilmanifold N k) (B : AdaptedIntegralBasis Y d),
      Y.lattice = Γ ∧ (∀ i, Y.layer i = F.layer i) ∧
      (∀ j, basisTail (fun i => B.basis i) j = basisTail (fun i => b i) j) ∧
      BoundedChange b B.basis (budget d M C) ∧
      ChartSpec.RationalBasis B.basis (budget d M C)

def inputHeight_le_budgetStatement : Prop :=
  ∀ {d M C : ℕ} (hM : 1 ≤ M),
    M ≤ budget d M C

def ambientGridsFromChartStatement.{a,b} : Prop :=
  ambientGridsStatement.{a,b}

def map_innerGridStatement : Prop :=
  ∀ {d e q m : ℕ} (hq : 0 < q)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (z : Fin e → Fin d → ℤ)
    (hL : ∀ x i, (q : ℝ) * L x i = ∑ j, (z i j : ℝ) * x j),
    Grid d (q * m) ⊆ L ⁻¹' Grid e m

def map_outerGridStatement : Prop :=
  ∀ {d e q m : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (z : Fin e → Fin d → ℤ)
    (hL : ∀ x i, (q : ℝ) * L x i = ∑ j, (z i j : ℝ) * x j),
    DenominatorGrid d m ⊆ L ⁻¹' DenominatorGrid e (q * m)

def bounded_coordinate_leftInverseStatement : Prop :=
  ∀ {d e M : ℕ}
    (L : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L) (hM : 1 ≤ M)
    (h : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M),
    ∃ J : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ), Function.LeftInverse J L ∧
      ∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) (RationalOpsSpec.inverseBound e M : ℕ)

def rational_quotient_matricesStatement : Prop :=
  ∀ {d e M : ℕ} (A : Matrix (Fin d) (Fin e) ℚ)
    (hM : 1 ≤ M) (hA : RationalOpsSpec.MatrixBounded M A),
    ∃ (r : ℕ) (Q : Matrix (Fin r) (Fin d) ℚ) (J : Matrix (Fin d) (Fin r) ℚ),
      r ≤ d ∧
      Function.RightInverse (J.map (Rat.castHom ℝ)).mulVecLin
        (Q.map (Rat.castHom ℝ)).mulVecLin ∧
      LinearMap.ker (Q.map (Rat.castHom ℝ)).mulVecLin =
        LinearMap.range (A.map (Rat.castHom ℝ)).mulVecLin ∧
      let P := RationalOpsSpec.projectionBound e M (RationalOpsSpec.inverseBound e M)
      RationalOpsSpec.MatrixBounded (RationalOpsSpec.sumBound d
        (P * RationalOpsSpec.inverseBound r P)) Q ∧ RationalOpsSpec.MatrixBounded P J

def restrict_coordinateGridsStatement : Prop :=
  ∀ {d e M inner outer : ℕ}
    (L : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (J : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ))
    (hJL : Function.LeftInverse J L) (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M)
    (hJ : ∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) M)
    (A : Set (Fin d → ℝ)) (hi : 0 < inner) (ho : 0 < outer)
    (hinner : Grid d inner ⊆ A) (houter : A ⊆ DenominatorGrid d outer),
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ M ^ (d * e) * inner ∧ r ≤ M ^ (d * e) * outer ∧
      Grid e q ⊆ L ⁻¹' A ∧ L ⁻¹' A ⊆ DenominatorGrid e r

def project_coordinateGridsStatement : Prop :=
  ∀ {d e M inner outer : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (J : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hJL : Function.RightInverse J L) (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M)
    (hJ : ∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) M)
    (A : Set (Fin d → ℝ)) (hi : 0 < inner) (ho : 0 < outer)
    (hinner : Grid d inner ⊆ A) (houter : A ⊆ DenominatorGrid d outer),
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ M ^ (d * e) * inner ∧ r ≤ M ^ (d * e) * outer ∧
      Grid e q ⊆ L '' A ∧ L '' A ⊆ DenominatorGrid e r

def discrete_of_outerGridStatement : Prop :=
  ∀ {G : Type v} [TopologicalSpace G] {d q : ℕ}
    (hq : 0 < q) (coords : G → Fin d → ℝ) (hc : Continuous coords)
    (hi : Function.Injective coords) (A : Set G)
    (hA : ∀ g ∈ A, coords g ∈ DenominatorGrid d q),
    DiscreteTopology A

def compact_quotient_of_surjectiveStatement : Prop :=
  ∀ {G : Type u} {P : Type v} [Group G] [Group P]
    [TopologicalSpace G] [TopologicalSpace P] (f : G →* P) (hf : Continuous f)
    (hs : Function.Surjective f) (Γ : Subgroup G) (Λ : Subgroup P)
    (hΓ : CompactSpace (G ⧸ Γ)) (hΛ : Γ ≤ Λ.comap f),
    CompactSpace (P ⧸ Λ)

def compact_projectedLayerStatement : Prop :=
  ∀ {G : Type u} {P : Type v} [Group G] [Group P]
    [TopologicalSpace G] [TopologicalSpace P] (f : G →* P) (hf : Continuous f)
    (Γ H : Subgroup G) (h : IsLattice (Γ.subgroupOf H)),
    CompactSpace ((H.map f) ⧸ (Γ.map f).subgroupOf (H.map f))

def bch_tail_correctionStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d k s : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (j : ℕ) (x y : N.Algebra) (hy : y ∈ basisTail (fun i => b i) j),
    BchPolynomialSpec.lawValue s x y - (x + y) ∈ basisTail (fun i => b i) (j + 1)

def mem_tail_iffStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (j : ℕ) (x : N.Algebra),
    x ∈ basisTail (fun i => b i) j ↔ ∀ i : Fin d, (i : ℕ) < j → b.repr x i = 0

def reduce_grid_tailStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d k s q : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (hq : 0 < q) (Γ : Subgroup N.G)
    (hinner : Grid d q ⊆ expCoords b ⁻¹' (Γ : Set N.G)) (j : ℕ) (g : N.G),
    ∃ a ∈ Γ, (∀ i : Fin d, (i : ℕ) < j →
        ChartSpec.logCoords b (g * a) i = ChartSpec.logCoords b g i) ∧
      (∀ i : Fin d, j ≤ (i : ℕ) → ChartSpec.logCoords b (g * a) i ∈ Set.Ico 0 (q : ℝ))

def compact_tailQuotientStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d k s q j : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (hq : 0 < q) (Γ H : Subgroup N.G)
    (hinner : Grid d q ⊆ expCoords b ⁻¹' (Γ : Set N.G))
    (hH : ∀ g : N.G, g ∈ H ↔ ∀ i : Fin d, (i : ℕ) < j → ChartSpec.logCoords b g i = 0),
    CompactSpace (H ⧸ Γ.subgroupOf H)

def tail_coordinate_generatorStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d k s inner outer : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (hgrids : HasLogarithmicGrids b Γ outer inner) (j : Fin d),
    ∃ (m : ℕ) (g : N.G), 0 < m ∧ m ≤ outer * inner ∧ g ∈ Γ ∧
      (∀ i < j, ChartSpec.logCoords b g i = 0) ∧
      (outer : ℝ) * ChartSpec.logCoords b g j = m ∧
      ∀ h ∈ Γ, (∀ i < j, ChartSpec.logCoords b h i = 0) →
        ∃ n : ℤ, ChartSpec.logCoords b h j = n * ChartSpec.logCoords b g j

def bounded_tail_generatorsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d k s inner outer : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (hgrids : HasLogarithmicGrids b Γ outer inner),
    ∃ v : Fin d → N.Algebra,
      (∀ j, N.exp (v j) ∈ Γ) ∧
      (∀ j i, i < j → b.repr (v j) i = 0) ∧
      (∀ j, 0 < b.repr (v j) j) ∧
      (∀ j i, RationalEntryHeightAtMost (b.repr (v j) i) (inner * outer ^ 2 : ℕ)) ∧
      ∀ j g, g ∈ Γ → (∀ i < j, ChartSpec.logCoords b g i = 0) →
        ∃ n : ℤ, ChartSpec.logCoords b g j = n * b.repr (v j) j

def integral_of_tail_generatorsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d k s : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (v : Fin d → N.Algebra) (hv : ∀ j, N.exp (v j) ∈ Γ)
    (ht : ∀ j i, i < j → b.repr (v j) i = 0)
    (hgen : ∀ j g, g ∈ Γ → (∀ i < j, ChartSpec.logCoords b g i = 0) →
      ∃ n : ℤ, ChartSpec.logCoords b g j = n * b.repr (v j) j),
    Set.range (fun z : Fin d → ℤ => orderedExponential v (fun i => (z i : ℝ))) =
      (Γ : Set N.G)

def exponential_subgroupStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {s d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (S : LieSubalgebra ℝ N.Algebra),
    ∃ U : Subgroup N.G, (U : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
      IsClosed (U : Set N.G) ∧ IsConnected (U : Set N.G)

def exponential_ideal_quotientStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d s : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (I : LieIdeal ℝ N.Algebra),
    letI : TopologicalSpace (N.Algebra ⧸ I) :=
      inferInstanceAs (TopologicalSpace (N.Algebra ⧸ I.toSubmodule))
    ∃ (U : Subgroup N.G), U.Normal ∧ (U : Set N.G) = N.exp '' (I : Set N.Algebra) ∧
      ∃ e : (N.G ⧸ U) ≃ₜ (N.Algebra ⧸ I),
        ∀ g : N.G, e (QuotientGroup.mk g) = I.mkQ (N.log g)

def lattice_image_in_quotient_coordinatesStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}}
    {d e k M inner outer : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (X : FilteredNilmanifold N k)
    (hexp : Function.Bijective N.exp) (hM : 1 ≤ M)
    (hgrid : HasLogarithmicGrids b X.lattice outer inner)
    (U : Subgroup N.G) [U.Normal] (coords : N.G ⧸ U → Fin e → ℝ)
    (hcont : Continuous coords) (hinj : Function.Injective coords)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (J : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hJL : Function.RightInverse J L)
    (hL : ∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M)
    (hJ : ∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) M)
    (he : ∀ x, coords (QuotientGroup.mk (expCoords b x)) = L x),
    let π := QuotientGroup.mk' U
    IsLattice (X.lattice.map π) ∧
      (∀ i, IsLattice ((X.lattice.map π).subgroupOf ((X.layer i).map π))) ∧
      ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ M ^ (d * e) * inner ∧ r ≤ M ^ (d * e) * outer ∧
        Grid e q ⊆ coords '' (X.lattice.map π : Set (N.G ⧸ U)) ∧
        coords '' (X.lattice.map π : Set (N.G ⧸ U)) ⊆ DenominatorGrid e r

def quotient_lattice_from_gridsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}}
    {d e k s M inner outer : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (X : FilteredNilmanifold N k)
    (hs : N.lowerCentral (s + 1) = ⊥) (hexp : Function.Bijective N.exp) (hM : 1 ≤ M)
    (hgrid : HasLogarithmicGrids b X.lattice outer inner)
    (I : LieIdeal ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ I)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) M),
    ∃ (U : Subgroup N.G) (_ : U.Normal),
      (U : Set N.G) = N.exp '' (I : Set N.Algebra) ∧
      let π := QuotientGroup.mk' U
      IsLattice (X.lattice.map π) ∧
        (∀ i, IsLattice ((X.lattice.map π).subgroupOf ((X.layer i).map π)))

def subgroup_grids_in_given_basisStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d e s M inner outer : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (S : LieSubalgebra ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ S)
    (hM : 1 ≤ M) (hgrid : HasLogarithmicGrids b Γ outer inner)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) M),
    ∃ U : Subgroup N.G, (U : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
      IsClosed (U : Set N.G) ∧ IsConnected (U : Set N.G) ∧ DiscreteTopology (Γ.subgroupOf U) ∧
      let H := max M (RationalOpsSpec.inverseBound e M)
      ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ H ^ (d * e) * inner ∧ r ≤ H ^ (d * e) * outer ∧
        (∀ x ∈ Grid e q, N.exp (a.equivFun.symm x : S) ∈ Γ) ∧
        ∀ x, N.exp (a.equivFun.symm x : S) ∈ Γ → x ∈ DenominatorGrid e r

def filteredLatticeOfGridsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d k s inner outer : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    (hflag : IsAdaptedFlag F b) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : Function.Bijective N.exp) (Γ : Subgroup N.G)
    (hgrids : HasLogarithmicGrids b Γ outer inner),
    ∃ Y : FilteredNilmanifold N k, Y.lattice = Γ ∧ Y.toFilteredLieGroup = F

def boundedInverseBasisStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    (b a : Module.Basis (Fin d) ℝ N.Algebra) (hM : 1 ≤ M)
    (h : ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) M),
    ∀ i j, RationalEntryHeightAtMost (a.repr (b i) j) (RationalOpsSpec.inverseBound d M : ℕ)

def iteratedBudget_compStatement : Prop :=
  ∀ {d M C D : ℕ} (hM : 1 ≤ M),
    budget d (budget d M C) D ≤ budget d M (C + D + 1)

def adaptedBasisFromGridsFromChartStatement.{a,b} : Prop :=
  adaptedBasisFromGridsStatement.{a,b}

def realizeExponentialSubgroupStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) (S : LieSubalgebra ℝ N.Algebra)
    (U : Subgroup N.G) (hU : (U : Set N.G) = N.exp '' (S : Set N.Algebra)),
    ∃ (P : NilpotentLieGroup.{u,v}) (f : P.G ≃* U) (L : P.Algebra ≃ₗ⁅ℝ⁆ S),
      Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      ∀ z, (f (P.exp z) : N.G) = N.exp (L z : S)

def realizeExponentialQuotientStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) (I : LieIdeal ℝ N.Algebra)
    (U : Subgroup N.G) [U.Normal] (hU : (U : Set N.G) = N.exp '' (I : Set N.Algebra)),
    ∃ (P : NilpotentLieGroup.{u,v}) (f : P.G ≃* (N.G ⧸ U))
      (L : (N.Algebra ⧸ I) ≃ₗ⁅ℝ⁆ P.Algebra),
      Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      ∀ z, f (P.exp (L (I.mkQ z))) = QuotientGroup.mk (N.exp z)

def orderedBasisOfSurjectiveStatement : Prop :=
  ∀ {K A : Type*} [Field K] [AddCommGroup A] [Module K A] {d : ℕ} (v : Fin d → A)
    (hv : Submodule.span K (Set.range v) = ⊤),
    ∃ (r : ℕ) (p : Fin r ↪o Fin d) (b : Module.Basis (Fin r) K A),
      r ≤ d ∧ (∀ i, b i = v (p i)) ∧
      ∀ j : ℕ, Submodule.span K (b '' {i | j ≤ (p i).val}) =
        Submodule.span K (v '' {i | j ≤ i.val})

def quotientBasisWithSectionStatement : Prop :=
  ∀ {N P : NilpotentLieGroup.{u,v}} {d : ℕ}
    (a : Module.Basis (Fin d) ℝ N.Algebra) (L : N.Algebra →ₗ[ℝ] P.Algebra)
    (hL : Function.Surjective L),
    ∃ (r : ℕ) (p : Fin r ↪o Fin d) (b : Module.Basis (Fin r) ℝ P.Algebra)
      (J : P.Algebra →ₗ[ℝ] N.Algebra),
      r ≤ d ∧ Function.RightInverse J L ∧ (∀ i, J (b i) = a (p i)) ∧
      (∀ i, b i = L (a (p i))) ∧
      ∀ j, ∃ l ≤ r,
        (basisTail (fun i => a i) j).map L = basisTail (fun i => b i) l ∧
        ∀ x ∈ basisTail (fun i => b i) l, J x ∈ basisTail (fun i => a i) j

def subgroupBasisWithPivotTailsStatement : Prop :=
  ∀ {N P : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (a : Module.Basis (Fin d) ℝ N.Algebra)
    (a₀ : Module.Basis (Fin e) ℝ P.Algebra) (L : P.Algebra →ₗ[ℝ] N.Algebra)
    (hL : Function.Injective L),
    ∃ (p : Fin e ↪o Fin d) (b : Module.Basis (Fin e) ℝ P.Algebra),
      (∀ x i, b.repr x i = a.repr (L x) (p i)) ∧
      ∀ j, ∃ l ≤ e,
        (∀ i : Fin e, l ≤ i.val ↔ j ≤ (p i).val) ∧
        (basisTail (fun i => a i) j).comap L = basisTail (fun i => b i) l

def subgroupBasisByCoordinatesStatement : Prop :=
  ∀ {N P : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (a : Module.Basis (Fin d) ℝ N.Algebra)
    (a₀ : Module.Basis (Fin e) ℝ P.Algebra) (L : P.Algebra →ₗ[ℝ] N.Algebra)
    (hL : Function.Injective L),
    ∃ (p : Fin e ↪o Fin d) (b : Module.Basis (Fin e) ℝ P.Algebra),
      (∀ x i, b.repr x i = a.repr (L x) (p i)) ∧
      ∀ j, ∃ l ≤ e,
        (basisTail (fun i => a i) j).comap L = basisTail (fun i => b i) l

/-- Transfer the grids to the preimage lattice under an inclusion commuting
with exponential coordinates. For the realized subgroup this is the ambient
lattice intersected with that subgroup. -/
def logarithmicGrids_comapStatement.{a,b} : Prop :=
  ∀ {N P : NilpotentLieGroup.{a,b}} {d e M inner outer : ℕ}
    (a : Module.Basis (Fin d) ℝ N.Algebra) (b : Module.Basis (Fin e) ℝ P.Algebra)
    (Γ : Subgroup N.G) (f : P.G →* N.G)
    (L : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (J : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)),
    Function.LeftInverse J L → 1 ≤ M → e ≤ d → inner ≤ M → outer ≤ M →
    (∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M) →
    (∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) M) →
    (∀ x, f (expCoords b x) = expCoords a (L x)) →
    HasLogarithmicGrids a Γ outer inner →
    ∃ q r : ℕ, q ≤ budget d M 1 ∧ r ≤ budget d M 1 ∧
      HasLogarithmicGrids b (Γ.comap f) r q

/-- Transfer the grids to the actual image lattice under a projection
commuting with exponential coordinates. -/
def logarithmicGrids_mapStatement.{a,b} : Prop :=
  ∀ {N P : NilpotentLieGroup.{a,b}} {d e M inner outer : ℕ}
    (a : Module.Basis (Fin d) ℝ N.Algebra) (b : Module.Basis (Fin e) ℝ P.Algebra)
    (Γ : Subgroup N.G) (f : N.G →* P.G)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (J : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
    Function.RightInverse J L → 1 ≤ M → e ≤ d → inner ≤ M → outer ≤ M →
    (∀ i j, RationalEntryHeightAtMost (L (Pi.single j 1) i) M) →
    (∀ i j, RationalEntryHeightAtMost (J (Pi.single j 1) i) M) →
    (∀ x, f (expCoords a x) = expCoords b (L x)) →
    HasLogarithmicGrids a Γ outer inner →
    ∃ q r : ℕ, q ≤ budget d M 1 ∧ r ≤ budget d M 1 ∧
      HasLogarithmicGrids b (Γ.map f) r q

/-- A basis of the subalgebra obtained by restricting ambient coordinate
functionals, with explicit bounds for the inclusion and both basis changes. -/
def controlledSubgroupBasisStatement.{a,b} : Prop :=
  ∀ {N P : NilpotentLieGroup.{a,b}} {d e k M : ℕ}
    {F : FilteredLieGroup N k} (a : Module.Basis (Fin d) ℝ N.Algebra)
    (a₀ : Module.Basis (Fin e) ℝ P.Algebra) (L : P.Algebra →ₗ⁅ℝ⁆ N.Algebra),
    Function.Injective L → 1 ≤ M → IsAdaptedFlag F a → ChartSpec.RationalBasis a M →
    (∀ i j, RationalEntryHeightAtMost (a.repr (L (a₀ i)) j) M) →
    ∃ (p : Fin e ↪o Fin d) (b : Module.Basis (Fin e) ℝ P.Algebra)
      (J : N.Algebra →ₗ[ℝ] P.Algebra),
      let H := budget d M 16
      e ≤ d ∧
      (∀ x i, b.repr x i = a.repr (L x) (p i)) ∧
      Function.LeftInverse J L ∧
      (∀ i j, RationalEntryHeightAtMost (a.repr (L (b i)) j) H) ∧
      (∀ i j, RationalEntryHeightAtMost (b.repr (J (a i)) j) H) ∧
      BoundedChange a₀ b H ∧ ChartSpec.RationalBasis b H ∧
      (∀ j (x y : P.Algebra), y ∈ basisTail (fun i => b i) j →
        ⁅x, y⁆ ∈ basisTail (fun i => b i) (j + 1)) ∧
      ∀ j, ∃ l ≤ e, (basisTail (fun i => a i) j).comap L.toLinearMap =
        basisTail (fun i => b i) l

/-- An ordered basis for the quotient by the image of a bounded rational
matrix, with a bounded section that lifts every ambient tail. -/
def controlledQuotientBasisStatement.{a,b} : Prop :=
  ∀ {N P : NilpotentLieGroup.{a,b}} {d e k M : ℕ}
    {F : FilteredLieGroup N k} (a : Module.Basis (Fin d) ℝ N.Algebra)
    (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra) (A : Matrix (Fin d) (Fin e) ℚ),
    Function.Surjective L → 1 ≤ M → e ≤ d →
    IsAdaptedFlag F a → ChartSpec.RationalBasis a M →
    RationalOpsSpec.MatrixBounded M A →
    (∀ x, L (a.equivFun.symm x) = 0 ↔
      x ∈ LinearMap.range (A.map (Rat.castHom ℝ)).mulVecLin) →
    ∃ (r : ℕ) (p : Fin r ↪o Fin d) (b : Module.Basis (Fin r) ℝ P.Algebra)
      (J : P.Algebra →ₗ[ℝ] N.Algebra),
      let H := budget d M 22
      r ≤ d ∧ Function.RightInverse J L ∧ (∀ i, J (b i) = a (p i)) ∧
      (∀ i, b i = L (a (p i))) ∧
      (∀ i j, RationalEntryHeightAtMost (b.repr (L (a i)) j) H) ∧
      (∀ i j, RationalEntryHeightAtMost (a.repr (J (b i)) j) H) ∧
      ChartSpec.RationalBasis b H ∧
      (∀ j (x y : P.Algebra), y ∈ basisTail (fun i => b i) j →
        ⁅x, y⁆ ∈ basisTail (fun i => b i) (j + 1)) ∧
      ∀ j, ∃ l ≤ r,
        (basisTail (fun i => a i) j).map L.toLinearMap = basisTail (fun i => b i) l ∧
        ∀ x ∈ basisTail (fun i => b i) l, J x ∈ basisTail (fun i => a i) j

end

end LocalUniformity.GridsInducedCoordinatesSpec
