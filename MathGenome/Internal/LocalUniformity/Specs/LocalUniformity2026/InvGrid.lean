import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvBCH
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize

open scoped Manifold ContDiff

namespace LocalUniformity.InvGridSpec

open GridsSpec InvSizeSpec

universe u v w x

noncomputable section

/-- A filtration is rational in a reference basis if each logarithmic layer
has a rational basis whose ambient entries have the indicated height. -/
def RationalFiltration {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (F : FilteredLieGroup N k) (H : ℝ) : Prop :=
  ∀ i ≤ k, ∃ (m : ℕ) (a : Fin m → N.Algebra),
    LinearIndependent ℝ a ∧
    (Submodule.span ℝ (Set.range a) : Set N.Algebra) = F.lieLayer i ∧
    ∀ j l, RationalEntryHeightAtMost (b.repr (a j) l) H

/-- Target lattices come with controlled adapted integral coordinates.
The linear map on exponential coordinates is a Lie algebra homomorphism. -/
structure LatticeTarget {N : NilpotentLieGroup.{u,v}} (k : ℕ) where
  group : NilpotentLieGroup.{w,x}
  dim : ℕ
  space : FilteredNilmanifold group k
  basis : AdaptedIntegralBasis space dim
  map : N.Algebra →ₗ⁅ℝ⁆ group.Algebra

def TargetBound {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (s : ℕ)
    (A : ℝ) (C : ℕ) (T : LatticeTarget.{u,v,w,x} (N := N) k) : Prop :=
  T.group.lowerCentral (s + 1) = ⊥ ∧
  ControlledCount A C T.dim ∧ T.basis.structureConstantsHeightAtMost (Q A C) ∧
  ∀ i j, RationalEntryHeightAtMost (T.basis.basis.repr (T.map (b i)) j) (Q A C)

/-- A single positive period works for the BCH law and the specified family of maps.
Each positive multiple yields exactly the prescribed exponential grid as a subgroup. -/
def divisibilityStatement : Prop :=
  ∀ s k C : ℕ, ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
  ∀ (N : NilpotentLieGroup.{u,v}) (d n : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra)
    (T : Fin n → LatticeTarget.{u,v,w,x} (N := N) k),
    N.lowerCentral (s + 1) = ⊥ →
    ControlledCount A C d → ControlledCount A C n →
    (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) (Q A C)) →
    (∀ t, TargetBound b s A C (T t)) →
    ∃ q₀ : ℕ, 0 < q₀ ∧ (q₀ : ℝ) ≤ Q A D ∧
      ∀ q : ℕ, 0 < q → q₀ ∣ q →
        ∃ Γ : Subgroup N.G, (Γ : Set N.G) = expCoords b '' Grid d q ∧
          ∀ t z, z ∈ Grid d q →
            (T t).group.exp ((T t).map (b.equivFun.symm z)) ∈ (T t).space.lattice

/-- Any controlled positive spacing for which the exponential grid is a subgroup
gives a lattice with controlled integral coordinates for the given filtration. -/
def adaptedGridStatement : Prop :=
  ∀ s k C : ℕ, ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
  ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (F : FilteredLieGroup N k)
    (q : ℕ) (Γ : Subgroup N.G),
    N.lowerCentral (s + 1) = ⊥ →
    ControlledCount A C d → 0 < q → (q : ℝ) ≤ Q A C →
    (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) (Q A C)) →
    RationalFiltration b F (Q A C) →
    (Γ : Set N.G) = expCoords b '' Grid d q →
    ∃ (Y : FilteredNilmanifold N k) (B : AdaptedIntegralBasis Y d),
      Y.lattice = Γ ∧ (∀ i, Y.layer i = F.layer i) ∧
      B.structureConstantsHeightAtMost (Q A D) ∧
      (∀ i j, RationalEntryHeightAtMost (b.repr (B.basis i) j) (Q A D)) ∧
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (b i) j) (Q A D))

/-- The lattice is built in the original coordinates, which need not be adapted.
The integral basis is adapted to the original filtration, and both changes of
basis have controlled height. -/
def latticeStatement : Prop :=
  ∀ s k C : ℕ, ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
  ∀ (N : NilpotentLieGroup.{u,v}) (d n : ℕ)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (F : FilteredLieGroup N k)
    (T : Fin n → LatticeTarget.{u,v,w,x} (N := N) k),
    N.lowerCentral (s + 1) = ⊥ →
    ControlledCount A C d → ControlledCount A C n →
    (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) (Q A C)) →
    RationalFiltration b F (Q A C) →
    (∀ t, TargetBound b s A C (T t)) →
    ∃ (q : ℕ) (Y : FilteredNilmanifold N k) (B : AdaptedIntegralBasis Y d),
      0 < q ∧ (q : ℝ) ≤ Q A D ∧
      (Y.lattice : Set N.G) = expCoords b '' Grid d q ∧
      (∀ i, Y.layer i = F.layer i) ∧ B.structureConstantsHeightAtMost (Q A D) ∧
      (∀ i j, RationalEntryHeightAtMost (b.repr (B.basis i) j) (Q A D)) ∧
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (b i) j) (Q A D)) ∧
      ∀ t z, z ∈ Grid d q →
        (T t).group.exp ((T t).map (b.equivFun.symm z)) ∈ (T t).space.lattice

/-- Uniform polynomial data and first derivative estimates on the input box. -/
def ControlledCoordinateMap {ι : Type} [Fintype ι] {d : ℕ}
    (A : ℝ) (C D degree : ℕ) (f : (ι → ℝ) → Fin d → ℝ) : Prop :=
  ∃ p : Fin d → MvPolynomial ι ℚ,
    (∀ j, (p j).totalDegree ≤ degree) ∧
    (∀ j a, (InvSizeSpec.rationalHeight ((p j).coeff a) : ℝ) ≤ Q A D) ∧
    (∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A D ∧
      ∀ j a, ∃ z : ℤ, (p j).coeff a = (z : ℚ) / q) ∧
    (∀ x j, f x j = ChartSpec.eval (p j) x) ∧
    ∀ x, ‖x‖ ≤ Q A C →
      ‖f x‖ ≤ Q A D ∧ ∃ L : (ι → ℝ) →L[ℝ] (Fin d → ℝ),
        HasFDerivAt f L x ∧ ‖L‖ ≤ Q A D

/-- The bounded-box version of the coordinate estimates in the inverse size convention. -/
def coordinateLawsStatement : Prop :=
  ∀ s k C : ℕ, ∃ D mulDegree adjDegree invDegree changeDegree : ℕ, ∀ A : ℝ, 2 ≤ A →
  ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (b : Module.Basis (Fin d) ℝ N.Algebra),
    N.lowerCentral (s + 1) = ⊥ → ControlledCount A C d →
    (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) (Q A C)) →
    (let X := fun (x : Fin 2 × Fin d → ℝ) => ChartSpec.fromCoords b (fun i => x (0,i))
     let Y := fun (x : Fin 2 × Fin d → ℝ) => ChartSpec.fromCoords b (fun i => x (1,i))
     ControlledCoordinateMap A C D mulDegree
       (fun x => ChartSpec.logCoords b (N.exp (X x) * N.exp (Y x))) ∧
     ControlledCoordinateMap A C D adjDegree
       (fun x j => b.repr (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model)
         (fun g : N.G => N.exp (X x) * g * (N.exp (X x))⁻¹) 1 (Y x)) j)) ∧
    ControlledCoordinateMap A C D invDegree
      (fun x => ChartSpec.logCoords b (N.exp (ChartSpec.fromCoords b x))⁻¹) ∧
    ∀ F : FilteredLieGroup N k, ChartSpec.RespectsFiltration b F →
      let f := fun x => ChartSpec.logCoords b (orderedExponential (fun i => b i) x)
      ∃ g : (Fin d → ℝ) → Fin d → ℝ,
        Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        ControlledCoordinateMap A C D changeDegree f ∧
        ControlledCoordinateMap A C D changeDegree g

/-- The denominator estimate uses the outer grid and works for a rational
linear map of any rank, with no bound on integer numerators. -/
def projectedGapStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
  ∀ (d e q : ℕ) (P : Matrix (Fin e) (Fin d) ℚ),
    ControlledCount A C d → ControlledCount A C e →
    0 < q → (q : ℝ) ≤ Q A C →
    (∀ i j, (InvSizeSpec.rationalHeight (P i j) : ℝ) ≤ Q A C) →
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ Q A D ∧
      ∀ z ∈ DenominatorGrid d q,
        let y := (P.map (fun a : ℚ => (a : ℝ))).mulVecLin z
        y ∈ DenominatorGrid e r ∧ (y ≠ 0 → precision A D ≤ ‖y‖)

/-- In logarithmic coordinates, both the lattice itself and all controlled
rational linear projections have a common denominator and a gap at zero. -/
def latticeGapStatement : Prop :=
  ∀ s k C : ℕ, ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
  ∀ (N : NilpotentLieGroup.{u,v}) (d e : ℕ) (Y : FilteredNilmanifold N k)
    (B : AdaptedIntegralBasis Y d) (P : Matrix (Fin e) (Fin d) ℚ),
    N.lowerCentral (s + 1) = ⊥ →
    ControlledCount A C d → ControlledCount A C e →
    B.structureConstantsHeightAtMost (Q A C) →
    (∀ i j, (InvSizeSpec.rationalHeight (P i j) : ℝ) ≤ Q A C) →
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ Q A D ∧
      ∀ g ∈ Y.lattice,
        let z := ChartSpec.logCoords B.basis g
        let y := (P.map (fun a : ℚ => (a : ℝ))).mulVecLin z
        z ∈ DenominatorGrid d r ∧ (z ≠ 0 → precision A D ≤ ‖z‖) ∧
        y ∈ DenominatorGrid e r ∧ (y ≠ 0 → precision A D ≤ ‖y‖)

end

end LocalUniformity.InvGridSpec
