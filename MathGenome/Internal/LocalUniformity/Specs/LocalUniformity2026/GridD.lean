import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsInducedCoordinates
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.NewtonGrids
import Mathlib.Data.Nat.Prime.Basic

namespace LocalUniformity.GridDSpec

open NewtonGridSpec

universe u v
noncomputable section

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ}

/-- Bounds for both grids in the ambient Lie algebra, for a specified lattice. -/
def BoundedLogGrids (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Γ : Subgroup N.G) (H : ℝ) : Prop :=
  ∃ outer inner : ℕ, (outer : ℝ) ≤ H ∧ (inner : ℝ) ≤ H ∧
    GridsSpec.HasLogarithmicGrids b Γ outer inner

/-- The two grids for the logarithms of the actual image lattice in a
quotient. The canonical Lie quotient projection gives its log coordinates. -/
def QuotientLogGrids (I : LieIdeal ℝ N.Algebra) {e : ℕ}
    (a : Module.Basis (Fin e) ℝ (N.Algebra ⧸ I)) (Γ : Subgroup N.G) (H : ℝ) : Prop :=
  let L := I.mkQ
  let S := (fun γ => L (N.log γ)) '' (Γ : Set N.G)
  ∃ outer inner : ℕ, 0 < outer ∧ 0 < inner ∧ (outer : ℝ) ≤ H ∧ (inner : ℝ) ≤ H ∧
    (∀ z : Fin e → ℤ, a.equivFun.symm (fun i => (inner : ℝ) * (z i : ℝ)) ∈ S) ∧
    (∀ x ∈ S, ∀ i, ∃ z : ℤ, (outer : ℝ) * a.repr x i = (z : ℝ))

/-- The common coordinate and lattice bounds in Appendix D. The same
ambient and quotient bases are used for both lattices. -/
def ControlledModel (X : FilteredNilmanifold N k) (Λ : Subgroup N.G)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (H : ℝ) : Prop :=
  2 ≤ H ∧ IsLattice Λ ∧ X.lattice ≤ Λ ∧
    ChartSpec.RespectsFiltration b X.toFilteredLieGroup ∧
    (∀ i j l : Fin d, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) H) ∧
    (∃ B : AdaptedIntegralBasis X d,
      (∀ i j, RationalEntryHeightAtMost (b.repr (B.basis i) j) H) ∧
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (b i) j) H) ∧
      B.structureConstantsHeightAtMost H) ∧
    BoundedLogGrids b X.lattice H ∧ BoundedLogGrids b Λ H ∧
    ∀ j : ℕ,
      let I := N.lowerCentral j
      ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (N.Algebra ⧸ I))
        (J : (N.Algebra ⧸ I) →ₗ[ℝ] N.Algebra),
        Function.RightInverse J I.mkQ ∧
        (∀ i l, RationalEntryHeightAtMost (a.repr (I.mkQ (b i)) l) H) ∧
        (∀ i l, RationalEntryHeightAtMost (b.repr (J (a i)) l) H) ∧
        (∀ i l r, RationalEntryHeightAtMost (a.repr ⁅a i, a l⁆ r) H) ∧
        QuotientLogGrids I a X.lattice H ∧ QuotientLogGrids I a Λ H

/-- The horizontal condition on a linear form in logarithmic coordinates. -/
def IsHorizontal (χ : N.Algebra →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y : N.Algebra, χ ⁅x, y⁆ = 0

def characterValue (χ : N.Algebra →ₗ[ℝ] ℝ) (g : N.G) : ℝ :=
  χ (N.log g)

def IntegralOn (χ : N.Algebra →ₗ[ℝ] ℝ) (Γ : Subgroup N.G) : Prop :=
  ∀ γ ∈ Γ, characterValue χ γ ∈ integerLattice

def CharacterHeightAtMost (b : Module.Basis (Fin d) ℝ N.Algebra)
    (χ : N.Algebra →ₗ[ℝ] ℝ) (A : ℝ) : Prop :=
  ∀ i, RationalEntryHeightAtMost (χ (b i)) A

/-- An obstruction witnessed by the indicated character. Both scalar
polynomials are defined on all of ℝ, with integrality on the full grid. -/
def ObstructionFor (X : FilteredNilmanifold N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (g : ℝ → N.G)
    (I : ShortInterval) (A : ℝ) (m : ℕ) (χ : N.Algebra →ₗ[ℝ] ℝ) : Prop :=
  0 < m ∧ 0 < I.length ∧ 1 ≤ A ∧ X.IsAdapted g ∧
    χ ≠ 0 ∧ IsHorizontal χ ∧ IntegralOn χ X.lattice ∧ CharacterHeightAtMost b χ A ∧
    ∃ E P : ℝ → ℝ, HasDegreeAtMost k E ∧ HasDegreeAtMost k P ∧
      NormalizedCoefficientBound k I.v I.length A E ∧
      GridValued integerLattice (m : ℝ) P ∧
      ∀ t, characterValue χ (g t) = E t + P t

def GridObstruction (X : FilteredNilmanifold N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (g : ℝ → N.G)
    (I : ShortInterval) (A : ℝ) (m : ℕ) : Prop :=
  ∃ χ, ObstructionFor X b g I A m χ

def UnitGridObstruction (X : FilteredNilmanifold N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (g : ℝ → N.G)
    (I : ShortInterval) (A : ℝ) : Prop :=
  GridObstruction X b g I A 1

/-- The scalar-grid rigidity threshold depends only on the degree. -/
def gridConstant (k : ℕ) : ℝ := max 16 ((k : ℝ) + 3)

def horizontalAdditiveStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} (χ : N.Algebra →ₗ[ℝ] ℝ),
    IsHorizontal χ → ∀ x y : N.G,
      characterValue χ (x * y) = characterValue χ x + characterValue χ y

def integralOfLeStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} (Γ Λ : Subgroup N.G) (χ : N.Algebra →ₗ[ℝ] ℝ),
    Γ ≤ Λ → IntegralOn χ Λ → IntegralOn χ Γ

def coprimeObstructionsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {g : ℝ → N.G} {I : ShortInterval} {A : ℝ} (m n : ℕ) (χ : N.Algebra →ₗ[ℝ] ℝ), m.Coprime n →
    gridConstant k * A * (m : ℝ) * (n : ℝ) ≤ I.length →
    ObstructionFor X b g I A m χ → ObstructionFor X b g I A n χ →
    ObstructionFor X b g I A 1 χ

def PrimeInBand (T : ℝ) (p : ℕ) : Prop := p.Prime ∧ T ≤ (p : ℝ) ∧ (p : ℝ) < 2 * T

def uniqueBadPrimeStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {g : ℝ → N.G} {I : ShortInterval} {A : ℝ} (T : ℝ) (χ : N.Algebra →ₗ[ℝ] ℝ), 0 < T →
    gridConstant k * A * (2 * T) ^ 2 ≤ I.length → ¬ UnitGridObstruction X b g I A →
    ∀ p q, PrimeInBand T p → PrimeInBand T q →
      ObstructionFor X b g I A p χ → ObstructionFor X b g I A q χ → p = q

def badPairsMeetStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {g : ℝ → N.G} {I : ShortInterval} {A : ℝ} (T : ℝ) (χ : N.Algebra →ₗ[ℝ] ℝ), 0 < T →
    gridConstant k * A * (2 * T) ^ 4 ≤ I.length → ¬ UnitGridObstruction X b g I A →
    ∀ p q, PrimeInBand T p → PrimeInBand T q → p ≠ q →
      ObstructionFor X b g I A (p * q) χ →
      ∀ r s, PrimeInBand T r → PrimeInBand T s → r ≠ s →
        ObstructionFor X b g I A (r * s) χ →
        r = p ∨ r = q ∨ s = p ∨ s = q

def characterCountStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra) (A : ℝ),
    1 ≤ A →
    let S : Set (N.Algebra →ₗ[ℝ] ℝ) := {χ | CharacterHeightAtMost b χ A}
    S.Finite ∧ (S.ncard : ℝ) ≤ (2 * A) ^ (4 * d)

def dilatedObstructionStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {g : ℝ → N.G} {I : ShortInterval} {A : ℝ} (p : ℕ) (χ : N.Algebra →ₗ[ℝ] ℝ), 0 < p → X.IsAdapted g →
    ObstructionFor X b (FilteredNilmanifold.dilate (p : ℝ) g) (I.divide p) A 1 χ →
    ObstructionFor X b g I A p χ

def boundedLogGridsType.{a,b} := type_of% @BoundedLogGrids.{a,b}
def quotientLogGridsType.{a,b} := type_of% @QuotientLogGrids.{a,b}
def controlledModelType.{a,b} := type_of% @ControlledModel.{a,b}
def isHorizontalType.{a,b} := type_of% @IsHorizontal.{a,b}
def characterValueType.{a,b} := type_of% @characterValue.{a,b}
def integralOnType.{a,b} := type_of% @IntegralOn.{a,b}
def characterHeightAtMostType.{a,b} := type_of% @CharacterHeightAtMost.{a,b}
def obstructionForType.{a,b} := type_of% @ObstructionFor.{a,b}
def gridObstructionType.{a,b} := type_of% @GridObstruction.{a,b}
def unitGridObstructionType.{a,b} := type_of% @UnitGridObstruction.{a,b}
def gridConstantType := type_of% @gridConstant
def primeInBandType := type_of% @PrimeInBand

end

end LocalUniformity.GridDSpec
