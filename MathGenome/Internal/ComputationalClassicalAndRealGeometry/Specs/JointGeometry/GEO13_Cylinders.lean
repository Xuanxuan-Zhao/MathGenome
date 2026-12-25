import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic

namespace Specs.JointGeometry.GEO13_Cylinders

universe u

/-- The underlying set of a cell, together with the number of band steps
in its construction. The decomposition certifies its recursive construction. -/
structure Cell (F : Type u) (n : ℕ) where
  carrier : Set (Fin n → F)
  dimension : ℕ

/-- The unique zero-dimensional cell. -/
def pointCell (F : Type u) : Cell F 0 where
  carrier := Set.univ
  dimension := 0

/-- The ordered continuous functions cutting the stack above a base cell.
The domain has the subspace topology from the product order topology. -/
structure Stack {F : Type u} [LinearOrder F] {n : ℕ} (base : Cell F n) where
  count : ℕ
  cut : Fin count → base.carrier → F
  continuous_cut : ∀ i,
    @Continuous _ _ (TopologicalSpace.induced Subtype.val
      (GEO13_RCF.coordinateTopology F n)) (Preorder.topology F) (cut i)
  strictMono_cut : ∀ x, StrictMono (fun i => cut i x)

/-- A graph with its inherited dimension. -/
def sectionCell {F : Type u} [LinearOrder F] {n : ℕ} {base : Cell F n}
    (stack : Stack base) (i : Fin stack.count) : Cell F (n + 1) where
  carrier := {z | ∃ h : Fin.init z ∈ base.carrier,
    z (Fin.last n) = stack.cut i ⟨Fin.init z, h⟩}
  dimension := base.dimension

/-- Band `j` has exactly the first `j` cuts strictly below it and all
remaining cuts strictly above it. By strict ordering these conditions are
the inequalities for the neighboring cuts, with no bound on a missing side. -/
def bandCell {F : Type u} [LinearOrder F] {n : ℕ} {base : Cell F n}
    (stack : Stack base) (j : Fin (stack.count + 1)) : Cell F (n + 1) where
  carrier := {z | ∃ h : Fin.init z ∈ base.carrier,
    (∀ i : Fin stack.count, i.val < j.val →
      stack.cut i ⟨Fin.init z, h⟩ < z (Fin.last n)) ∧
    (∀ i : Fin stack.count, j.val ≤ i.val →
      z (Fin.last n) < stack.cut i ⟨Fin.init z, h⟩)}
  dimension := base.dimension + 1

/-- The graph and band indices over a particular base cell. -/
def stackCell {F : Type u} [LinearOrder F] {n : ℕ} {base : Cell F n}
    (stack : Stack base) : Fin stack.count ⊕ Fin (stack.count + 1) → Cell F (n + 1)
  | .inl i => sectionCell stack i
  | .inr j => bandCell stack j

/-- The cells obtained by lifting every base cell by its entire stack. -/
def liftCells {F : Type u} [LinearOrder F] {n : ℕ} (base : Set (Cell F n))
    (stackOver : ∀ c : base, Stack c.val) : Set (Cell F (n + 1)) :=
  {d | ∃ (c : base) (i : Fin (stackOver c).count ⊕ Fin ((stackOver c).count + 1)),
    d = stackCell (stackOver c) i}

/-- The recursive data giving the stacks and their parent cells at every level. -/
inductive CylindricalLevels (F : Type u) [LinearOrder F] :
    {n : ℕ} → Set (Cell F n) → Type u
  | zero : CylindricalLevels F {pointCell F}
  | succ {n : ℕ} {base : Set (Cell F n)} (previous : CylindricalLevels F base)
      (stackOver : ∀ c : base, Stack c.val) : CylindricalLevels F (liftCells base stackOver)

/-- A cylindrical decomposition with its top-level cells and recursive stack data.
Finiteness follows from its base case and the finite index set of each stack. -/
def CylindricalDecomposition (F : Type u) [LinearOrder F] (n : ℕ) : Type u :=
  Σ cells : Set (Cell F n), CylindricalLevels F cells

/-- Every marked set is a union of cells of the decomposition. -/
def Compatible {F : Type u} [LinearOrder F] {n : ℕ}
    (decomp : CylindricalDecomposition F n) (marked : Set (Set (Fin n → F))) : Prop :=
  ∀ s ∈ marked, ∃ cells ⊆ decomp.1, s = {x | ∃ c ∈ cells, x ∈ c.carrier}

/-- Every graph or band projects onto its entire base cell. -/
def stackCellProjectStatement : Prop :=
  ∀ {F : Type u} [LinearOrder F] [DenselyOrdered F] [NoMinOrder F]
    [NoMaxOrder F] [Nonempty F] {n : ℕ} {base : Cell F n} (stack : Stack base)
    (i : Fin stack.count ⊕ Fin (stack.count + 1)),
    Fin.init '' (stackCell stack i).carrier = base.carrier

def decompositionFiniteStatement : Prop :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ} (d : CylindricalDecomposition F n),
    d.1.Finite

def decompositionPartitionStatement : Prop :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ} (d : CylindricalDecomposition F n)
    (x : Fin n → F), ∃! c : d.1, x ∈ c.val.carrier

def cellType : Type (u + 1) := ∀ (_F : Type u) (_n : ℕ), Type u
def pointCellType : Type (u + 1) := ∀ (F : Type u), Cell F 0
def stackType : Type (u + 1) :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ}, Cell F n → Type u
def sectionCellType : Type (u + 1) :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ} {base : Cell F n}
    (stack : Stack base), Fin stack.count → Cell F (n + 1)
def bandCellType : Type (u + 1) :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ} {base : Cell F n}
    (stack : Stack base), Fin (stack.count + 1) → Cell F (n + 1)
def stackCellType : Type (u + 1) :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ} {base : Cell F n}
    (stack : Stack base), Fin stack.count ⊕ Fin (stack.count + 1) → Cell F (n + 1)
def liftCellsType : Type (u + 1) :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ} (base : Set (Cell F n)),
    (∀ c : base, Stack c.val) → Set (Cell F (n + 1))
def cylindricalLevelsType : Type (u + 1) :=
  ∀ (F : Type u) [LinearOrder F] {n : ℕ}, Set (Cell F n) → Type u
def cylindricalDecompositionType : Type (u + 1) :=
  ∀ (F : Type u) [LinearOrder F] (_n : ℕ), Type u
def compatibleType : Type (u + 1) :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ},
    CylindricalDecomposition F n → Set (Set (Fin n → F)) → Prop

-- The values used when checking the exported type constructors.
abbrev cellValue : cellType := Cell
abbrev stackValue : stackType := @Stack
abbrev cylindricalLevelsValue : cylindricalLevelsType := @CylindricalLevels

end Specs.JointGeometry.GEO13_Cylinders
