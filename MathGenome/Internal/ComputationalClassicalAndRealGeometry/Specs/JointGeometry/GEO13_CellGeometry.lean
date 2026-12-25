import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cells
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Definability
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Homeomorph.Defs

namespace Specs.JointGeometry.GEO13_CellGeometry

open GEO13_RCF GEO13_OMin GEO13_Cylinders GEO13_Cells Set
universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

abbrev unitCube (F : Type u) [Zero F] [One F] [Preorder F] (n : ℕ) : Set (Fin n → F) :=
  {x | ∀ i, x i ∈ Ioo 0 1}

def HasDefinableHomeomorph (E : Expansion.{u,v,w} F) {n k : ℕ}
    (s : Set (Fin n → F)) (t : Set (Fin k → F)) : Prop :=
  letI := coordinateTopology F n
  letI := coordinateTopology F k
  ∃ e : s ≃ₜ t,
    DefinableMap E (fun x => (e x).val) ∧ DefinableMap E (fun y => (e.symm y).val)

def cellLocallyClosedStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} (d : CylindricalDecomposition F n) (c : d.1),
    letI := coordinateTopology F n
    IsLocallyClosed c.val.carrier

def cellCubeStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F) {n : ℕ} (d : CylindricalDecomposition F n),
    IsDefinableDecomposition E d → ∀ c : d.1,
      HasDefinableHomeomorph E c.val.carrier (unitCube F c.val.dimension)

def cellPowerStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F) {n : ℕ} (d : CylindricalDecomposition F n),
    IsDefinableDecomposition E d → ∀ c : d.1,
      HasDefinableHomeomorph E c.val.carrier (univ : Set (Fin c.val.dimension → F))

def cellPathsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F) {n : ℕ} (d : CylindricalDecomposition F n),
    IsDefinableDecomposition E d → ∀ c : d.1, DefinablyPathConnected E c.val.carrier

def cellInteriorStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} (d : CylindricalDecomposition F n) (c : d.1),
    letI := coordinateTopology F n
    c.val.dimension ≤ n ∧
    (c.val.dimension = n → IsOpen c.val.carrier) ∧
    (c.val.dimension < n → interior c.val.carrier = ∅)

def fullCellsDenseStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} (d : CylindricalDecomposition F n),
    letI := coordinateTopology F n
    Dense {x | ∃ c : d.1, c.val.dimension = n ∧ x ∈ c.val.carrier}

/-- The first m levels of a decomposition in parameter-first order. -/
inductive HasBaseLevel {F : Type u} [LinearOrder F] {m : ℕ}
    (base : CylindricalDecomposition F m) :
    (k : ℕ) → CylindricalDecomposition F (m + k) → Prop
  | zero : HasBaseLevel base 0 base
  | succ {k : ℕ} {total : CylindricalDecomposition F (m + k)}
      (h : HasBaseLevel base k total) (stack : ∀ c : total.1, Stack c.val) :
      HasBaseLevel base (k + 1) ⟨liftCells total.1 stack, .succ total.2 stack⟩

def slice {m k : ℕ} (p : Fin m → F) (s : Set (Fin (m + k) → F)) :
    Set (Fin k → F) :=
  {y | Fin.append p y ∈ s}

def fiberCellsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F) {m k : ℕ}
    (base : CylindricalDecomposition F m) (total : CylindricalDecomposition F (m + k)),
    HasBaseLevel base k total → IsDefinableDecomposition E total →
    ∀ (b : base.1) (p : b.val.carrier),
      let over := {c : total.1 |
        (fun z => z ∘ Fin.castAdd k) '' c.val.carrier = b.val.carrier}
      ∃ d : CylindricalDecomposition F k, IsDefinableDecomposition E d ∧
        ∃ e : over ≃ d.1,
          (∀ c : over, (e c).val.carrier = slice p.val c.val.val.carrier ∧
            (e c).val.dimension + b.val.dimension = c.val.val.dimension) ∧
          ∀ c : total.1, c ∉ over → slice p.val c.val.carrier = ∅

end Specs.JointGeometry.GEO13_CellGeometry
