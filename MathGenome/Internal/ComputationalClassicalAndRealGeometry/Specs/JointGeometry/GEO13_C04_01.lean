import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax

namespace Specs.JointGeometry.GEO13_C04_01

open GEO13_Cylinders GEO13_CellGeometry GEO13_RCF
open _root_.JointGeometry.OrderedRing

universe u

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The section graphs of every stack, at every level, are semialgebraic.
The cylindrical data already require continuity and strict ordering. -/
def SemialgebraicLevels :
    {n : ℕ} → {cells : Set (Cell F n)} → CylindricalLevels F cells → Prop
  | _, _, .zero => True
  | _, _, .succ previous stackOver =>
    SemialgebraicLevels previous ∧
      ∀ c i, IsSemialgebraic (sectionCell (stackOver c) i).carrier

abbrev IsSemialgebraicDecomposition {n : ℕ} (d : CylindricalDecomposition F n) : Prop :=
  SemialgebraicLevels d.2

/-- The maps in both directions have semialgebraic graphs on their domains. -/
def HasSemialgebraicHomeomorph {n k : ℕ} (s : Set (Fin n → F)) (t : Set (Fin k → F)) : Prop :=
  letI := coordinateTopology F n
  letI := coordinateTopology F k
  ∃ e : s ≃ₜ t,
    IsSemialgebraicMap (fun x => (e x).val) ∧
    IsSemialgebraicMap (fun y => (e.symm y).val)

def semialgebraicCellDecompositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (n : ℕ) (marked : Set (Set (Fin n → F))), marked.Finite →
    (∀ s ∈ marked, IsSemialgebraic s) →
    ∃ d : CylindricalDecomposition F n, IsSemialgebraicDecomposition d ∧ Compatible d marked

def signInvariantCellDecompositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (n : ℕ) (polynomials : Set (MvPolynomial (Fin n) F)), polynomials.Finite →
    ∃ d : CylindricalDecomposition F n, IsSemialgebraicDecomposition d ∧
      ∀ p ∈ polynomials, ∀ c : d.1,
        ∃ sign : Sign, ∀ x ∈ c.val.carrier, sign.holds (MvPolynomial.eval x p)

def semialgebraicCellCubeStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} (d : CylindricalDecomposition F n), IsSemialgebraicDecomposition d →
    ∀ c : d.1, HasSemialgebraicHomeomorph c.val.carrier (unitCube F c.val.dimension)

end Specs.JointGeometry.GEO13_C04_01
