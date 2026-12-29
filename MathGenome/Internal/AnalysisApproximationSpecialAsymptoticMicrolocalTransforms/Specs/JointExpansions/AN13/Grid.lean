import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! AN-13, chapter 8. The constructions are uniform in the dimension.
The chapter's estimates use positive dimensions. Functions are represented
on the ambient Euclidean space and only their restrictions to Ω are used. -/
noncomputable section
open MeasureTheory
namespace JointExpansions.AN13.Grid

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Index (d j : ℕ) := Fin d → Fin (2 ^ j)
abbrev Bits (d : ℕ) := Fin d → Fin 2

structure Cube (d : ℕ) where
  level : ℕ
  index : Index d level

/-- A split supplies one subtree for every possible choice of halves. -/
inductive Tree (d : ℕ) where
  | leaf
  | split (branches : Bits d → Tree d)

variable {d : ℕ}

def omega (d : ℕ) : Set (Point d) :=
  {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}

def domainMeasure (d : ℕ) : Measure (Point d) :=
  volume.restrict (omega d)

def box (q : Cube d) : Set (Point d) :=
  {x | ∀ i, x i ∈ Set.Ico
    ((q.index i).val / (2 : ℝ) ^ q.level)
    (((q.index i).val + 1 : ℝ) / (2 : ℝ) ^ q.level)}

def root (d : ℕ) : Cube d := ⟨0, fun _ => ⟨0, by simp⟩⟩

def child (q : Cube d) (b : Bits d) : Cube d :=
  ⟨q.level + 1, fun i => ⟨2 * (q.index i).val + (b i).val, by
    rw [pow_succ]
    have := (q.index i).isLt
    have := (b i).isLt
    omega⟩⟩

open scoped Classical in
def leavesFrom : Tree d → Cube d → Finset (Cube d)
  | .leaf, q => {q}
  | .split t, q => Finset.univ.biUnion fun b => leavesFrom (t b) (child q b)

open scoped Classical in
def splitsFrom : Tree d → Cube d → Finset (Cube d)
  | .leaf, _ => ∅
  | .split t, q => insert q (Finset.univ.biUnion fun b => splitsFrom (t b) (child q b))

def leaves (t : Tree d) := leavesFrom t (root d)
def splits (t : Tree d) := splitsFrom t (root d)
def complexity (t : Tree d) := (leaves t).card

open scoped Classical in
def fullGrid (d J : ℕ) : Finset (Cube d) :=
  Finset.univ.image fun k : Index d J => (⟨J, k⟩ : Cube d)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cubeAverage (q : Cube d) (f : Point d → E) : E :=
  (volume.real (box q))⁻¹ • ∫ x in box q, f x ∂volume

/-- Piecewise averages, extended by zero outside the union of the cells. -/
def cellAverages (cells : Finset (Cube d)) (f : Point d → E) (x : Point d) : E :=
  ∑ q ∈ cells, (box q).indicator (fun _ => cubeAverage q f) x

def leafAverages (t : Tree d) (f : Point d → E) : Point d → E :=
  cellAverages (leaves t) f

def gridAverage (J : ℕ) (f : Point d → E) : Point d → E :=
  cellAverages (fullGrid d J) f

end JointExpansions.AN13.Grid
-- Interfaces
namespace JointExpansions.AN13.Grid

def dyadicCube := Cube
def dyadicPartition := Tree

def dyadicCubeType := ℕ → Type
def dyadicPartitionType := ℕ → Type
def omegaType := (d : ℕ) → Set (Point d)
def domainMeasureType := (d : ℕ) → Measure (Point d)
def boxType := {d : ℕ} → Cube d → Set (Point d)
def rootType := (d : ℕ) → Cube d
def childType := {d : ℕ} → Cube d → Bits d → Cube d
def leavesType := {d : ℕ} → Tree d → Finset (Cube d)
def splitsType := {d : ℕ} → Tree d → Finset (Cube d)
def complexityType := {d : ℕ} → Tree d → ℕ
def fullGridType := (d : ℕ) → ℕ → Finset (Cube d)
def cubeAverageType := {d : ℕ} → {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → Cube d → (Point d → E) → E
def leafAveragesType := {d : ℕ} → {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → Tree d → (Point d → E) → Point d → E
def gridAverageType := {d : ℕ} → {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → ℕ → (Point d → E) → Point d → E

end JointExpansions.AN13.Grid
