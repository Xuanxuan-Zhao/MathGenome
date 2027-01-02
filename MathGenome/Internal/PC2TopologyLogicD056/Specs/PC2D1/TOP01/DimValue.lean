import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Covers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CoverDimension

namespace PC2D1.TOP01.DimValue
open TopologicalSpace
open scoped Classical
universe u v

variable (X : Type u) [TopologicalSpace X]

/-- The finite indexed test also makes sense for the empty space. -/
def DimLE (n : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Opens X), (∀ x : X, ∃ i, x ∈ U i) →
    ∃ (m : ℕ) (V : Fin m → Opens X),
      (∀ x : X, ∃ j, x ∈ V j) ∧
      (∀ j, ∃ i, V j ≤ U i) ∧
      ∀ x : X, JointGeometry.openCoverMultiplicity X V x ≤ n + 1

/-- Extended integer dimension, with the exceptional value −1 for the empty space. -/
noncomputable def Dim [MetrizableSpace X] [CompactSpace X] : WithTop ℤ :=
  if _h : Nonempty X then WithTop.map Int.ofNat (JointGeometry.coveringDimension X)
  else ((-1 : ℤ) : WithTop ℤ)

namespace Expected

def dimLEType := ∀ (X : Type u) [TopologicalSpace X], ℕ → Prop
def dimType := ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X],
  WithTop ℤ

def dim_empty : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [IsEmpty X],
    Dim X = ((-1 : ℤ) : WithTop ℤ)

def dim_nonempty : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X],
    Dim X = WithTop.map Int.ofNat (JointGeometry.coveringDimension X)

def dimLE_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ), DimLE X n ↔ JointGeometry.coveringDimensionLE X n

def orderLE_iff_multiplicity : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] {ι : Type v} [Fintype ι] (U : ι → Opens X) (r : ℕ),
    Covers.OrderLE (fun i => (U i : Set X)) r ↔
      ∀ x, JointGeometry.openCoverMultiplicity X U x ≤ r

end Expected
end PC2D1.TOP01.DimValue
