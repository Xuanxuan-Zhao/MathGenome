import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralData
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace A056

variable {N k : ℕ} {m : ℤ}

/-- The base vertex is independent of the shift. -/
def gridVertex (δ : ℝ) (z : Fin N → ℤ) : E N :=
  WithLp.toLp 2 fun i => (z i : ℝ) * δ

/-- The embedding lists the free coordinate axes in orientation order. -/
def gridFace (δ : ℝ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) : Set (E N) :=
  {x | ∀ i, if i ∈ Set.range a then
      x i ∈ Set.Icc (gridVertex δ z i) (gridVertex δ z i + δ)
    else x i = gridVertex δ z i}

def gridSkeleton (N : ℕ) (δ : ℝ) (m : ℤ) : Set (E N) :=
  {x | ∃ k : ℕ, (k : ℤ) ≤ m ∧ ∃ (z : Fin N → ℤ) (a : Fin k ↪ Fin N), x ∈ gridFace δ z a}

/-- Integration in the ordered coordinate frame, with counting mass at vertices. -/
def gridFaceCurrent (δ : ℝ) (z : Fin N → ℤ) :
    (k : ℕ) → (Fin k ↪ Fin N) → Current (⊤ : Opens (E N)) k
  | 0, _ => pointCurrent (gridVertex δ z)
  | k+1, a => constantCurrent (m := ((k+1 : ℕ) : ℤ))
      ((H ((k+1 : ℕ) : ℝ)).restrict (gridFace δ z a))
      (frameVector (fun i => EuclideanSpace.basisFun (Fin N) ℝ (a i)))

def gridGenerators (N : ℕ) (δ : ℝ) :
    (m : ℤ) → Set (Current (⊤ : Opens (E N)) m)
  | .negSucc _ => ∅
  | .ofNat k => {T | ∃ (z : Fin N → ℤ) (a : Fin k ↪ Fin N), T = gridFaceCurrent δ z k a}

/-- Algebraic generation gives finite sums with signed integer coefficients. -/
def cubicalGroup (N : ℕ) (δ : ℝ) (m : ℤ) :=
  AddSubgroup.closure (gridGenerators N δ m)

def IsCubical (δ : ℝ) (A : PolyhedralChain N m) : Prop :=
  A.val ∈ cubicalGroup N δ m

def gridShifts (N : ℕ) (δ : ℝ) : Set (E N) :=
  {v | ∀ i, v i ∈ Set.Ioo 0 δ}

/-- Normalized product Lebesgue law in Euclidean coordinates for δ > 0. -/
def gridLaw (N : ℕ) (δ : ℝ) : Measure (E N) :=
  (ENNReal.ofReal δ ^ N)⁻¹ • (euclideanVolume N).restrict (gridShifts N δ)

def gridWidthOK (η : ℝ) : Prop := 0 < η ∧ η < 1 / 4

/-- Start the period at the left endpoint of a ramp, then cap its rise at δ. -/
def gridCoordinate (δ η v t : ℝ) : ℝ :=
  let u := t - v + η * δ
  let j := (⌊u / δ⌋ : ℤ)
  j * δ + min δ ((u - j * δ) / (2 * η))

def partialCompression (δ η : ℝ) (v : E N) (r : ℕ) (x : E N) : E N :=
  WithLp.toLp 2 fun i => if i.val < r then gridCoordinate δ η (v i) (x i) else x i

def gridCompression (δ η : ℝ) (v : E N) : E N → E N :=
  partialCompression δ η v N

namespace GridDataSpec

def gridVertexType := {N : ℕ} → ℝ → (Fin N → ℤ) → E N
def gridVertexValue : gridVertexType := @A056.gridVertex
def gridFaceType := {N k : ℕ} → ℝ → (Fin N → ℤ) → (Fin k ↪ Fin N) → Set (E N)
def gridFaceValue : gridFaceType := @A056.gridFace
def gridSkeletonType := (N : ℕ) → ℝ → ℤ → Set (E N)
def gridSkeletonValue : gridSkeletonType := @A056.gridSkeleton
def gridFaceCurrentType := {N : ℕ} → ℝ → (Fin N → ℤ) → (k : ℕ) → (Fin k ↪ Fin N) → Current (⊤ : Opens (E N)) k
def gridFaceCurrentValue : gridFaceCurrentType := @A056.gridFaceCurrent
def gridGeneratorsType := (N : ℕ) → ℝ → (m : ℤ) → Set (Current (⊤ : Opens (E N)) m)
def gridGeneratorsValue : gridGeneratorsType := @A056.gridGenerators
def cubicalGroupType := (N : ℕ) → ℝ → (m : ℤ) → AddSubgroup (Current (⊤ : Opens (E N)) m)
def cubicalGroupValue : cubicalGroupType := @A056.cubicalGroup
def IsCubicalType := {N : ℕ} → {m : ℤ} → ℝ → PolyhedralChain N m → Prop
def IsCubicalValue : IsCubicalType := @A056.IsCubical
def gridShiftsType := (N : ℕ) → ℝ → Set (E N)
def gridShiftsValue : gridShiftsType := @A056.gridShifts
def gridLawType := (N : ℕ) → ℝ → Measure (E N)
def gridLawValue : gridLawType := @A056.gridLaw
def gridWidthOKType := ℝ → Prop
def gridWidthOKValue : gridWidthOKType := @A056.gridWidthOK
def gridCoordinateType := ℝ → ℝ → ℝ → ℝ → ℝ
def gridCoordinateValue : gridCoordinateType := @A056.gridCoordinate
def partialCompressionType := {N : ℕ} → ℝ → ℝ → E N → ℕ → E N → E N
def partialCompressionValue : partialCompressionType := @A056.partialCompression
def gridCompressionType := {N : ℕ} → ℝ → ℝ → E N → E N → E N
def gridCompressionValue : gridCompressionType := @A056.gridCompression

def gridLaw_probability : Prop :=
  ∀ (N : ℕ) {δ : ℝ}, 0 < δ → IsProbabilityMeasure (gridLaw N δ)

def gridCoordinate_ramp : Prop :=
  ∀ {δ η : ℝ}, 0 < δ → gridWidthOK η → ∀ (v t : ℝ) (j : ℤ),
    t ∈ Set.Icc (v + j * δ - η * δ) (v + j * δ + η * δ) →
    gridCoordinate δ η v t = j * δ + (t - (v + j * δ - η * δ)) / (2 * η)

def gridCoordinate_gap : Prop :=
  ∀ {δ η : ℝ}, 0 < δ → gridWidthOK η → ∀ (v t : ℝ) (j : ℤ),
    t ∈ Set.Icc (v + j * δ + η * δ) (v + (j + 1 : ℝ) * δ - η * δ) →
    gridCoordinate δ η v t = (j + 1 : ℝ) * δ

end GridDataSpec
end A056
