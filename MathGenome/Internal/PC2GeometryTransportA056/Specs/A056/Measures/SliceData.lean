import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMeasure

noncomputable section
open TopologicalSpace
open scoped NNReal ENNReal

namespace A056
variable {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}

/-- The strict sublevel in U, viewed as an ambient set for restriction. -/
def sliceSublevel (f : U → ℝ) (t : ℝ) : Set (E N) :=
  Subtype.val '' (f ⁻¹' Set.Iio t)

theorem sliceSublevel_measurable (f : U → ℝ) (hf : LipschitzWith K f) (t : ℝ) :
    MeasurableSet (sliceSublevel f t) :=
  (U.isOpen.isOpenMap_subtype_val _ (isOpen_Iio.preimage hf.continuous)).measurableSet

/-- Defined at every level, without any local mass assumption on the output. -/
def currentSlice (T : Current U m) (hT : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f) (t : ℝ) : Current U (m-1) :=
  currentBoundary (restrictCurrent T hT.1 (sliceSublevel f t) (sliceSublevel_measurable f hf t)) -
    restrictCurrent (currentBoundary T) hT.2 (sliceSublevel f t) (sliceSublevel_measurable f hf t)

def sliceMassOn (T : Current U m) (hT : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f) (t : ℝ) (W : Opens (E N)) : ℝ≥0∞ :=
  currentMassOn (currentSlice T hT f hf t) W

namespace SliceDataSpec

def sliceSublevelType := {N : ℕ} → {U : Opens (E N)} → (U → ℝ) → ℝ → Set (E N)
def sliceSublevelValue : sliceSublevelType := @A056.sliceSublevel

def currentSliceType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → {K : ℝ≥0} →
  (T : Current U m) → IsLocallyNormal T → (f : U → ℝ) → LipschitzWith K f → ℝ → Current U (m-1)
def currentSliceValue : currentSliceType := @A056.currentSlice

def sliceMassOnType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → {K : ℝ≥0} →
  (T : Current U m) → IsLocallyNormal T → (f : U → ℝ) → LipschitzWith K f →
  ℝ → Opens (E N) → ℝ≥0∞
def sliceMassOnValue : sliceMassOnType := @A056.sliceMassOn

def currentSlice_degreeZero : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {K : ℝ≥0} (T : Current U 0) (hT : IsLocallyNormal T)
    (f : U → ℝ) (hf : LipschitzWith K f) (t : ℝ), currentSlice T hT f hf t = 0

end SliceDataSpec
end A056
