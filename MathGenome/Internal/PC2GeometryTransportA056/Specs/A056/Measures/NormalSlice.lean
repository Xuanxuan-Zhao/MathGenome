import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothSlice

noncomputable section
open TopologicalSpace MeasureTheory Set
open scoped NNReal ENNReal
namespace A056.NormalSliceSpec

def measurableMass : Prop := SmoothSliceSpec.measurableMass

def bound : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}, 1 ≤ m →
    ∀ (T : Current U m) (hT : IsLocallyNormal T) (f : U → ℝ) (hf : LipschitzWith K f)
      (W : Opens (E N)), W ≤ U → ∀ I : Set ℝ, IsOpen I →
    (∫⁻ t in I, sliceMassOn T hT f hf t W) ≤
      (K : ℝ≥0∞) * currentMeasure T hT.1 ((Subtype.val ⁻¹' (W : Set (E N))) ∩ f ⁻¹' I)

def support : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}, 1 ≤ m →
    ∀ (T : Current U m) (hT : IsLocallyNormal T) (f : U → ℝ) (hf : LipschitzWith K f)
      (t : ℝ), currentSupport (currentSlice T hT f hf t) ⊆
        Subtype.val '' {x : U | f x = t}

def boundary : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}, 1 ≤ m →
    ∀ (T : Current U m) (hT : IsLocallyNormal T),
    ∃ hB : IsLocallyNormal (currentBoundary T),
    ∀ (f : U → ℝ) (hf : LipschitzWith K f) (t : ℝ),
      currentBoundary (currentSlice T hT f hf t) = -currentSlice (currentBoundary T) hB f hf t

def normal : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}, 1 ≤ m →
    ∀ (T : Current U m) (hT : IsLocallyNormal T) (f : U → ℝ) (hf : LipschitzWith K f),
    ∀ᵐ t ∂(volume : Measure ℝ), IsLocallyNormal (currentSlice T hT f hf t) ∧
      IsLocallyNormal (restrictCurrent T hT.1 (sliceSublevel f t) (sliceSublevel_measurable f hf t))

end A056.NormalSliceSpec
