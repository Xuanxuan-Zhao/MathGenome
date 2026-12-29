import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SliceData
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section
open TopologicalSpace MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace A056.SmoothSliceSpec

def evaluation : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0} (T : Current U m)
    (hT : IsLocallyNormal T) (f : U → ℝ) (hf : LipschitzWith K f)
    (β : TestForm U (m-1)), Measurable (fun t => currentSlice T hT f hf t β)

def identity : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}, 1 ≤ m →
    ∀ (T : Current U m) (hT : IsLocallyNormal T) (f : U → ℝ) (hf : LipschitzWith K f)
    (F : E N → ℝ), ContDiffOn ℝ ∞ F U → (∀ x : U, F x = f x) →
    ∀ (β : TestForm U (m-1)) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
    Integrable (fun t => η t * currentSlice T hT f hf t β) ∧
    ∃ α : TestForm U m, (∀ x, α x = η (F x) • wedgeDifferential m F β x) ∧
      (∫ t, η t * currentSlice T hT f hf t β) = T α

def measurableMass : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0} (T : Current U m)
    (hT : IsLocallyNormal T) (f : U → ℝ) (hf : LipschitzWith K f)
    (W : Opens (E N)), Measurable (fun t => sliceMassOn T hT f hf t W)

def density : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}, 1 ≤ m →
    ∀ (T : Current U m) (hT : IsLocallyNormal T) (f : U → ℝ) (hf : LipschitzWith K f)
    (F : E N → ℝ), ContDiffOn ℝ ∞ F U → (∀ x : U, F x = f x) →
    ∀ W : Opens (E N), IsCompact (closure (W : Set (E N))) →
    closure (W : Set (E N)) ⊆ U →
    ∀ᵐ t ∂(volume : Measure ℝ), sliceMassOn T hT f hf t W ≤
      (K : ℝ≥0∞) * (((currentMeasure T hT.1).restrict
        (Subtype.val ⁻¹' (W : Set (E N)))).map f).rnDeriv volume t

end A056.SmoothSliceSpec
