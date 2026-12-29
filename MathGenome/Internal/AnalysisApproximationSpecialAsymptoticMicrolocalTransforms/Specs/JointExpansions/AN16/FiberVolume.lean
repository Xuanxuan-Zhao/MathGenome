import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RadonData
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Module.Span

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped InnerProductSpace ENNReal
namespace JointExpansions.AN16.FiberVolume.Expected

def addition : Prop :=
  ∀ {n : ℕ} (V : Submodule ℝ (E n)),
    MeasurePreserving (fun p : V × Vᗮ => p.1.val + p.2.val)
      ((subspaceVolume V).prod (subspaceVolume Vᗮ)) (euclideanVolume n)

-- Recursive step for arbitrary finite trees of orthogonal splittings.
def iterateSplit : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (V : Submodule ℝ H) {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SigmaFinite ν]
    {a : A → V} {b : B → Vᗮ},
    MeasurePreserving a μ volume → MeasurePreserving b ν volume →
    MeasurePreserving (fun p : A × B => (a p.1).val + (b p.2).val) (μ.prod ν) volume

def zeroVolume : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
    Module.finrank ℝ H = 0 → (volume : Measure H) = Measure.dirac 0

def unitLine : Prop :=
  ∀ {n : ℕ} (v : Direction n),
    MeasurePreserving (LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) (v : E n)
      (by simpa only [Metric.mem_sphere, dist_zero_right] using v.property)) offsetVolume
      (subspaceVolume (Submodule.span ℝ {(v : E n)}))

def directionSplit : Prop :=
  ∀ {n : ℕ} (v : Direction n),
    MeasurePreserving (fun p : ℝ × perp v => p.1 • (v : E n) + p.2.val)
      (offsetVolume.prod (subspaceVolume (perp v))) (euclideanVolume n) ∧
    MeasurePreserving (fun p : perp v × ℝ => p.1.val + p.2 • (v : E n))
      ((subspaceVolume (perp v)).prod offsetVolume) (euclideanVolume n)

def fubini : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (V : Submodule ℝ H) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : H → F), Integrable f volume →
    (∫ z, f z) = ∫ x : V, ∫ y : Vᗮ, f (x.val + y.val)

def tonelli : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (V : Submodule ℝ H) (f : H → ℝ≥0∞), AEMeasurable f volume →
    (∫⁻ z, f z) = ∫⁻ x : V, ∫⁻ y : Vᗮ, f (x.val + y.val)

def fiberIsometry : Prop :=
  ∀ {n m : ℕ} {V : Submodule ℝ (E n)} {W : Submodule ℝ (E m)}
    (e : V ≃ᵢ W), MeasurePreserving e (subspaceVolume V) (subspaceVolume W)

end JointExpansions.AN16.FiberVolume.Expected
