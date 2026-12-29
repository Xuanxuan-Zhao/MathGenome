import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneFrames

noncomputable section
open MeasureTheory Set JointExpansions.AN19
open scoped ENNReal
namespace JointExpansions.AN16.FiberPolar

def area (k : ℕ) := surfaceMeasure k univ

def weight (d n : ℕ) (x : E n) : ℝ := (‖x‖ ^ (n-d))⁻¹

def Formula {A : Type} [MeasurableSpace A] (μ : Measure A)
    {n : ℕ} (d : ℕ) (c : ℝ≥0∞)
    (L : (E n → ℝ≥0∞) → A → ℝ≥0∞)
    (I : {B : Type} → [NormedAddCommGroup B] → [NormedSpace ℝ B] → (E n → B) → A → B) : Prop :=
  (∀ q, Measurable q → Measurable (L q) ∧
    (∫⁻ a, L q a ∂μ) = c * ∫⁻ x, ENNReal.ofReal (weight d n x) * q x ∂euclideanVolume n) ∧
  ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [SecondCountableTopology B] (q : E n → B), StronglyMeasurable q →
    Integrable (fun x => weight d n x • q x) (euclideanVolume n) →
    Integrable (I q) μ ∧
    (∫ a, I q a ∂μ) = c.toReal • ∫ x, weight d n x • q x ∂euclideanVolume n

def onSpaces {A : Type} [MeasurableSpace A] (μ : Measure A)
    {n : ℕ} (d : ℕ) (c : ℝ≥0∞) (V : A → Submodule ℝ (E n)) : Prop :=
  Formula μ (n := n) d c
    (fun q a => ∫⁻ z : V a, q z.val ∂subspaceVolume (V a))
    (fun {_} _ _ q a => ∫ z : V a, q z.val ∂subspaceVolume (V a))

namespace Expected
def planes : Prop := ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ W : Plane d n,
  onSpaces (planeProbability W) d (area d / area n) Plane.space

def offsets : Prop := ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ W : Plane d n,
  onSpaces (planeProbability W) (n-d) (area (n-d) / area n) planeOffset

def hyperplanes : Prop := ∀ {n : ℕ}, 2 ≤ n →
  onSpaces (surfaceMeasure n) (n-1) (area (n-1)) perp

def lines : Prop := ∀ {n : ℕ}, 2 ≤ n →
  Formula (surfaceMeasure n) (n := n) 1 2
    (fun q v => ∫⁻ t, q (t • v.val) ∂offsetVolume)
    (fun {_} _ _ q v => ∫ t, q (t • v.val) ∂offsetVolume)
end Expected
end JointExpansions.AN16.FiberPolar
