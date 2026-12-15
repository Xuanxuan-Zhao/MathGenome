import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Curves

/-! Independent specifications for the length laws in C01.01. -/

open scoped BigOperators ENNReal NNReal Topology
open Set Filter

namespace Specs.Geo05.LengthLaws

universe u v w

open Specs.Geo05.Curves (lengthValue)

/-- The values on indices (0,ldots,n) describe a strict partition with both endpoints.
For (n=0) the endpoints coincide and the partition sum is zero. -/
def PartitionFormula : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : ℝ → X) {a b : ℝ}, a ≤ b →
    lengthValue γ a b =
      ⨆ p : (n : ℕ) × {t : ℕ → ℝ //
        StrictMonoOn t (Iic n) ∧ (∀ i ∈ Iic n, t i ∈ Icc a b) ∧ t 0 = a ∧ t n = b},
        ∑ i ∈ Finset.range p.1, edist (γ (p.2.1 i)) (γ (p.2.1 (i + 1)))

def Additive : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : ℝ → X) {a b c : ℝ}, a ≤ b → b ≤ c →
    lengthValue γ a c = lengthValue γ a b + lengthValue γ b c

def LowerSemicontinuous : Prop :=
  ∀ {X : Type u} [MetricSpace X] {ι : Type v} {p : Filter ι}
    {γ : ℝ → X} {γs : ι → ℝ → X} {a b : ℝ},
    (∀ t ∈ Icc a b, Tendsto (fun i => γs i t) p (𝓝 (γ t))) →
    lengthValue γ a b ≤ p.liminf (fun i => lengthValue (γs i) a b)

def EndpointDistance : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : ℝ → X) {a b : ℝ}, a ≤ b →
    edist (γ a) (γ b) ≤ lengthValue γ a b

def LipschitzBound : Prop :=
  ∀ {X : Type u} [MetricSpace X] {γ : ℝ → X} {a b : ℝ} {C : ℝ≥0},
    LipschitzOnWith C γ (Icc a b) →
    lengthValue γ a b ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a)

def MonotoneChange : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : ℝ → X) (φ : ℝ → ℝ) {a b c d : ℝ},
    MonotoneOn φ (Icc c d) → φ '' Icc c d = Icc a b →
    lengthValue (γ ∘ φ) c d = lengthValue γ a b

def AntitoneChange : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : ℝ → X) (φ : ℝ → ℝ) {a b c d : ℝ},
    AntitoneOn φ (Icc c d) → φ '' Icc c d = Icc a b →
    lengthValue (γ ∘ φ) c d = lengthValue γ a b

def Reversal : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : ℝ → X) (a b : ℝ),
    lengthValue (fun t => γ (a + b - t)) a b = lengthValue γ a b

def IsometricComposition : Prop :=
  ∀ {X : Type u} [MetricSpace X] {Y : Type w} [MetricSpace Y]
    (γ : ℝ → X) {f : X → Y}, Isometry f → ∀ a b,
    lengthValue (f ∘ γ) a b = lengthValue γ a b

end Specs.Geo05.LengthLaws
