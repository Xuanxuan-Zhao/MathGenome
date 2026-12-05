import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Specs.AN06.Geometry

noncomputable section

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]

/-- The cubes above the threshold with no strictly higher ancestor above it in the family. -/
def dyadicStoppingCubesValue (G : DyadicGridData d) (S : Set G.Index)
    (f : Point d → E) (t : ℝ≥0) : Set G.Index :=
  {q | q ∈ S ∧ (t : ℝ≥0∞) < dyadicAbsAverageValue f (G.cube q) ∧
    ∀ n : ℕ, 0 < n → dyadicAncestorValue G q n ∈ S →
      dyadicAbsAverageValue f (G.cube (dyadicAncestorValue G q n)) ≤ t}

def DyadicStoppingCubesType := type_of% (@dyadicStoppingCubesValue)

def DyadicStoppingCubesIffMaximal : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (_hd : 0 < d) (S : Set G.Index)
    (f : Point d → E) (t : ℝ≥0) (q : G.Index),
  q ∈ dyadicStoppingCubesValue G S f t ↔
    q ∈ S ∧ (t : ℝ≥0∞) < dyadicAbsAverageValue f (G.cube q) ∧
      ∀ r ∈ S, dyadicBoxValue (G.cube q) ⊆ dyadicBoxValue (G.cube r) →
        r ≠ q → dyadicAbsAverageValue f (G.cube r) ≤ t

def IsDyadicStoppingPartitionValue (G : DyadicGridData d) (S : Set G.Index)
    (f : Point d → E) (t : ℝ≥0) (A : Set (Point d)) : Prop :=
  let T := dyadicStoppingCubesValue G S f t
  T.Countable ∧ T.PairwiseDisjoint (fun q => dyadicBoxValue (G.cube q)) ∧
    (⋃ q : T, dyadicBoxValue (G.cube q.1)) = A ∧
    (∑' q : T, volume (dyadicBoxValue (G.cube q.1))) = volume A

def IsDyadicStoppingPartitionType := type_of% (@IsDyadicStoppingPartitionValue)

def DyadicMaximalStopping : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (f : Point d → E) (t : ℝ≥0),
    0 < t →
    (∀ q : G.Index, Tendsto
      (fun n : ℕ => dyadicAbsAverageValue f (G.cube (dyadicAncestorValue G q n)))
      atTop (𝓝 0)) →
    IsDyadicStoppingPartitionValue G univ f t
      {x | (t : ℝ≥0∞) < dyadicMaximalValue G f x} ∧
    ∀ q ∈ dyadicStoppingCubesValue G univ f t,
      dyadicAbsAverageValue f (G.cube q) ≤ (2 : ℝ≥0∞) ^ d * t

def DyadicMaximalOnDescendantsStopping : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (q : G.Index) (f : Point d → E) (t : ℝ≥0),
    0 < t →
    let S := dyadicDescendantsValue G q
    let T := dyadicStoppingCubesValue G S f t
    IsDyadicStoppingPartitionValue G S f t
      {x | (t : ℝ≥0∞) < dyadicMaximalOnValue G S f x} ∧
    (∀ r ∈ T, r ≠ q → dyadicAbsAverageValue f (G.cube r) ≤ (2 : ℝ≥0∞) ^ d * t) ∧
    (∑' r : T, volume (dyadicBoxValue (G.cube r.1))) ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ x in dyadicBoxValue (G.cube q), ‖f x‖ₑ

def LocalDyadicMaximalStopping : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (Q : CubeValue d)
    (f : Point d → E) (t : ℝ≥0), 0 < t →
    dyadicAbsAverageValue f Q ≤ t →
    let G := topDyadicGridValue Q
    let S := dyadicDescendantsValue G (0, fun _ => 0)
    let T := dyadicStoppingCubesValue G S f t
    IsDyadicStoppingPartitionValue G S f t
      {x | (t : ℝ≥0∞) < localDyadicMaximalValue Q f x} ∧
    (∀ r ∈ T, dyadicAbsAverageValue f (G.cube r) ≤ (2 : ℝ≥0∞) ^ d * t) ∧
    (∑' r : T, volume (dyadicBoxValue (G.cube r.1))) ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ x in dyadicBoxValue Q, ‖f x‖ₑ

def LocalDyadicMaximalWeakOne : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (Q : CubeValue d)
    (f : Point d → E) (t : ℝ≥0), 0 < t →
    volume {x | (t : ℝ≥0∞) < localDyadicMaximalValue Q f x} ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ x in dyadicBoxValue Q, ‖f x‖ₑ

def TendstoDyadicAbsAverageAncestor : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (_hd : 0 < d) (f : Point d → E),
    HasFiniteIntegral f volume →
    ∀ q : G.Index, Tendsto
      (fun n : ℕ => dyadicAbsAverageValue f (G.cube (dyadicAncestorValue G q n)))
      atTop (𝓝 0)

def MeasurableDyadicMaximalOn : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (S : Set G.Index) (f : Point d → E),
    Measurable (dyadicMaximalOnValue G S f)

def MeasurableDyadicMaximal : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (f : Point d → E), Measurable (dyadicMaximalValue G f)

def DyadicMaximalVolumeSum : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (f : Point d → E),
    ∀ (t : ℝ≥0), 0 < t →
    (∑' q : dyadicStoppingCubesValue G univ f t, volume (dyadicBoxValue (G.cube q.1))) ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖f x‖ₑ

def DyadicMaximalWeakOne : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (G : DyadicGridData d)
    (_hG : IsDyadicGridValue G) (_hd : 0 < d) (f : Point d → E),
    HasFiniteIntegral f volume →
    ∀ (t : ℝ≥0), 0 < t →
    volume {x | (t : ℝ≥0∞) < dyadicMaximalValue G f x} ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖f x‖ₑ

def StandardDyadicMaximalWeakOne : Prop :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] (_hd : 0 < d) (f : Point d → E),
    Integrable f volume →
    ∀ (t : ℝ≥0), 0 < t →
    volume {x | (t : ℝ≥0∞) < dyadicMaximalValue (standardDyadicGridValue d) f x} ≤
      (t : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume

/-- The absolute averages in the stopping theorems agree with ordinary means
on nonnegative, locally integrable inputs. -/
def DyadicAbsAverageOfNonneg : Prop :=
  ∀ {d : ℕ} (h : Point d → ℝ), LocallyIntegrable h volume →
    (0 ≤ᵐ[(volume : Measure (Point d))] h) → ∀ Q : CubeValue d,
      dyadicAbsAverageValue h Q = ENNReal.ofReal (dyadicAverageValue h Q)

end

end Specs.AN06.Geometry
