import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_06
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMotionLaws
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open MeasureTheory Metric
open scoped InnerProductSpace
namespace A056.Geometry.GIntersectionMeasurableSpec

def flat_regular : Prop :=
  ∀ {n k j : ℕ}, j ≤ k → k ≤ n → ∀ K : Set (E n), IsCompact K → Convex ℝ K →
  let f := fun p : {q : G n k × E n // q.2 ∈ (planeSubspace q.1)ᗮ} =>
    intrinsicVolumeSet j (K ∩ affinePlane p.val.1 ⟨p.val.2, p.property⟩)
  UpperSemicontinuous f ∧ Measurable f

def motion_regular : Prop :=
  ∀ {n j : ℕ}, j ≤ n → ∀ K L : Set (E n), IsCompact K → Convex ℝ K →
    IsCompact L → Convex ℝ L →
  let f := fun p : SO n × E n =>
    intrinsicVolumeSet j (K ∩ (fun y => p.1.val y + p.2) '' L)
  UpperSemicontinuous f ∧ Measurable f

def flat_domination : Prop :=
  ∀ {n k j : ℕ}, j ≤ k → k ≤ n → ∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ W : G n k,
    let b := (closedBall (0 : ↥(planeSubspace W)ᗮ) r).indicator (fun _ => C)
    Integrable b (translationVolume W) ∧
    Integrable (fun p : SO n × ↥(planeSubspace W)ᗮ => b p.2)
      ((rotationHaar n).prod (translationVolume W)) ∧
    ∀ K : Set (E n), K ⊆ closedBall 0 r → ∀ x : ↥(planeSubspace W)ᗮ,
      ‖intrinsicVolumeSet j (K ∩ affinePlane W x)‖ ≤ b x

def motion_domination : Prop :=
  ∀ {n j : ℕ}, j ≤ n → ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∃ C : ℝ, 0 ≤ C ∧
    let b := (closedBall (0 : E n) (r+s)).indicator (fun _ => C)
    Integrable b (euclideanVolume n) ∧
    Integrable (fun p : SO n × E n => b p.2)
      ((rotationHaar n).prod (euclideanVolume n)) ∧
    ∀ K L : Set (E n), K ⊆ closedBall 0 r → L ⊆ closedBall 0 s →
      ∀ (g : SO n) (x : E n),
      ‖intrinsicVolumeSet j (K ∩ (fun y => g.val y + x) '' L)‖ ≤ b x

end A056.Geometry.GIntersectionMeasurableSpec
