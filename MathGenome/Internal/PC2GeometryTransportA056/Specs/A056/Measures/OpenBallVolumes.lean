import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

open Metric
open scoped ENNReal

namespace A056.OpenBallVolumesSpec

def ω_pos : Prop := ∀ d : ℕ, 0 < ω d
def ω_lt_top : Prop := ∀ d : ℕ, ω d < ∞

def lebesgueVolume_unitBalls : Prop :=
  ∀ {d : ℕ} (x : E d), lebesgueVolume d (ball x 1 : Set (E d)) = ω d ∧
    lebesgueVolume d (closedBall x 1 : Set (E d)) = ω d

def lebesgueVolume_ball : Prop :=
  ∀ {d : ℕ} (x : E d) {r : ℝ}, 0 < r →
    lebesgueVolume d (ball x r : Set (E d)) = ω d * ENNReal.ofReal r ^ d

def lebesgueVolume_closedBall : Prop :=
  ∀ {d : ℕ} (x : E d) {r : ℝ}, 0 ≤ r →
    lebesgueVolume d (closedBall x r : Set (E d)) = ω d * ENNReal.ofReal r ^ d

def lebesgueVolume_sphere : Prop :=
  ∀ {d : ℕ} (x : E d) {r : ℝ}, 0 < r → lebesgueVolume d (sphere x r : Set (E d)) = 0

def balls_radius_zero : Prop :=
  ∀ {d : ℕ} (x : E d), ball x 0 = ∅ ∧ closedBall x 0 = {x} ∧
    lebesgueVolume d (ball x 0 : Set (E d)) = 0 ∧
    lebesgueVolume d (closedBall x 0 : Set (E d)) = if d = 0 then 1 else 0

end A056.OpenBallVolumesSpec
