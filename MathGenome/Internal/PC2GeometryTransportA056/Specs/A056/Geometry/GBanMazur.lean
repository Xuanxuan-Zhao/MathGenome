import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GGaugeBody
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_DEF

noncomputable section
open scoped Pointwise
open JointAnalysis.AN08
namespace A056.Geometry

def linearBodyDistance {n : ℕ} (K L : Set (E n)) : ℝ :=
  sInf {a : ℝ | 1 ≤ a ∧ ∃ T : E n ≃ₗ[ℝ] E n, K ⊆ T '' L ∧ T '' L ⊆ a • K}

namespace GBanMazurSpec

def distanceType := ∀ {n : ℕ}, Set (E n) → Set (E n) → ℝ
def distanceValue {n : ℕ} (K L : Set (E n)) : ℝ :=
  sInf {a : ℝ | 1 ≤ a ∧ ∃ T : E n ≃ₗ[ℝ] E n, K ⊆ T '' L ∧ T '' L ⊆ a • K}

def symmetricFull {n : ℕ} (K : ConvexBody (E n)) : Prop :=
  (interior (K : Set (E n))).Nonempty ∧ (K : Set (E n)) = -(K : Set (E n))

def distance_eq : Prop :=
  ∀ {n : ℕ} [NeZero n] (K L : ConvexBody (E n)), symmetricFull K → symmetricFull L →
    ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗ[ℝ] E n) (f : Y ≃ₗ[ℝ] E n),
      (∀ x, ‖x‖ = gauge K (e x)) → (∀ y, ‖y‖ = gauge L (f y)) →
      linearBodyDistance (n := n) K L = BM.distance ℝ X Y ∧
      ∃ S : X ≃L[ℝ] Y, ‖S.toContinuousLinearMap‖ = 1 ∧
        ‖S.symm.toContinuousLinearMap‖ = linearBodyDistance (n := n) K L

def distance_attained : Prop :=
  ∀ {n : ℕ} [NeZero n] (K L : ConvexBody (E n)), symmetricFull K → symmetricFull L →
    1 ≤ linearBodyDistance (n := n) K L ∧ ∃ T : E n ≃ₗ[ℝ] E n,
      (K : Set (E n)) ⊆ T '' L ∧ T '' (L : Set (E n)) ⊆ linearBodyDistance (n := n) K L • (K : Set (E n))

def distance_comm : Prop :=
  ∀ {n : ℕ} [NeZero n] (K L : ConvexBody (E n)), symmetricFull K → symmetricFull L →
    linearBodyDistance (n := n) K L = linearBodyDistance (n := n) L K

def distance_triangle : Prop :=
  ∀ {n : ℕ} [NeZero n] (K L M : ConvexBody (E n)),
    symmetricFull K → symmetricFull L → symmetricFull M →
    linearBodyDistance (n := n) K M ≤ linearBodyDistance (n := n) K L * linearBodyDistance (n := n) L M

def distance_coordinates : Prop :=
  ∀ {n : ℕ} (K L : Set (E n)) (A B : E n ≃ₗ[ℝ] E n),
    linearBodyDistance (A '' K) (B '' L) = linearBodyDistance K L

end GBanMazurSpec
end A056.Geometry
