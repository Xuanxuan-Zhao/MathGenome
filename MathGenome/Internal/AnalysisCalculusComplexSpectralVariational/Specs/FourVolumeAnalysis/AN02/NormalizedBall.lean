import Mathlib.Analysis.Normed.Operator.Basic

noncomputable section
namespace FourVolumeAnalysis.AN02

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def normalizedDist (A : X ≃L[ℝ] Y) (y w : Y) : ℝ := ‖A.symm (y - w)‖

def NormalizedOn (A : X ≃L[ℝ] Y) (F : X → Y) (S : Set X) (q : ℝ) : Prop :=
  0 ≤ q ∧ q < 1 ∧ ∀ x ∈ S, ∀ z ∈ S,
    ‖A.symm (F x - F z) - (x - z)‖ ≤ q * ‖x - z‖

namespace Expected

def distType :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y], (X ≃L[ℝ] Y) → Y → Y → ℝ
def conditionType :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y], (X ≃L[ℝ] Y) → (X → Y) → Set X → ℝ → Prop

def topology : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y],
  ∀ A : X ≃L[ℝ] Y, ∃ m : MetricSpace Y,
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Y) ∧
    m.dist = normalizedDist A

def bounds : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y],
  ∀ (A : X ≃L[ℝ] Y) (F : X → Y) (S : Set X) (q : ℝ), NormalizedOn A F S q →
    ∀ x ∈ S, ∀ z ∈ S,
      (1 - q) * ‖x - z‖ ≤ normalizedDist A (F x) (F z) ∧
      normalizedDist A (F x) (F z) ≤ (1 + q) * ‖x - z‖

def injectiveOn : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y],
  ∀ (A : X ≃L[ℝ] Y) (F : X → Y) (S : Set X) (q : ℝ), NormalizedOn A F S q →
    Set.InjOn F S

def inverse : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y],
  ∀ (A : X ≃L[ℝ] Y) (F : X → Y) (S : Set X) (q : ℝ), NormalizedOn A F S q →
    ∃ G : Y → X, Set.MapsTo G (F '' S) S ∧ Set.InvOn G F S (F '' S) ∧
      ∀ y ∈ F '' S, ∀ w ∈ F '' S,
        ‖G y - G w‖ ≤ (1 - q)⁻¹ * normalizedDist A y w

end Expected
end FourVolumeAnalysis.AN02
