import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBanMazur

noncomputable section
open scoped Pointwise
universe u
namespace A056.Geometry

def centeredSet {n : ℕ} (K : Set (E n)) (x : E n) : Set (E n) :=
  (fun z => z - x) '' K

def affineFactors {n : ℕ} (K L : Set (E n)) : Set ℝ :=
  {a | 1 ≤ a ∧ ∃ x ∈ interior K, ∃ y ∈ interior L, ∃ T : E n ≃ₗ[ℝ] E n,
    centeredSet K x ⊆ T '' centeredSet L y ∧
    T '' centeredSet L y ⊆ a • centeredSet K x}

def affineBodyDistance {n : ℕ} (K L : Set (E n)) : ℝ :=
  sInf (affineFactors K L)

namespace D02_01Spec

def distanceType := ∀ {n : ℕ}, Set (E n) → Set (E n) → ℝ

def distanceValue {n : ℕ} (K L : Set (E n)) : ℝ :=
  sInf {a : ℝ | 1 ≤ a ∧ ∃ x ∈ interior K, ∃ y ∈ interior L, ∃ T : E n ≃ₗ[ℝ] E n,
    ((fun z => z - x) '' K) ⊆ T '' ((fun z => z - y) '' L) ∧
    T '' ((fun z => z - y) '' L) ⊆ a • ((fun z => z - x) '' K)}

def coordinates : Prop :=
  ∀ {n : ℕ} (K L : Set (E n)) (A B : E n ≃ᵃ[ℝ] E n),
    affineBodyDistance (A '' K) (B '' L) = affineBodyDistance K L

def result : Prop :=
  GGaugeBodySpec.gauge_body ∧ GGaugeBodySpec.gauge_norm_iff ∧
  GGaugeBodySpec.gauge_dual.{u} ∧ GGaugeBodySpec.realize_norm.{u} ∧
  GBanMazurSpec.distance_eq ∧ GBanMazurSpec.distance_coordinates ∧
  coordinates ∧ GBanMazurSpec.distance_comm ∧ GBanMazurSpec.distance_attained ∧
  GBanMazurSpec.distance_triangle

end D02_01Spec
end A056.Geometry
