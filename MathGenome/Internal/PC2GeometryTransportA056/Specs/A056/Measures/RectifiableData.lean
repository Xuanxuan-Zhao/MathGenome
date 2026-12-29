import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData

noncomputable section
open Filter
open scoped ENNReal NNReal Topology

namespace A056

/-- Each chart has its own arbitrary domain and Lipschitz bound. -/
def CountablyRectifiable {n : ℕ} (m : ℕ) (S : Set (E n)) : Prop :=
  ∃ (D : ℕ → Set (E m)) (f : ℕ → E m → E n),
    (∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (f i) (D i)) ∧
    H m (S \ ⋃ i, f i '' D i) = 0

def PurelyUnrectifiable {n : ℕ} (m : ℕ) (S : Set (E n)) : Prop :=
  ∀ T : Set (E n), CountablyRectifiable m T → H m (S ∩ T) = 0

/-- Outer mass outside each cone, with the vertex excluded from the error. -/
def HasApproxTangent {n m : ℕ} (S : Set (E n)) (x : E n) (P : G n m) : Prop :=
  0 < setUpperDensity m S x ∧ ∀ a : ℝ, 0 < a →
    Tendsto (fun r : ℝ => (ENNReal.ofReal r ^ m)⁻¹ *
      H m ((S ∩ Metric.ball x r) \ (X x P a ∪ {x}))) (𝓝[>] 0) (𝓝 0)

/-- On a σ-finite set a common field gives the approximate tangent a.e.
on each piece of a countable finite-mass cover, hence agrees on overlaps. -/
def HasChartTangents {n m : ℕ} (S : Set (E n)) (T : E n → G n m) : Prop :=
  ∃ D : ℕ → Set (E n), H m (S \ ⋃ i, D i) = 0 ∧
    ∀ i, D i ⊆ S ∧ H m (D i) < ⊤ ∧
      H m {x ∈ D i | ¬ HasApproxTangent (D i) x (T x)} = 0

def HasApproxTangent.zeroPlane (n : ℕ) : G n 0 :=
  ⟨(⊥ : Submodule ℝ (E n)).starProjection, isStarProjection_starProjection,
    by rw [Submodule.range_starProjection, finrank_bot]⟩

namespace RectifiableDataSpec

def CountablyRectifiableType := ∀ {n : ℕ}, ℕ → Set (E n) → Prop
def CountablyRectifiableValue : CountablyRectifiableType := @A056.CountablyRectifiable

def PurelyUnrectifiableType := ∀ {n : ℕ}, ℕ → Set (E n) → Prop
def PurelyUnrectifiableValue : PurelyUnrectifiableType := @A056.PurelyUnrectifiable

def HasApproxTangentType := ∀ {n m : ℕ}, Set (E n) → E n → G n m → Prop
def HasApproxTangentValue : HasApproxTangentType := @A056.HasApproxTangent

def HasChartTangentsType := ∀ {n m : ℕ}, Set (E n) → (E n → G n m) → Prop
def HasChartTangentsValue : HasChartTangentsType := @A056.HasChartTangents

def zeroPlaneType := (n : ℕ) → G n 0
def zeroPlaneValue : zeroPlaneType := A056.HasApproxTangent.zeroPlane

def hasApproxTangent_isolated : Prop :=
  ∀ {n : ℕ} {S : Set (E n)} {x : E n} {δ : ℝ}, 0 < δ →
    S ∩ Metric.ball x δ = {x} → HasApproxTangent S x (HasApproxTangent.zeroPlane n)

end RectifiableDataSpec
end A056
