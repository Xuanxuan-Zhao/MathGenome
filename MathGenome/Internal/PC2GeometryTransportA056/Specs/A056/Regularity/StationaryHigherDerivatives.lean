import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.StationaryGraphEquation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_LINEAR_HOELDER

noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology InnerProductSpace
namespace A056.StationaryGraph
variable {m : ℕ}

/-- Directions are applied from right to left. -/
def partials (u : E m → ℝ) : List (Fin m) → E m → ℝ
  | [] => u
  | i :: l => Disk.partialD (partials u l) i

/-- The first differentiation has zero forcing. At each further step
differentiate the old forcing and subtract the coefficient derivative
applied to the old gradient. Thus for length k ≥ 1 only orders ≤ k enter. -/
def forcing (u : E m → ℝ) : List (Fin m) → E m → E m
  | [] => 0
  | [_] => 0
  | i :: j :: l => fun x => Disk.partialD (forcing u (j :: l)) i x -
      Disk.partialD (matrixField u) i x (grad (partials u (j :: l)) x)

def differentiatedSpec : Prop :=
  ∀ {m : ℕ} (D : Disk m) (u : E m → ℝ) (l : List (Fin m)) (ρ : ℝ≥0),
    1 ≤ l.length → 0 < ρ → ρ < 1 → D.LocalHolder (l.length + 1) ρ u →
    WeakEquation D u →
    let w := partials u l
    let A := matrixField u
    let F := forcing u l
    D.LocalHolder 1 ρ F ∧
    (∀ φ : E m → ℝ, D.IsTest φ →
      (∫ x, ⟪A x (grad w x), grad φ x⟫_ℝ ∂D.measure) =
      (∫ x, ⟪F x, grad φ x⟫_ℝ ∂D.measure)) ∧
    ∀ (i : Fin m) (B : Disk m), closure B.domain ⊆ D.domain →
      (∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[≠] 0, ∃ v : B.Pair 1, v ∈ B.W12 1 ∧ ‖v‖ ≤ C ∧
        (fun x => v.fst x 0) =ᵐ[B.measure] (fun x =>
          h⁻¹ * (w (x + h • EuclideanSpace.single i 1) - w x))) ∧
      ∃ v : B.Pair 1, (fun x => v.fst x 0) =ᵐ[B.measure] Disk.partialD w i ∧
        B.SolvesDiv A (fun x => Disk.partialD F i x - Disk.partialD A i x (grad w x)) v

def higherDerivativesSpec : Prop :=
  ∀ {m : ℕ} (D : Disk m) (u : E m → ℝ) (k : ℕ) (ρ : ℝ≥0),
    1 ≤ k → 0 < ρ → ρ < 1 → D.LocalHolder (k + 1) ρ u → WeakEquation D u →
    ∀ β : ℝ≥0, 0 < β → β < ρ → D.LocalHolder (k + 2) β u

end A056.StationaryGraph
