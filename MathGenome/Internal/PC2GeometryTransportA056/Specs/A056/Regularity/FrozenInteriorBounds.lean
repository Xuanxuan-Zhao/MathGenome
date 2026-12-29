import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.HarmonicKernel

noncomputable section
open MeasureTheory Metric
open scoped ContDiff InnerProductSpace
namespace A056.FrozenInteriorBoundsSpec
open Disk

def grad {m : ℕ} (v : E m → ℝ) (x : E m) : E m :=
  WithLp.toLp 2 (fun i => partialD v i x)

def row {m : ℕ} {D : Disk m} (w : D.Pair 1) (x : E m) : E m :=
  WithLp.toLp 2 (fun i => w.snd x i 0)

/-- Pointwise on the half disk. Quantifying over every constant b gives
the infimum estimate with the very same uniform constant. -/
def bounds : Prop :=
  ∀ (m : ℕ) (a B : ℝ), 0 < a → 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Disk m) (A : E m →L[ℝ] E m),
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) →
      (∀ x, a * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) →
      (∀ x, ⟪A x, x⟫_ℝ ≤ B * ‖x‖ ^ 2) →
      ∀ w : D.Pair 1, D.SolvesDiv (fun _ => A) (fun _ => 0) w →
      ∃ v : E m → ℝ, ContDiffOn ℝ ∞ v D.domain ∧
        (fun x => w.fst x 0) =ᵐ[D.measure] v ∧ row w =ᵐ[D.measure] grad v ∧
        ∀ x ∈ ball D.center (D.radius / 2),
          ‖grad v x‖ ^ 2 ≤ C / D.radius ^ m * (∫ y, ‖row w y‖ ^ 2 ∂D.measure) ∧
          ∀ b : E m, (∑ i : Fin m, ‖grad (partialD v i) x‖ ^ 2) ≤
            C / D.radius ^ (m + 2) * (∫ y, ‖row w y - b‖ ^ 2 ∂D.measure)

end A056.FrozenInteriorBoundsSpec
