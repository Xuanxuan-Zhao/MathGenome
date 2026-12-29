import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_CAMPANATO

open MeasureTheory Metric Set
open scoped NNReal MeasureTheory

namespace A056.HolderGradientSpec
open Disk

/-- Local Sobolev data in coordinates as in Disk.W12, with scalars encoded by q = 1. -/
def holderGradient : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (f : E m → E q) (G : E m → Jacobian m q)
    (α : ℝ≥0), 0 < α → α < 1 →
    (∀ K : Set (E m), IsCompact K → K ⊆ D.domain → MemLp f 2 (volume.restrict K)) →
    (∀ K : Set (E m), IsCompact K → K ⊆ D.domain → MemLp G 2 (volume.restrict K)) →
    (∀ (i : Fin m) (j : Fin q) (φ : E m → ℝ), D.IsTest φ →
      (∫ x, f x j * partialD φ i x ∂D.measure) = -(∫ x, G x i j * φ x ∂D.measure)) →
    (∀ B : Disk m, closure B.domain ⊆ D.domain →
      ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧ ∀ y ∈ B.domain, ∀ r : ℝ, 0 < r → r < δ →
        ball y r ⊆ D.domain →
        (∫ x in ball y r, ‖G x - (⨍ z in ball y r, G z)‖ ^ 2) ≤
          A * r ^ ((m : ℝ) + 2 * (α : ℝ))) →
    ∃ u : E m → E q, u =ᵐ[D.measure] f ∧ D.LocalHolder 1 α u ∧
      jacobian u =ᵐ[D.measure] G ∧ D.LocalHolder 0 α (jacobian u) ∧
      (ContinuousOn f D.domain → EqOn f u D.domain ∧ D.LocalHolder 1 α f ∧
        EqOn (jacobian f) (jacobian u) D.domain)

end A056.HolderGradientSpec
