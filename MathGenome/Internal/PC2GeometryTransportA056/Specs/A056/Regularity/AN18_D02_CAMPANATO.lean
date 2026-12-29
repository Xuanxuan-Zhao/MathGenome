import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData
import Mathlib.MeasureTheory.Integral.Average

open MeasureTheory Metric Set
open scoped NNReal MeasureTheory

namespace A056.CampanatoSpec

def campanato : Prop :=
  ∀ {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (D : Disk m) (v : E m → F) (α : ℝ≥0), 0 < α → α < 1 →
    (∀ K : Set (E m), IsCompact K → K ⊆ D.domain → MemLp v 2 (volume.restrict K)) →
    (∀ B : Disk m, closure B.domain ⊆ D.domain →
      ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧ ∀ y ∈ B.domain, ∀ r : ℝ, 0 < r → r < δ →
        ball y r ⊆ D.domain →
        (∫ x in ball y r, ‖v x - (⨍ z in ball y r, v z)‖ ^ 2) ≤
          A * r ^ ((m : ℝ) + 2 * (α : ℝ))) →
    ∃ u : E m → F, u =ᵐ[D.measure] v ∧ D.LocalHolder 0 α u ∧
      (∀ w : E m → F, ContinuousOn w D.domain → w =ᵐ[D.measure] v → EqOn w u D.domain) ∧
      ∀ B : Disk m, closure B.domain ⊆ D.domain →
        ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ y ∈ B.domain, ∀ r : ℝ, 0 < r → r < δ →
          dist (u y) (⨍ z in ball y r, v z) ≤ C * r ^ (α : ℝ)

end A056.CampanatoSpec
