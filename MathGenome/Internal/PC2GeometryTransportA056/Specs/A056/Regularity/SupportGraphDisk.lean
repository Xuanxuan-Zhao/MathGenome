import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData

open MeasureTheory Metric
namespace A056.Varifold.SupportGraphDiskSpec

def supportGraphDisk : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m < N →
    ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≤ δ →
    ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (F : ↥(ball (0 : E N) 1) → E N), V.UnitScale P F ε →
      V.ambientWeight.restrict (ball 0 (1/128)) =
        (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)) ∧
      (∀ M θ T, V.Represents M θ T →
        ∀ᵐ x ∂V.weight, x.val ∈ ball 0 (1/128) → θ x = 1) ∧
      ∃ f : planeSubspace P → ↥(planeSubspace P)ᗮ,
        LipschitzWith (Real.toNNReal l) f ∧ f 0 = 0 ∧
        V.relativeSupport ∩ ball 0 (1/128) ⊆
          (fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P (1/128) ∧
        (fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P ((1/128)/8) ⊆
          V.relativeSupport ∩ ball 0 (1/128)

end A056.Varifold.SupportGraphDiskSpec
