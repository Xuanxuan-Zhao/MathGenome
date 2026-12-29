import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldTangent

open MeasureTheory Filter Metric
open scoped Topology ENNReal CompactlySupported
namespace A056.DiagonalPlaneSpec

set_option maxHeartbeats 1200000 in
def diagonal : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} {V : Varifold U m} {M : Set (E N)}
    {θ : U → ℝ} {T : E N → G N m}
    (v : ℕ → Varifold U m) (σ : ℕ → Measure U) (ν : Measure U),
    1 ≤ m → V.Represents M θ T → (∀ i, (v i).IsIntegral) →
    Varifold.WeaklyConverges atTop v V →
    (∀ K : Set U, IsCompact K → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, (v i).weight K ≤ C) →
    (∀ i, (v i).HasFirstVariationNorm (σ i)) → IsRadon ν →
    VaguelyConverges atTop σ ν →
    ∀ᵐ a ∂V.weight, ∃ (r : ℕ → ℝ) (j : ℕ → ℕ) (hr : ∀ i, 0 < r i)
      (W : ∀ i : ℕ, Varifold (η a.val (r i) '' U) m)
      (τ : ∀ i : ℕ, Measure ↥(η a.val (r i) '' U)),
      StrictAnti r ∧ Tendsto r atTop (𝓝[>] 0) ∧ StrictMono j ∧
      (∀ i, (W i).val = (v (j i)).rescale a.val (r i) (hr i) ∧
        (W i).IsIntegral ∧ (W i).HasFirstVariationNorm (τ i)) ∧
      (∀ φ : C_c(E N × G N m, ℝ),
        Tendsto (fun i => ∫ z, φ (z.1.val, z.2) ∂(W i).val) atTop
          (𝓝 (θ a * ∫ y, φ (y, T a.val)
            ∂(H m).restrict (planeSubspace (T a.val) : Set (E N))))) ∧
      ∀ R : ℝ, Tendsto (fun i => τ i (Subtype.val ⁻¹' ball (0 : E N) R)) atTop (𝓝 0)

end A056.DiagonalPlaneSpec
