import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData

open MeasureTheory Set Filter Topology
open scoped CompactlySupported
namespace A056.MinimizerBlowupSpec

/-- The center belongs to the relative support. Both weak limits use the same
subsequence as the local indicator limit, with ambient compact tests. -/
def statement : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {U s : Set (E (m+1))}, MinimizesPerimeter U s →
    ∀ (V : Varifold U m), V.IsUnitBoundary s →
    ∀ x : U, x ∈ V.M → ∀ r : ℕ → ℝ, ∀ hr : ∀ j, 0 < r j,
    Antitone r → Tendsto r atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (F : Set (E (m+1))) (B : Varifold (univ : Set (E (m+1))) m),
      StrictMono φ ∧ GloballyMinimizesPerimeter F ∧ IsSetCone F ∧
      B.IsUnitBoundary F ∧ B.val ≠ 0 ∧
      TendstoL1Loc univ (fun j => characteristic (η x.val (r (φ j)) '' s))
        (characteristic F) ∧
      A056.VaguelyConverges atTop (fun j => blowUp m V.ambientWeight x.val (r (φ j)))
        B.ambientWeight ∧
      ∀ f : C_c(E (m+1) × G (m+1) m, ℝ),
        Tendsto (fun j => ∫ z, f (z.1.val, z.2) ∂V.rescale x.val (r (φ j)) (hr (φ j)))
          atTop (𝓝 (∫ z, f (z.1.val, z.2) ∂B.val))

end A056.MinimizerBlowupSpec
