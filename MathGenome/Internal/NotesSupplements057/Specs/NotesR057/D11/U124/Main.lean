import MathGenome.Internal.RealAnalysis.D11.Ch10.FiniteMeasureInclusion
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory
open scoped ENNReal
open Specs.D11.Ch10.QuotientConstruction
open D11.Ch10.FiniteMeasureInclusion

namespace Specs.NotesR057.D11.U124

local notation "δ" => Measure.dirac ()

/-- R057-D11-124. A simultaneous identification for all exponents. -/
def onePoint : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜],
  ∃ E : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], QuotientLp (𝕜 := 𝕜) δ p ≃ₗᵢ[𝕜] 𝕜,
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Raw (𝕜 := 𝕜) δ p),
      E p (classOf f) = f.val ()) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : 𝕜),
      (E p).symm c = classOf (μ := δ) (p := p)
        ⟨fun _ => c, measurable_const, memLp_const c⟩) ∧
    ∀ (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpq : p < q),
      letI : Fact (1 ≤ p) := ⟨hp⟩
      letI : Fact (1 ≤ q) := ⟨hp.trans hpq.le⟩
      let i := inclusion (𝕜 := 𝕜) δ p q (measure_lt_top _ _) hpq.le
      (∀ x, E p (i x) = E q x) ∧ Function.Surjective i ∧ Isometry i

end Specs.NotesR057.D11.U124
