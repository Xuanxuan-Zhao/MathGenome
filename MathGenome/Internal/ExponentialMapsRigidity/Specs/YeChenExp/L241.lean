import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordChart
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnDef

/-! Lemma 24.1, overlap at the scale of consecutive records. -/

namespace Specs.YeChenExp.L241

/-- The record-scale estimates yield the two-return data on the entire plane.
Only the nonzero exponential parameter and the periodic-point part of the
standing hypotheses are needed. The centers and scales may vary with the index. -/
def recordScaleOverlap_type : Prop :=
  ∀ {ι : Type} (U : Ultrafilter ι) (c : ℂ) (α β : ℝ)
    (r s : ι → ℝ) (w ξ : ι → ℂ) (βrow : ι → ℝ) (p T : ι → ℕ) (yT : ι → ℂ),
    c ≠ 0 → (∀ n z, Exp.PeriodicPoint c n z → Exp.Repelling c n z) →
    LRecordChart.RecordChartHypotheses U.toFilter c α β r s w ξ βrow p T yT →
    CReturnDef.ReturnData U (Exp.f c) Set.univ
      (fun i => LRecordChart.recordChart (r i) (s i) (w i) (ξ i))
      p (fun i => T i - p i) 1 (1 + β)

end Specs.YeChenExp.L241
