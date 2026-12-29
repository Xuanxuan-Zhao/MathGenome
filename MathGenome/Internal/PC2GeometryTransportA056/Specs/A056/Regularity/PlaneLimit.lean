import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData

open MeasureTheory Filter Metric
namespace A056.PlaneLimitSpec

def planeLimit : Prop :=
  ∀ {N m : ℕ} (P : G N m) (v : ℕ → Varifold (ball (0 : E N) 1) m)
    (H : ℕ → ↥(ball (0 : E N) 1) → E N) (e : ℕ → ℝ),
    Tendsto e atTop (nhds 0) → (∀ i, (v i).UnitScale P (H i) (e i)) →
    VaguelyConverges atTop (fun i => (v i).weight)
      ((unitPlaneVarifold (ball (0 : E N) 1) 0 P).map Prod.fst)

end A056.PlaneLimitSpec
