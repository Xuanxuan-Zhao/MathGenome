import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphMatchData

noncomputable section
open Filter Topology MeasureTheory
namespace JointExpansions.AN19.GraphMatchLimit
open GraphMatchData

def Expected.limit : Prop :=
  ∀ {n N M : ℕ}, 0 < N → 0 < M → ∀ (P : Global n N) (Q : Global n M)
    (d : Data P Q), NondegeneratePhase d.S d.phase →
    ∃ K : RectangleTest (n := n) (m := n) ⊤ ⊤ →L[ℂ] ℂ,
      productPhaseKernel ⊤ ⊤ d.S d.phase (P.order + Q.order) d.amp K ∧
      ∀ α β, FrequencyCutoff α → FrequencyCutoff β →
        ∀ u v : TestSpace (n := n) ⊤,
          Tendsto (fun j => ∫ z, d.matched α β j z * productTest v u z)
            atTop (𝓝 (phaseAction K u v))

end JointExpansions.AN19.GraphMatchLimit
