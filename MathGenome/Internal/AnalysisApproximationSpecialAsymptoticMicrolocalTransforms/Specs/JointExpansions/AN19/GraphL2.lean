import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LocalMapping

open TopologicalSpace MeasureTheory
namespace JointExpansions.AN19.GraphL2
open SobolevCore

/-- Local half-density coordinates, with tests extended by zero.
Equal dimensions and the Bolker hypotheses suffice, including for
canonical graphs. Each phase patch has compact base projections. -/
def Expected.bounded : Prop :=
  ∀ {n r : ℕ} {X Y : Opens (E n)} (F : Bolker.Family Y X r)
    (C : Set (Bolker.Rel n n)), Bolker.Hyp F C 0 →
    ∃ (T : FioLimits.Op Y X) (A : Hilbert n →L[ℂ] Hilbert n),
      ∀ u : TestSpace X,
        (∀ v, FioLimits.pair v (T u) = ∑ j, phaseAction (F.P j).K u v) ∧
        ∀ g : Hilbert n, ⇑g =ᵐ[volume] ⇑u → ⇑(A g) =ᵐ[volume] ⇑(T u)

end JointExpansions.AN19.GraphL2
