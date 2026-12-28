import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D02_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Obstacle
import MathGenome.Internal.VariationalMethods.VariationalNotes.Flux.ObstacleDistribution

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.D02_06
open FourVolumeAnalysis.AN17.Obstacle

theorem poissonObstacle : Spec.PoissonObstacle := by
  intro n Ω hΩ f ψ
  have hm : AEMeasurable (Flux.scalarValue Ω ψ) (domainMeasure Ω) :=
    (Lp.stronglyMeasurable (Flux.scalarValue Ω ψ)).aemeasurable
  have hne : (Flux.obstacleSet Ω (Flux.scalarValue Ω ψ)).Nonempty :=
    ⟨ψ, by simp [Flux.obstacleSet]⟩
  obtain ⟨unique, variational, inactive⟩ :=
    Flux.obstacle_full Ω hΩ f (Flux.scalarValue Ω ψ) hm hne
  refine ⟨unique, ?_⟩
  intro u hu
  have residual (v : H1Zero Ω 1) :
      (negLaplacian Ω u - f) v = Flux.dirichletPairing Ω u v - f v :=
    congrArg (fun a => a - f v) ((hilbertMatch Ω).2.1 u v)
  constructor
  · refine (variational u hu).trans (Iff.trans ?_
      (criterion Ω Exponent.two ψ u hu (negLaplacian Ω u - f)))
    constructor
    · intro h v hv
      rw [residual]
      exact sub_nonneg.mpr (h v hv)
    · intro h v hv
      exact sub_nonneg.mp ((residual (v - u)) ▸ h v hv :
        0 ≤ Flux.dirichletPairing Ω u (v - u) - f (v - u))
  · intro hmin U Ψ hU hΨ huU hψΨ
    obtain ⟨hop, heq⟩ := (inactive u hu hmin).2 U Ψ hU hΨ huU hψΨ
    refine ⟨hop, ?_⟩
    intro φ hs
    obtain ⟨v, hv, hvuniq⟩ := Flux.WeakDivergence.test_class_exists_unique Ω Exponent.two φ
    exact ⟨v, ⟨hv, (residual v).trans (heq φ v hv hs)⟩, fun w hw => hvuniq w hw.1⟩

end FourVolumeAnalysis.AN17.D02_06
