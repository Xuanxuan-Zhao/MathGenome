import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.OperatorForm
import Mathlib.Topology.ContinuousMap.Compact

namespace FourVolumes.EQ01.RealAutonomous.Spec
open Forms.Spec Triple.Spec MeasureTheory
universe u v

def solvabilityType : Prop :=
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (T : {t : ℝ // 0 < t})
    (a : Form ℝ V V) (ω α : ℝ), 0 < α →
    (∀ y, α * ‖y‖ ^ 2 ≤ a y y + ω * ‖i.val y‖ ^ 2) →
    ∀ (x : H) (f : ℝ → Antidual ℝ V), MemLp f 2 (Time.timeMeasure T) →
      ∃! p, IsEnergySolution i T (fun _ => a) f x p

def timeTraceType : Prop :=
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (T : {t : ℝ // 0 < t}),
    ∃ tr : ↥(energySpace i T) → C(Set.Icc 0 T.val, H),
      (∀ p, ∃ r, IsRepresentative i T p.val.ofLp.1 r ∧
        ∀ t : Set.Icc 0 T.val, r t = tr p t) ∧
      (∀ p r, IsRepresentative i T p.val.ofLp.1 r →
        ∀ t : Set.Icc 0 T.val, r t = tr p t) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ p q, ‖tr p - tr q‖ ≤ K *
        (‖p.val.ofLp.1 - q.val.ofLp.1‖ + ‖p.val.ofLp.2 - q.val.ofLp.2‖)

end FourVolumes.EQ01.RealAutonomous.Spec
