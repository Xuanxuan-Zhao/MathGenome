import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.OperatorForm

noncomputable section
namespace FourVolumes.EQ01.StrongEquation.Spec
open MeasureTheory Forms.Spec Triple.Spec OperatorForm.Spec Time
universe v w

def strongEquationType : Prop :=
  ∀ {V : Type v} {H : Type w}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (a : Form ℝ V V), SymmetricCoercive a →
    ∀ (T : {t : ℝ // 0 < t}) (x : V) (f : ℝ → H), MemLp f 2 (timeMeasure T) →
    ∀ p : EnergyPair ℝ V T,
      IsEnergySolution i T (fun _ => a) (fun t => j i (f t)) (i.val x) p →
      MemTimeH1 T (fun t => i.val (p.ofLp.1 t)) ∧
      ∃ (g : ℝ → H) (q : ℝ → (part i a).graph),
        MemLp g 2 (timeMeasure T) ∧ MemLp q 2 (timeMeasure T) ∧
        HasTimeDeriv T (fun t => i.val (p.ofLp.1 t)) g ∧
        ∀ᵐ t ∂timeMeasure T, (q t).val.1 = i.val (p.ofLp.1 t) ∧
          p.ofLp.2 t = j i (g t) ∧ g t + (q t).val.2 = f t

end FourVolumes.EQ01.StrongEquation.Spec
