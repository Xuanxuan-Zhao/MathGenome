import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.StrongEquation

namespace FourVolumes.EQ01.D02_08.Spec
open MeasureTheory Forms.Spec Triple.Spec OperatorForm.Spec Time
universe v w

/-- The graph-valued path records both the domain element and its image under B.
The continuous lift agrees with every continuous pivot representative. -/
def strongRegularityType : Prop :=
  ∀ {V : Type v} {H : Type w}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (a : Form ℝ V V), SymmetricCoercive a →
    ∀ (T : {t : ℝ // 0 < t}) (x : V) (f : ℝ → H), MemLp f 2 (timeMeasure T) →
    (∃! p, IsEnergySolution i T (fun _ => a) (fun t => j i (f t)) (i.val x) p) ∧
    ∀ p : EnergyPair ℝ V T,
      IsEnergySolution i T (fun _ => a) (fun t => j i (f t)) (i.val x) p →
      MemTimeH1 T (fun t => i.val (p.ofLp.1 t)) ∧
      ∃ (g : ℝ → H) (q : ℝ → (part i a).graph) (r : ℝ → V),
        MemLp g 2 (timeMeasure T) ∧ MemLp q 2 (timeMeasure T) ∧
        HasTimeDeriv T (fun t => i.val (p.ofLp.1 t)) g ∧
        (∀ᵐ t ∂timeMeasure T, (q t).val.1 = i.val (p.ofLp.1 t) ∧
          p.ofLp.2 t = j i (g t) ∧ g t + (q t).val.2 = f t ∧ r t = p.ofLp.1 t) ∧
        ContinuousOn r (Set.Icc 0 T.val) ∧ r 0 = x ∧
        ∀ u, IsRepresentative i T p.ofLp.1 u →
          ∀ t ∈ Set.Icc 0 T.val, i.val (r t) = u t

end FourVolumes.EQ01.D02_08.Spec
