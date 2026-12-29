import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DualGeneration

namespace FourVolumes.EQ01.D02_09.Spec
open Forms.Spec Triple.Spec OperatorForm.Spec MeasureTheory ExpandedFA.Semigroups
universe u v

/-- The equivalent Hilbert norm is F ↦ ‖e F‖. The semigroup acts on the
original dual, so the variation-of-constants formula uses its Bochner integral. -/
def roughOrbit : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (a : Form ℝ V V), SymmetricCoercive a →
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℝ X)
      (_ : CompleteSpace X) (e : Antidual ℝ V ≃L[ℝ] X)
      (S : C0Semigroup ℝ (Antidual ℝ V)),
      (∀ t F, ‖e (S.operators t F)‖ ≤ ‖e F‖) ∧
      (∀ F K, (F, K) ∈ (Evolution.Expected.GeneratorValue S).graph ↔
        ∃ v, J i v = F ∧ -a v = K) ∧
      ∀ (T : {t : ℝ // 0 < t}) (x : H) (f : ℝ → Antidual ℝ V),
        MemLp f 2 (Time.timeMeasure T) →
        (∃! p, IsEnergySolution i T (fun _ => a) f x p) ∧
        ∀ p, IsEnergySolution i T (fun _ => a) f x p →
          ∃ r, IsRepresentative i T p.ofLp.1 r ∧ r 0 = x ∧
            Evolution.Expected.IsMildSolutionValue S ⟨T.val, T.property.le⟩
              (j i x) f (fun t => j i (r t))

end FourVolumes.EQ01.D02_09.Spec
