import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.OperatorForm
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution

namespace FourVolumes.EQ01.DualGeneration.Spec
open Forms.Spec Triple.Spec OperatorForm.Spec ExpandedFA.Semigroups
universe u v

/-- The star norm on the dual is pulled back from X along e. The last
condition identifies the entire generator in the original dual topology. -/
def generation : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (a : Form ℝ V V), SymmetricCoercive a →
    ∃ (A : V ≃L[ℝ] Antidual ℝ V), (∀ v, A v = a v) ∧
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℝ X)
      (_ : CompleteSpace X) (e : Antidual ℝ V ≃L[ℝ] X),
      (∀ F K, inner ℝ (e F) (e K) = F (A.symm K)) ∧
      DenseRange (J i) ∧
      (∀ v, inner ℝ (e (J i v)) (e (-a v)) ≤ 0) ∧
      Function.Surjective (J i + a) ∧
      ∃ S : C0Semigroup ℝ (Antidual ℝ V),
        (∀ t F, ‖e (S.operators t F)‖ ≤ ‖e F‖) ∧
        ∀ F K, (F, K) ∈ (Evolution.Expected.GeneratorValue S).graph ↔
          ∃ v, J i v = F ∧ -a v = K
end FourVolumes.EQ01.DualGeneration.Spec
