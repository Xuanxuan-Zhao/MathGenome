import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.RealAutonomous
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_01

namespace FourVolumes.EQ01.D02_04.Spec
open Forms.Spec Triple.Spec Evolution.Expected MeasureTheory ExpandedFA.Semigroups
universe u v

def energyMildType : Prop :=
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (T : {t : ℝ // 0 < t})
    (a : Form ℝ V V) (ω α : ℝ), 0 < α →
    (∀ y, α * ‖y‖ ^ 2 ≤ a y y + ω * ‖i.val y‖ ^ 2) →
    ∀ (x : H) (f : ℝ → H),
    (∃ S : C0Semigroup ℝ H, GeneratorValue S = -OperatorForm.Spec.part i a) ∧
    (MemLp f 2 (Time.timeMeasure T) →
      ∃! p, IsEnergySolution i T (fun _ => a) (j i ∘ f) x p) ∧
    ((MemLp f 2 (Time.timeMeasure T) ∨ Integrable f (Time.timeMeasure T)) →
      ∀ S : C0Semigroup ℝ H, GeneratorValue S = -OperatorForm.Spec.part i a →
      ∀ p, IsEnergySolution i T (fun _ => a) (j i ∘ f) x p →
      ∀ r, IsRepresentative i T p.ofLp.1 r →
        IsMildSolutionValue S ⟨T.val, T.property.le⟩ x f r)

end FourVolumes.EQ01.D02_04.Spec
