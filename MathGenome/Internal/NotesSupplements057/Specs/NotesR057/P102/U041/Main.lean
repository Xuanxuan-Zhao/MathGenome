import MathGenome.Internal.FourierSobolev.Specs.P102.U2.CZWeakExtension

/-! R057-P1-02-041. Preservation of the given weak type constant. -/
open MeasureTheory P102.U2.CZWeak

namespace Specs.P102.U2.CZWeak

def weakBound_of_core : Prop :=
  ∀ {d : ℕ} (T : Operator d) (S : Extension d) (C : ℝ), 0 ≤ C →
    CoreBound T C → Compatible T S → MeasureContinuous S → WeakBound S C

def R057_P1_02_041 : Prop :=
  ∀ (d : ℕ) (T : Operator d) (C : ℝ), 0 ≤ C → CoreBound T C →
    ∃ S : Extension d, Compatible T S ∧ WeakBound S C ∧
      MeasureContinuous S ∧ Approximates T S ∧ UniqueWeakExtension T S ∧
      CompatibleSum T S ∧
      ∀ (g : L1 d) (hg : MemLp (g : Point d → ℂ) 2 volume) (f : L1 d)
        (t : ℝ), 0 < t →
        volume {x | t < ‖T (hg.toLp g) x - S f x‖} ≤
          ENNReal.ofReal (C / t) * ENNReal.ofReal ‖g - f‖

end Specs.P102.U2.CZWeak
