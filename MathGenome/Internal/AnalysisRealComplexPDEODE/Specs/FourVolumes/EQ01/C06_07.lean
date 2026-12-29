import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Ehrling
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.IntervalNets
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SupRepresentative

open MeasureTheory Set
open scoped ENNReal
namespace FourVolumes.EQ01.Criterion
universe u v w

def inequality : Prop := ehrlingType.{u,v,w}

def sufficient : Prop := Nets.compactType.{u}

def continuousFamily : Prop :=
  ∀ (T : {t : ℝ // 0 < t}) {Z : Type u} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (F : Set (Lp Z ∞ (Time.timeMeasure T))),
    Nets.Interior T ∞ F → Nets.Small T ∞ F →
    ∃ R : F → C(Icc (0 : ℝ) T.val, Z), IsCompact (closure (range R)) ∧
      ∀ u : F, ∀ᵐ t ∂(volume : Measure ℝ), ∀ ht : t ∈ Ioo 0 T.val,
        R u ⟨t, Ioo_subset_Icc_self ht⟩ = u.val t

def necessary : Prop :=
  ∀ (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (F : Set (Lp Z p (Time.timeMeasure T))), p ≠ ∞ → IsCompact (closure F) →
    Nets.Interior T p F ∧ Nets.Small T p F

end FourVolumes.EQ01.Criterion
