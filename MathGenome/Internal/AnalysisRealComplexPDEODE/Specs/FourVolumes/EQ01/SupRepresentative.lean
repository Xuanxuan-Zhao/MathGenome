import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Translations
import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace FourVolumes.EQ01
universe u

def supRepresentativeSpec : Prop :=
  ∀ (T : {t : ℝ // 0 < t}) {Z : Type u} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (F : Set (Lp Z ∞ (Time.timeMeasure T))),
    Tendsto (Translation.supTranslationNorm T ∞ F) (𝓝[>] 0) (𝓝 0) →
    ∃ R : F → C(Icc (0 : ℝ) T.val, Z), Isometry R ∧
      ∀ u : F, (∀ᵐ t ∂(volume : Measure ℝ), ∀ ht : t ∈ Ioo 0 T.val,
        R u ⟨t, Ioo_subset_Icc_self ht⟩ = u.val t) ∧
      ∀ g : C(Icc (0 : ℝ) T.val, Z), (∀ᵐ t ∂(volume : Measure ℝ),
        ∀ ht : t ∈ Ioo 0 T.val, g ⟨t, Ioo_subset_Icc_self ht⟩ = u.val t) → g = R u

end FourVolumes.EQ01
