import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Translations

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace FourVolumes.EQ01.Nets
universe u
variable (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  (F : Set (Lp Z p (Time.timeMeasure T)))

def Interior : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < T.val →
    IsCompact (closure ((fun u : Lp Z p (Time.timeMeasure T) =>
      ∫ t in Ioo a b, u t) '' F))

def Small : Prop := Tendsto (Translation.supTranslationNorm T p F) (𝓝[>] 0) (𝓝 0)

def Approximation (N : ℕ) : Prop :=
  let d := T.val / N
  ∃ P : Lp Z p (Time.timeMeasure T) → Lp Z p (Time.timeMeasure T),
    (∀ u ∈ F, ∀ i : Fin N,
      ∀ᵐ t ∂volume.restrict (Ioo (i.val * d) (i.val * d + d)),
        P u t = d⁻¹ • ∫ s in Ioo (i.val * d) (i.val * d + d), u s) ∧
    TotallyBounded (P '' F) ∧
    ∀ u ∈ F, edist u (P u) ≤
      (2 : ℝ≥0∞) ^ (1 / p.toReal) * Translation.translationModulus T p F d

def partitionType : Prop := ∀ (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (F : Set (Lp Z p (Time.timeMeasure T))), Interior T p F → Small T p F →
    ∀ N : ℕ, 2 ≤ N → Approximation T p F N

def compactType : Prop := ∀ (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (F : Set (Lp Z p (Time.timeMeasure T))), Interior T p F → Small T p F →
    IsCompact (closure F)
end FourVolumes.EQ01.Nets
