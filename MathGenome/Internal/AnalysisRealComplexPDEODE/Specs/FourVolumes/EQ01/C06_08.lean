import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_07
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open MeasureTheory Set
open scoped ENNReal
namespace FourVolumes.EQ01.Simon
universe u v w

def compactness : Prop :=
  ∀ (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (i : X →L[ℝ] B) (j : B →L[ℝ] Y), Translation.IsCompactInclusionChain i j →
    ∀ F : Set (Lp X p (Time.timeMeasure T)), Bornology.IsBounded F →
    Nets.Small T p ((j.comp i).compLp '' F) →
    IsCompact (closure (i.compLp '' F)) ∧
    (p = ∞ → ∃ R : F → C(Icc (0 : ℝ) T.val, B), IsCompact (closure (range R)) ∧
      ∀ u : F, ∀ᵐ t ∂(volume : Measure ℝ), ∀ ht : t ∈ Ioo 0 T.val,
        R u ⟨t, Ioo_subset_Icc_self ht⟩ = i (u.val t))

def oscillations : Prop :=
  ∀ (T : {t : ℝ // 0 < t})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (i : X →L[ℝ] B), Function.Injective i → ∀ x : X, x ≠ 0 →
    let f := fun (n : ℕ) (t : ℝ) => Real.sin (2 * Real.pi * (n + 1 : ℝ) * t / T.val) • x
    (∀ n, MemLp (f n) ∞ (Time.timeMeasure T) ∧
      eLpNorm (f n) ∞ (Time.timeMeasure T) ≤ ENNReal.ofReal ‖x‖) ∧
    (∀ n m, n ≠ m → eLpNorm (i ∘ f n - i ∘ f m) 2 (Time.timeMeasure T) =
      ENNReal.ofReal (Real.sqrt T.val * ‖i x‖)) ∧
    ∃ V : ℕ → Lp B 1 (Time.timeMeasure T),
      (∀ n, ⇑(V n) =ᵐ[Time.timeMeasure T] i ∘ f n) ∧ ¬ IsCompact (closure (range V))

end FourVolumes.EQ01.Simon
