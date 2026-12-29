import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C02_02
import MathGenome.SingleVariableAnalysis.Sequences

open Filter Topology SingleVariableAnalysis

namespace FourVolumes.AN01.C02_02

theorem monotoneLimit (a : ℕ → ℝ) (ha : Monotone a) (hb : BddAbove (Set.range a)) :
    Tendsto a atTop (𝓝 (sSup (Set.range a))) :=
  (realSequenceConverges_iff _ _).mp (monotone_converges_to_supremum a ha hb)

theorem antitoneLimit (a : ℕ → ℝ) (ha : Antitone a) (hb : BddBelow (Set.range a)) :
    Tendsto a atTop (𝓝 (sInf (Set.range a))) := by
  rw [← real_infimum_eq_csInf _ (Set.range_nonempty a) hb]
  exact (realSequenceConverges_iff _ _).mp (antitone_converges_to_infimum a ha hb)

theorem realSubsequence (a : ℕ → ℝ) (hb : ∃ M : ℝ, ∀ n, |a n| ≤ M) :
    ∃ (L : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 L) := by
  obtain ⟨L, φ, hφ, hL⟩ := real_bolzano_weierstrass a hb
  exact ⟨L, φ, hφ, (realSequenceConverges_iff _ _).mp hL⟩

theorem complexSubsequence (a : ℕ → ℂ) (hb : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M) :
    ∃ (L : ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 L) := by
  obtain ⟨L, φ, hφ, hL⟩ := complex_bolzano_weierstrass a hb
  exact ⟨L, φ, hφ, (complexSequenceConverges_iff _ _).mp hL⟩

end FourVolumes.AN01.C02_02
