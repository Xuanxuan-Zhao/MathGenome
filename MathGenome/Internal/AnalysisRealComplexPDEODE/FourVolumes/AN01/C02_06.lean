import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

theorem alternatingTailBound (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hm : Antitone b) (h0 : RealSequenceConverges b 0) :
    ∃ S : ℝ, RealSeriesHasSum (fun n => (-1 : ℝ)^n * b n) S ∧
      ∀ N : ℕ, |S - realPrefix (fun n => (-1 : ℝ)^n * b n) N| ≤ b N := by
  obtain ⟨S, hS⟩ := alternating_series_converges b hb (fun n => hm (Nat.le_succ n)) h0
  -- The inclusive partial sums are the prefixes shifted by one term.
  have hp : Tendsto (fun n => ∑ i ∈ Finset.range n, (-1 : ℝ)^i * b i)
      atTop (𝓝 S) :=
    (tendsto_add_atTop_iff_nat 1).mp ((realSeriesHasSum_iff _ S).mp hS)
  exact ⟨S, hS, fun N => (alternating_prefix_remainder b hm S hp N).2⟩

theorem realAbsoluteRearrangement (a : ℕ → ℝ) (ha : RealSeriesAbsolutelyConverges a) :
    ∃ S : ℝ, RealSeriesHasSum a S ∧ ∀ π : Equiv.Perm ℕ,
      RealSeriesAbsolutelyConverges (a ∘ π) ∧ RealSeriesHasSum (a ∘ π) S := by
  obtain ⟨S, hS⟩ := real_absolute_converges a ha
  exact ⟨S, hS, real_absolute_rearrangement a S ha hS⟩

theorem complexAbsoluteRearrangement (a : ℕ → ℂ) (ha : ComplexSeriesAbsolutelyConverges a) :
    ∃ S : ℂ, ComplexSeriesHasSum a S ∧ ∀ π : Equiv.Perm ℕ,
      ComplexSeriesAbsolutelyConverges (a ∘ π) ∧ ComplexSeriesHasSum (a ∘ π) S := by
  obtain ⟨S, hS⟩ := complex_absolute_converges a ha
  exact ⟨S, hS, complex_absolute_rearrangement a S ha hS⟩

theorem conditionalRearrangement (a : ℕ → ℝ) (ha : RealSeriesConditionallyConverges a)
    (L : ℝ) : ∃ π : Equiv.Perm ℕ, RealSeriesHasSum (a ∘ π) L :=
  real_conditional_finite_rearrangement a ha L

end FourVolumes.AN01
