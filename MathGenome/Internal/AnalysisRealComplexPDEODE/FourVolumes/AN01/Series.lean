import MathGenome.SingleVariableAnalysis.NumericalSeries

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

noncomputable def realPrefix (a : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ n ∈ Finset.range p, a n

theorem realPartialSum_eq (a : ℕ → ℝ) (N : ℕ) :
    realPartialSum a N = ∑ n ∈ Finset.range (N + 1), a n :=
  rfl

theorem realPrefix_eq (a : ℕ → ℝ) (p : ℕ) :
    (∑ n ∈ Finset.range p, a n) =
      if p = 0 then 0 else realPartialSum a (p - 1) := by
  cases p with
  | zero => simp
  | succ p => rw [if_neg (Nat.succ_ne_zero p)]; rfl

theorem realSeriesHasSum_iff (a : ℕ → ℝ) (S : ℝ) :
    RealSeriesHasSum a S ↔ Tendsto (realPartialSum a) atTop (𝓝 S) :=
  realSequenceConverges_iff _ _

theorem realSeriesConverges_iff (a : ℕ → ℝ) :
    RealSeriesConverges a ↔ ∃ S : ℝ, Tendsto (realPartialSum a) atTop (𝓝 S) :=
  exists_congr (realSeriesHasSum_iff a)

theorem realSeriesAbsolutelyConverges_iff (a : ℕ → ℝ) :
    RealSeriesAbsolutelyConverges a ↔ RealSeriesConverges (fun n => ‖a n‖) := by
  simp only [RealSeriesAbsolutelyConverges, Real.norm_eq_abs]

theorem realSeriesConditionallyConverges_iff (a : ℕ → ℝ) :
    RealSeriesConditionallyConverges a ↔
      RealSeriesConverges a ∧ ¬ RealSeriesAbsolutelyConverges a :=
  Iff.rfl

noncomputable def complexPrefix (a : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑ n ∈ Finset.range p, a n

theorem complexPartialSum_eq (a : ℕ → ℂ) (N : ℕ) :
    complexPartialSum a N = ∑ n ∈ Finset.range (N + 1), a n :=
  rfl

theorem complexPrefix_eq (a : ℕ → ℂ) (p : ℕ) :
    (∑ n ∈ Finset.range p, a n) =
      if p = 0 then 0 else complexPartialSum a (p - 1) := by
  cases p with
  | zero => simp
  | succ p => rw [if_neg (Nat.succ_ne_zero p)]; rfl

theorem complexSeriesHasSum_iff (a : ℕ → ℂ) (S : ℂ) :
    ComplexSeriesHasSum a S ↔ Tendsto (complexPartialSum a) atTop (𝓝 S) :=
  complexSequenceConverges_iff _ _

theorem complexSeriesConverges_iff (a : ℕ → ℂ) :
    ComplexSeriesConverges a ↔ ∃ S : ℂ, Tendsto (complexPartialSum a) atTop (𝓝 S) :=
  exists_congr (complexSeriesHasSum_iff a)

theorem complexSeriesAbsolutelyConverges_iff (a : ℕ → ℂ) :
    ComplexSeriesAbsolutelyConverges a ↔ RealSeriesConverges (fun n => ‖a n‖) :=
  Iff.rfl

theorem complexSeriesConditionallyConverges_iff (a : ℕ → ℂ) :
    ComplexSeriesConditionallyConverges a ↔
      ComplexSeriesConverges a ∧ ¬ ComplexSeriesAbsolutelyConverges a :=
  Iff.rfl

end FourVolumes.AN01
