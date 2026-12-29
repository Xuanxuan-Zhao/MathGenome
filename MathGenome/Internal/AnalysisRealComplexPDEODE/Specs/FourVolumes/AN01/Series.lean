import MathGenome.SingleVariableAnalysis.NumericalSeries

open SingleVariableAnalysis Filter
open scoped Topology

namespace Specs.FourVolumes.AN01

def realPrefixType : Type := (ℕ → ℝ) → ℕ → ℝ

noncomputable def realPrefixValue (a : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ n ∈ Finset.range p, a n

def realPartialSum_eq : Prop :=
  ∀ (a : ℕ → ℝ) (N : ℕ),
    realPartialSum a N = ∑ n ∈ Finset.range (N + 1), a n

def realPrefix_eq : Prop :=
  ∀ (a : ℕ → ℝ) (p : ℕ),
    (∑ n ∈ Finset.range p, a n) =
      if p = 0 then 0 else realPartialSum a (p - 1)

def realSeriesHasSum_iff : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ),
    RealSeriesHasSum a S ↔ Tendsto (realPartialSum a) atTop (𝓝 S)

def realSeriesConverges_iff : Prop :=
  ∀ (a : ℕ → ℝ),
    RealSeriesConverges a ↔ ∃ S : ℝ, Tendsto (realPartialSum a) atTop (𝓝 S)

def realSeriesAbsolutelyConverges_iff : Prop :=
  ∀ (a : ℕ → ℝ),
    RealSeriesAbsolutelyConverges a ↔ RealSeriesConverges (fun n => ‖a n‖)

def realSeriesConditionallyConverges_iff : Prop :=
  ∀ (a : ℕ → ℝ),
    RealSeriesConditionallyConverges a ↔
      RealSeriesConverges a ∧ ¬ RealSeriesAbsolutelyConverges a

def complexPrefixType : Type := (ℕ → ℂ) → ℕ → ℂ

noncomputable def complexPrefixValue (a : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑ n ∈ Finset.range p, a n

def complexPartialSum_eq : Prop :=
  ∀ (a : ℕ → ℂ) (N : ℕ),
    complexPartialSum a N = ∑ n ∈ Finset.range (N + 1), a n

def complexPrefix_eq : Prop :=
  ∀ (a : ℕ → ℂ) (p : ℕ),
    (∑ n ∈ Finset.range p, a n) =
      if p = 0 then 0 else complexPartialSum a (p - 1)

def complexSeriesHasSum_iff : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ),
    ComplexSeriesHasSum a S ↔ Tendsto (complexPartialSum a) atTop (𝓝 S)

def complexSeriesConverges_iff : Prop :=
  ∀ (a : ℕ → ℂ),
    ComplexSeriesConverges a ↔ ∃ S : ℂ, Tendsto (complexPartialSum a) atTop (𝓝 S)

def complexSeriesAbsolutelyConverges_iff : Prop :=
  ∀ (a : ℕ → ℂ),
    ComplexSeriesAbsolutelyConverges a ↔ RealSeriesConverges (fun n => ‖a n‖)

def complexSeriesConditionallyConverges_iff : Prop :=
  ∀ (a : ℕ → ℂ),
    ComplexSeriesConditionallyConverges a ↔
      ComplexSeriesConverges a ∧ ¬ ComplexSeriesAbsolutelyConverges a

end Specs.FourVolumes.AN01
