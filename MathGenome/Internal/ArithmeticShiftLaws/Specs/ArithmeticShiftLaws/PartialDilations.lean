import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueQuotient
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

namespace ArithmeticShiftLaws.PartialDilationsSpec

open ResidueSpecs

noncomputable section

abbrev Space := profiniteIntValue × ℝ

/-- The real embedding of the positive rational used in the dilation. -/
def ratio (c d : ℕ) : ℝ := (c : ℝ) / (d : ℝ)

def domain (c d : ℕ) [NeZero d] (C : ℝ) : Set Space :=
  {z | dividesValue d z} ×ˢ {u | 0 < u ∧ u < C ∧ ratio c d * u < C}

def range (c d : ℕ) [NeZero c] (C : ℝ) : Set Space :=
  {z | dividesValue c z} ×ˢ {u | 0 < u ∧ u < C ∧ u < ratio c d * C}

def positiveDomain (d : ℕ) [NeZero d] : Set Space :=
  {z | dividesValue d z} ×ˢ Ioi 0

/-- The residue coordinate has a fixed default outside the divisible class. -/
def dilation (c d : ℕ) [NeZero d] (x : Space) : Space := by
  classical
  exact (if h : dividesValue d x.1 then ResidueQuotientSpec.rescale c d ⟨x.1, h⟩ else 0,
    ratio c d * x.2)

def ambientMeasure : Measure Space := haarValue.prod volume

abbrev ratioType := type_of% @ratio

abbrev domainType := type_of% @domain

abbrev rangeType := type_of% @range

abbrev positiveDomainType := type_of% @positiveDomain

abbrev dilationType := type_of% @dilation

abbrev ambientMeasureType := type_of% @ambientMeasure

def finiteDilationStatement : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d] (C : ℝ), 0 < C →
    Set.BijOn (dilation c d) (domain c d C) (range c d C) ∧
    Set.InvOn (dilation d c) (dilation c d) (domain c d C) (range c d C) ∧
    MeasurePreserving (dilation c d)
      (ambientMeasure.restrict (domain c d C)) (ambientMeasure.restrict (range c d C))

def positiveDilationStatement : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d],
    Set.BijOn (dilation c d) (positiveDomain d) (positiveDomain c) ∧
    Set.InvOn (dilation d c) (dilation c d) (positiveDomain d) (positiveDomain c) ∧
    MeasurePreserving (dilation c d)
      (ambientMeasure.restrict (positiveDomain d)) (ambientMeasure.restrict (positiveDomain c))

/-- Every point of the positive domain and range lies in a bounded interval for the same map. -/
def exhaustionStatement : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d],
    Monotone (fun n : ℕ => domain c d (n + 1 : ℕ)) ∧
    Monotone (fun n : ℕ => range c d (n + 1 : ℕ)) ∧
    (⋃ n : ℕ, domain c d (n + 1 : ℕ)) = positiveDomain d ∧
    (⋃ n : ℕ, range c d (n + 1 : ℕ)) = positiveDomain c

end
end ArithmeticShiftLaws.PartialDilationsSpec
