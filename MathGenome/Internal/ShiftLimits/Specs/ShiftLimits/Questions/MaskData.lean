import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

namespace Specs.ShiftLimits.Questions.MaskData

open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev PrimeIndex := {p : ℕ // p.Prime}

abbrev Residue (p : PrimeIndex) := ZMod (p.val ^ 2)

instance (p : PrimeIndex) : NeZero (p.val ^ 2) :=
  ⟨pow_ne_zero 2 p.property.ne_zero⟩

abbrev Residues := (p : PrimeIndex) → Residue p

abbrev Sample := Residues × ℝ

abbrev residueLawType := (p : PrimeIndex) → Measure (Residue p)

/-- Uniform counting probability on residues modulo the square of a prime. -/
noncomputable def residueLaw : residueLawType :=
  fun _ => uniformOn Set.univ

instance (p : PrimeIndex) : IsProbabilityMeasure (residueLaw p) := by
  unfold residueLaw
  infer_instance

abbrev residuesLawType := Measure Residues

noncomputable def residuesLaw : residuesLawType :=
  Measure.infinitePi residueLaw

instance : IsProbabilityMeasure residuesLaw := by
  unfold residuesLaw
  infer_instance

abbrev uniformLawType := Measure ℝ

/-- Lebesgue measure on the open unit interval, which has total mass one. -/
noncomputable def uniformLaw : uniformLawType :=
  volume.restrict (Set.Ioo 0 1)

instance : IsProbabilityMeasure uniformLaw := by
  rw [isProbabilityMeasure_iff]
  simp [uniformLaw, Real.volume_Ioo]

abbrev lawType := Measure Sample

/-- The independent draws of the prime-indexed residues and the interval coordinate. -/
noncomputable def law : lawType :=
  residuesLaw.prod uniformLaw

def lawProbability : Prop := IsProbabilityMeasure law

abbrev survivesType := Residues → ℕ → Prop

def survives : survivesType :=
  fun r i => ∀ p : PrimeIndex, (i : Residue p) ≠ r p

abbrev countType := ℝ → Sample → ℕ

/-- The survivor count for positive t, extended to a total function using natural floor. -/
noncomputable def count : countType := fun t ω => by
  classical
  exact ∑ i ∈ Finset.Icc 1 ⌊1 / t + ω.2⌋₊, if survives ω.1 i then 1 else 0

abbrev expectationType := ℝ → ℝ

noncomputable def expectation : expectationType :=
  fun t => ∫ ω, (↑(min 2 (count t ω)) : ℝ) ∂law

abbrev cType := ℝ

noncomputable def c : cType :=
  (2 * Real.log 2)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * expectation t

end Specs.ShiftLimits.Questions.MaskData
