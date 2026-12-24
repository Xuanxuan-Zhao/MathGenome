import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDiffDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.LEntries

abbrev entryRecordGap_type := ℂ → ℂ → ℕ → ℝ

/-- The positive part of the logarithmic gap from the smallest modulus at times
strictly before `k`. Time zero is included in the minimum for `k > 0`. -/
def entryRecordGap : entryRecordGap_type := fun c x k =>
  if hk : 0 < k then
    max 0 (Real.log
      (((Finset.range k).inf' ⟨0, Finset.mem_range.mpr hk⟩
        (fun j => ‖(Exp.f c)^[j] x‖)) / ‖(Exp.f c)^[k] x‖))
  else 0

abbrev FirstEntrySource_type := ℂ → Set ℂ → (ℂ → ℂ) → Set ℂ → Prop

/-- The set of sources used in §23.1, with the uniform disk and record estimates. -/
def FirstEntrySource : FirstEntrySource_type := fun c Γ μ E =>
  Bornology.IsBounded E ∧ MeasurableSet E ∧ 0 < Base.planeArea E ∧ 0 ∉ closure E ∧
  (∀ x ∈ E, ‖μ x‖ = 1 ∧ Field.IsLebesguePoint μ x ∧
    (∀ j : ℕ, CPuzzleDef.PuzzlePieceDefined c Γ j x) ∧
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(Exp.f c)^[k] x‖ < ε)) ∧
  ((∀ᶠ u in 𝓝[>] (0 : ℝ), BddAbove ((fun x => Field.meanNormError μ x u) '' E)) ∧
    Tendsto (fun u => sSup ((fun x => Field.meanNormError μ x u) '' E))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
  ((∀ᶠ k in atTop, BddAbove ((fun x => entryRecordGap c x k) '' E)) ∧
    Tendsto (fun k => sSup ((fun x => entryRecordGap c x k) '' E)) atTop (𝓝 0))

abbrev entryFixedPoints_type := ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → Set ℂ

/-- Fixed points of univalent limit germs at positive effective times.
A disk centered at the fixed point represents the neighborhood of the germ. -/
def entryFixedPoints : entryFixedPoints_type := fun c U r =>
  {w | ∃ i ∈ Scales.effectiveTimes c U r, (∀ᶠ n in Limits.freeFilter U, 1 ≤ i n) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℂ → ℂ,
      Base.UnivalentOn (Base.disk w ρ) G ∧ G w = w ∧
      Limits.CompactConvergesOn (Limits.freeFilter U) (fun _ => (univ : Set ℂ))
        (Base.disk w ρ) (Scales.rescaledIterate c r i) G}

abbrev IsEntryRadius_type := ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℝ → Prop

/-- The circle misses the fixed points of the limit germs and the singular candidates. -/
def IsEntryRadius : IsEntryRadius_type := fun c U r α =>
  α ∈ Ioo (1 : ℝ) 2 ∧
    α ∉ (fun v : ℂ => ‖v‖) '' (entryFixedPoints c U r ∪ MSingularSet.singularCandidateSet c U r)

abbrev orbitFirstEntryTime_type := ℂ → (ℕ → ℝ) → ℝ → ℕ → ℂ → ℕ

/-- The first positive hit of the closed disk of radius `α * r n`.
The natural infimum takes the value zero when there is no hit. -/
def orbitFirstEntryTime : orbitFirstEntryTime_type := fun c r α n x =>
  sInf {k : ℕ | 1 ≤ k ∧ ‖(Exp.f c)^[k] x‖ ≤ α * r n}

abbrev rescaledFirstEntry_type := ℂ → (ℕ → ℝ) → ℝ → ℕ → ℂ → ℂ

/-- The first entry in the coordinates with unit of length `r n`. -/
def rescaledFirstEntry : rescaledFirstEntry_type := fun c r α n x =>
  (Exp.f c)^[orbitFirstEntryTime c r α n x] x / (r n : ℂ)

abbrev entryDistribution_type := ℂ → (ℕ → ℝ) → ℝ → Set ℂ → ℕ → Measure ℂ

/-- The pushforward of planar area restricted to `E` and normalized by its mass. -/
def entryDistribution : entryDistribution_type := fun c r α E n =>
  Measure.map (rescaledFirstEntry c r α n) ((Base.planeArea E)⁻¹ • Base.planeArea.restrict E)

abbrev IsEntryDistributionLimit_type :=
  ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℝ → Set ℂ → ProbabilityMeasure ℂ → Prop

/-- Weak convergence of the entry laws along the fixed inner ultrafilter. -/
def IsEntryDistributionLimit : IsEntryDistributionLimit_type := fun c U r α E ν =>
  ∃ νs : ℕ → ProbabilityMeasure ℂ,
    (∀ n, (νs n : Measure ℂ) = entryDistribution c r α E n) ∧
    Tendsto νs (Limits.freeFilter U) (𝓝 ν)

abbrev entrySupport_type := ProbabilityMeasure ℂ → Set ℂ

/-- The topological support of the limiting entry probability. -/
def entrySupport : entrySupport_type := fun ν => (ν : Measure ℂ).support

end Specs.YeChenExp.LEntries
