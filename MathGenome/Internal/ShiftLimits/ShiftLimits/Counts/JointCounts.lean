import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.JointCounts
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.FiniteCounts
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.CountTightness
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ProductConvergence

import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.FiniteCounts
open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.Counts.JointCounts

open MarksSpec JointCountsSpec

private theorem finiteMarginal_processLaw {r d : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ)
    (b : ℕ → MarkVector d) (outside : ℤ → PrimeCountVector r × MarkVector d)
    (H : Finset ℤ) :
    ProcessSpec.finiteMarginal H (processLaw N B b outside) =
      FiniteCountsSpec.finiteLaw N B b outside H := by
  apply Subtype.ext
  exact Measure.map_map (Finset.measurable_restrict H) (measurable_of_countable _)

private theorem finiteMarginal_limitLaw {r d : ℕ} (H : Finset ℤ)
    (ρ : ProbabilityMeasure (PrimeCountVector r)) (cov : MarkCovariance d) :
    ProcessSpec.finiteMarginal H (limitLaw ρ cov) = FiniteCountsSpec.limitLaw H ρ cov := by
  apply Subtype.ext
  exact Measure.infinitePi_map_restrict
    (fun _ : ℤ => (ρ : Measure (PrimeCountVector r)).prod
      (markGaussian cov : Measure (MarkVector d)))

theorem jointCounts_convergence_conditional
    (hfinite : FiniteCountsSpec.convergenceStatement) : convergenceStatement := by
  intro N r d C M outside ρ hρ
  apply (weakConverges_iff_finiteMarginals
    (fun j => processLaw (N j) (C.bins j) (M.marks j) (outside j))
    (limitLaw ρ M.covariance)).2
  intro H
  simpa only [finiteMarginal_processLaw, finiteMarginal_limitLaw] using hfinite C M outside ρ hρ H

theorem jointCounts_subsequence_conditional
    (hfinite : FiniteCountsSpec.convergenceStatement) : subsequenceStatement := by
  intro N r d C M outside
  obtain ⟨φ, ρ, hφ, hρ⟩ := countLawSubsequence C
  let C' : CountData (fun j => N (φ j)) r :=
    { threshold := fun j => C.threshold (φ j)
      bins := fun j => C.bins (φ j)
      cutoff_tendsto := C.cutoff_tendsto.comp hφ.tendsto_atTop
      threshold_tendsto := C.threshold_tendsto.comp hφ.tendsto_atTop
      disjoint_bins := fun j => C.disjoint_bins (φ j)
      prime_mem := fun j => C.prime_mem (φ j)
      mass_bounded := by
        obtain ⟨K, hK⟩ := C.mass_bounded
        exact ⟨K, fun j => hK (φ j)⟩ }
  let M' : MarkData (fun j => N (φ j)) d :=
    { marks := fun j => M.marks (φ j)
      covariance := M.covariance
      cutoff_tendsto := M.cutoff_tendsto.comp hφ.tendsto_atTop
      max_norm_tendsto := M.max_norm_tendsto.comp hφ.tendsto_atTop
      second_moment_tendsto := fun i k =>
        (M.second_moment_tendsto i k).comp hφ.tendsto_atTop }
  exact ⟨φ, ρ, hφ, hρ,
    jointCounts_convergence_conditional hfinite C' M' (fun j => outside (φ j)) ρ hρ⟩

end ShiftLimits.Counts.JointCounts

theorem _root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_convergence» : _root_.«ShiftLimits».«JointCountsSpec».«convergenceStatement» :=
  @_root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_convergence_conditional» (@_root_.«ShiftLimits».«Counts».«FiniteCounts».«finiteCounts_convergence»)
theorem _root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_subsequence» : _root_.«ShiftLimits».«JointCountsSpec».«subsequenceStatement» :=
  @_root_.«ShiftLimits».«Counts».«JointCounts».«jointCounts_subsequence_conditional» (@_root_.«ShiftLimits».«Counts».«FiniteCounts».«finiteCounts_convergence»)
