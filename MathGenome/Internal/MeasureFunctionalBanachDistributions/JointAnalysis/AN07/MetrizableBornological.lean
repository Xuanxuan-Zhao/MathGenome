import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.MetrizableBornological
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BoundedSets

open ExpandedFA.P1 Filter
open scoped Topology Pointwise

namespace JointAnalysis.AN07

theorem metrizable_bornological : MetrizableBornologicalSpec.statement := by
  intro 𝕜 E _ _ _ _ _ _ _ _ hE A hA
  let := hE.1.1
  let := hE.1.2
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  by_contra h
  obtain ⟨U, hU⟩ := (𝓝 (0 : E)).exists_antitone_basis
  -- Using preimages also works at n = 0. We only cancel a positive scalar below.
  have pick (n : ℕ) : ∃ x : E, (n : ℝ) • x ∈ U n ∧ x ∉ A := by
    have hc : Tendsto (fun x : E => (n : ℝ) • x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_smul (n : ℝ) (T := E)).tendsto (0 : E)
    exact Set.not_subset.mp (fun hs => h (mem_of_superset (hc (hU.mem n)) hs))
  choose x hx hout using pick
  let y (n : ℕ) := (n : ℝ) • x n
  have hy : Tendsto y atTop (𝓝 (0 : E)) := hU.tendsto hx
  obtain ⟨t, ht, hsub⟩ := hA.2 _ (BoundedSets.convergent_sequence_bounded 𝕜 E y 0 hy)
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hn0 := ht.trans hn
  obtain ⟨z, hz, heq⟩ := AbsolutelyConvex.enlarge_dilate hA.1 ht hn.le hsub
    (Set.mem_range_self n)
  change (n : ℝ) • z = (n : ℝ) • x n at heq
  apply hout n
  rw [← inv_smul_smul₀ hn0.ne' (x n), ← heq, inv_smul_smul₀ hn0.ne']
  exact hz

end JointAnalysis.AN07
