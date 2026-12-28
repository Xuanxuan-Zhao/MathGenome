import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SmoothChoice
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff Topology
namespace FourVolumeAnalysis.AN17

theorem smoothDensity
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (y : E) {U : Set E} (hU : U ∈ 𝓝 y) :
    ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, 0 ≤ a x) ∧ HasCompactSupport a ∧
      tsupport a ⊆ U ∧ (∫ x, a x ∂μ) = 1 := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  let b : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b.normed μ, b.contDiff_normed, b.nonneg_normed, b.hasCompactSupport_normed,
    ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact hsub

theorem smoothApproximation
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) (f : E → F) (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : E → F) (V : Set E), IsOpen V ∧ K ⊆ V ∧ ContDiffOn ℝ ∞ g V ∧
      ∃ η : ℝ, η < ε ∧ ∀ x ∈ K, dist (g x) (f x) ≤ η := by
  classical
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hcover⟩ := hK.elim_nhds_subcover (fun c => ball c (r / 2))
    (fun _ _ => ball_mem_nhds _ (half_pos hr))
  let b : ∀ c : E, ContDiffBump c := fun _ => ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let D := fun x => ∑ c ∈ s, b c x
  let N := fun x => ∑ c ∈ s, b c x • f c
  have hd : ContDiff ℝ ∞ D := ContDiff.sum fun c _ => (b c).contDiff
  have hn : ContDiff ℝ ∞ N :=
    ContDiff.sum fun c _ => (b c).contDiff.smul contDiff_const
  have hp : ∀ x ∈ K, 0 < D x := by
    intro x hx
    obtain ⟨c, hcx⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hc, hball⟩ := mem_iUnion.mp hcx
    exact Finset.sum_pos' (fun i _ => (b i).nonneg)
      ⟨c, hc, (b c).pos_of_mem_ball (ball_subset_ball (half_lt_self hr).le hball)⟩
  refine ⟨fun x => (D x)⁻¹ • N x, {x | 0 < D x}, isOpen_lt continuous_const hd.continuous,
    fun x hx => hp x hx, ?_, ε / 2, half_lt_self hε, ?_⟩
  · exact (hd.contDiffOn.inv (fun _ hx => ne_of_gt hx)).smul hn.contDiffOn
  intro x hx
  -- Only centers with nonzero weights enter the convex combination.
  let t := s.filter (fun c => dist x c < r)
  have hz : ∀ c ∈ s, c ∉ t → b c x = 0 := by
    intro c hc ht
    exact (b c).zero_of_le_dist (le_of_not_gt fun h => ht (Finset.mem_filter.mpr ⟨hc, h⟩))
  have hd' : (∑ c ∈ t, b c x) = D x := Finset.sum_subset (Finset.filter_subset ..) hz
  have hn' : (∑ c ∈ t, b c x • f c) = N x :=
    Finset.sum_subset (Finset.filter_subset ..) fun c hc ht => by rw [hz c hc ht, zero_smul]
  change dist ((D x)⁻¹ • N x) (f x) ≤ ε / 2
  rw [← hd', ← hn', ← mem_closedBall]
  apply (convex_closedBall (f x) (ε / 2)).centerMass_mem
    (t := t) (w := fun c => b c x) (z := f) (fun c _ => (b c).nonneg) (hd'.symm ▸ hp x hx)
  intro c hc
  obtain ⟨hcs, hdist⟩ := Finset.mem_filter.mp hc
  rw [mem_closedBall, dist_comm]
  exact (hu x hx c (hs c hcs) hdist).le

end FourVolumeAnalysis.AN17
