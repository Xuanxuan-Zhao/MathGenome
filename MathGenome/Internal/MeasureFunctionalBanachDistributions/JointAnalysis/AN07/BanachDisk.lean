import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BanachDisk
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.DiskNorm

open ExpandedFA.P1 Filter Set
open scoped Topology

namespace JointAnalysis.AN07.BanachDisk

/-- A Cauchy tail fits in a translate of the unit disk. Its ambient
cluster point belongs to every closed ball containing a tail. -/
private theorem complete_of_disk {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : F →ₗ[𝕜] E) {D : Set E} (hc : IsCompact D)
    (hr : D ⊆ range f) (hb : ∀ x, ‖x‖ ≤ 1 ↔ f x ∈ D) :
    CompleteSpace F := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  have ht : ∀ᶠ n in atTop, f (u n) ∈ (fun y => y + f (u N)) '' D := by
    filter_upwards [eventually_ge_atTop N] with n hn
    refine ⟨f (u n - u N), (hb _).mp ?_, by simp⟩
    rw [← dist_eq_norm]
    exact (hN n hn N le_rfl).le
  obtain ⟨_, ⟨y, hy, rfl⟩, hlim⟩ :=
    (hc.image (continuous_id.add (continuous_const (y := f (u N))))).exists_mapClusterPt
      (u := fun n => f (u n)) (f := atTop) (le_principal_iff.mpr ht)
  obtain ⟨z, rfl⟩ := hr hy
  let x := z + u N
  have hx : MapClusterPt (f x) atTop (fun n => f (u n)) := by
    rw [show f x = f z + f (u N) from map_add f _ _]
    exact hlim
  refine ⟨x, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let r := ε / 2
  have hp : 0 < r := half_pos hε
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu r hp
  filter_upwards [eventually_ge_atTop M] with n hn
  let a := (r : 𝕜)⁻¹
  have he (v : F) : dist (u n) v ≤ r ↔ a • (f (u n) - f v) ∈ D := by
    rw [← map_sub, ← map_smul, ← hb, norm_smul, dist_eq_norm]
    simp only [a, norm_inv, RCLike.norm_ofReal, abs_of_pos hp, inv_mul_le_one₀ hp]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (he x).mpr
  have hcl : IsClosed ((fun y => a • (f (u n) - y)) ⁻¹' D) :=
    hc.isClosed.preimage ((continuous_const.sub continuous_id).const_smul a)
  apply hcl.mem_of_mapClusterPt hx
  filter_upwards [eventually_ge_atTop M] with m hm
  exact (he _).mp (hM n hn m hm).le

theorem banachDisk : BanachDiskSpec.BanachDisk := by
  intro 𝕜 E _ _ _ _ _ _ _ h D hn hc ha
  obtain ⟨_, hb, _, c, hi⟩ := DiskNorm.compactDisk 𝕜 E h D hn hc ha
  refine ⟨hb, c, hi, ?_⟩
  let := h.1.1
  let := h.1.2
  let S := Submodule.span 𝕜 D
  let : Norm S := ⟨fun x => gauge D (x : E)⟩
  let : NormedAddCommGroup S := NormedAddCommGroup.ofCore c
  let : NormedSpace 𝕜 S := NormedSpace.ofCore c
  exact complete_of_disk S.subtype hc (fun y hy => ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩) hb

end JointAnalysis.AN07.BanachDisk
