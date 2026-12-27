import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SeparateAP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NullSequences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Compactness.CompactDiskEmbedding
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

noncomputable section
open Filter ExpandedFA.Compactness
open scoped Topology ENNReal
namespace JointAnalysis.AN08

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem boundDisk (T : X →L[𝕜] X) (z : ℕ → X) (r : ℝ)
    (h : ∀ n, ‖T (z n)‖ ≤ r) {x : X}
    (hx : x ∈ nullSequenceDisk (𝕜 := 𝕜) z) : ‖T x‖ ≤ r := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  have hc : Convex ℝ {y : X | ‖T y‖ ≤ r} := by
    simpa [Set.preimage, Metric.mem_closedBall] using
      (convex_closedBall (0 : X) r).linear_preimage (T.restrictScalars ℝ).toLinearMap
  refine closure_minimal (convexHull_min ?_ hc)
    (isClosed_le T.continuous.norm continuous_const) hx
  intro y hy
  obtain ⟨a, ha, _, ⟨n, rfl⟩, rfl⟩ := mem_balancedHull_iff.mp hy
  change ‖T (a • z n)‖ ≤ r
  rw [map_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (h n)

private theorem separateClosure (M : Submodule 𝕜 X) (w : X)
    (hw : w ∉ M.topologicalClosure) :
    ∃ L : X →L[𝕜] 𝕜, L w = 1 ∧ ∀ v ∈ M, L v = 0 := by
  let N := M.topologicalClosure
  have : IsClosed (N : Set X) := M.isClosed_topologicalClosure
  have hn : N.mkQL w ≠ 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hw
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hn
  refine ⟨f.comp N.mkQL, hf, fun v hv => ?_⟩
  have hz : N.mkQL v = 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact M.le_topologicalClosure hv
  simp [hz]

private def finiteRankImages (w : C0 𝕜 X) : Submodule 𝕜 (C0 𝕜 X) where
  carrier := {v | ∃ F ∈ finiteRank 𝕜 X X, ∀ n, v.val n = F (w.val n)}
  zero_mem' := ⟨0, Submodule.zero_mem _, fun _ => rfl⟩
  add_mem' := by
    rintro v u ⟨F, hF, hv⟩ ⟨G, hG, hu⟩
    refine ⟨F + G, Submodule.add_mem _ hF hG, fun n => ?_⟩
    change v.val n + u.val n = F (w.val n) + G (w.val n)
    rw [hv, hu]
  smul_mem' := by
    rintro a v ⟨F, hF, hv⟩
    refine ⟨a • F, Submodule.smul_mem _ a hF, fun n => ?_⟩
    change a • v.val n = a • F (w.val n)
    rw [hv]

/-- If AP fails, the identity sequence can be separated from all of its
finite-rank images by a continuous scalar-linear functional on c₀(X). -/
theorem separateAP : Specs.SeparateAP := by
  intro 𝕜 X _ _ _ _ hAP
  by_contra h
  apply hAP
  intro K hK ε hε
  obtain ⟨z, hz, hcover⟩ := exists_null_sequence_disk_covering (𝕜 := 𝕜) K hK
  obtain ⟨w, hw⟩ := ((nullSequences_identification 𝕜 X).1 z).mpr hz
  subst z
  have hd : w ∈ (finiteRankImages w).topologicalClosure := by
    by_contra hn
    obtain ⟨L, hL, hzero⟩ := separateClosure _ w hn
    apply h
    refine ⟨w, L, hL, ?_⟩
    intro F hF
    have ht := (F.continuous.tendsto 0).comp hz
    rw [map_zero] at ht
    obtain ⟨v, hv⟩ := ((nullSequences_identification 𝕜 X).1 _).mpr ht
    exact ⟨v, congrFun hv, hzero v ⟨F, hF, congrFun hv⟩⟩
  change w ∈ closure (finiteRankImages w : Set (C0 𝕜 X)) at hd
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hd ε hε
  obtain ⟨F, hF, he⟩ := hv
  rw [dist_comm, dist_eq_norm] at hdist
  refine ⟨F, hF, ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa [Real.sSup_empty] using hε
  refine lt_of_le_of_lt (csSup_le (hne.image _) ?_) hdist
  rintro _ ⟨x, hx, rfl⟩
  refine boundDisk (F - ContinuousLinearMap.id 𝕜 X) _ _ ?_ (hcover hx)
  intro n
  change ‖F (w.val n) - w.val n‖ ≤ ‖v - w‖
  rw [← he n]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (v.val - w.val) n

end JointAnalysis.AN08
