import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_BASIC_CONSEQUENCES
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.HoloLimits
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Metrizable.ContinuousMap

open Filter Topology Metric Set
open scoped UniformConvergence
namespace FourVolumes.AN05
variable {n : ℕ} {U : Set (Cn n)}

@[simp] private lemma ambient_val (f : C(U, ℂ)) (x : U) :
    ambientFunction f x.val = f x := by simp [ambientFunction]

private lemma compactLimit {F : ℕ → C(U, ℂ)} {g : C(U, ℂ)}
    (h : Tendsto F atTop (𝓝 g)) :
    TendstoCompactOpenOn (fun i => ambientFunction (F i)) (ambientFunction g) atTop U := by
  intro K hK
  simpa only [ambient_val] using
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h K hK

private lemma familyEquicontinuous (ho : IsOpen U) (A : Set C(U, ℂ))
    (hh : ∀ f ∈ A, HolomorphicOn (ambientFunction f) U)
    (hb : ∀ x : U, ∃ V ∈ 𝓝 x, ∃ M : ℝ, ∀ f ∈ A, ∀ y ∈ V, ‖f y‖ ≤ M) :
    Equicontinuous (fun f : A => (f.val : U → ℂ)) := by
  intro x
  obtain ⟨V, hV, M, hM⟩ := hb x
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (ho.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hV)
  have hu : ball x.val r ⊆ U := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := hs hz
    exact w.property
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have ht : Tendsto (fun y : U => (M + M) / r * dist y x) (𝓝 x) (𝓝 0) := by
    simpa using (Filter.tendsto_id : Tendsto (fun y : U => y) (𝓝 x) (𝓝 x)).dist
      (tendsto_const_nhds (x := x)) |>.const_mul ((M + M) / r)
  filter_upwards [ball_mem_nhds x hr, ht.eventually (gt_mem_nhds hε)] with y hy he
  intro f
  have hm : MapsTo (ambientFunction f.val) (ball x.val r)
      (closedBall (ambientFunction f.val x.val) (M + M)) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hs hz
    rw [mem_closedBall, ambient_val, ambient_val, dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hM _ f.property w hw)
      (hM _ f.property x (mem_of_mem_nhds hV)))
  have hd := (powerDifferentiable (hh _ f.property)).mono hu
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (show y.val ∈ ball x.val r from hy)
  rw [ambient_val, ambient_val, dist_comm (f.val y)] at h
  exact h.trans_lt he

theorem normalFamilies : Expected.normalFamilies := by
  intro n U ho A hh hb
  let : LocallyCompactSpace U := ho.locallyCompactSpace
  have hcl : ∀ g ∈ closure A, HolomorphicOn (ambientFunction g) U := by
    intro g hg
    obtain ⟨F, hf, ht⟩ := mem_closure_iff_seq_limit.mp hg
    exact (holomorphicLimit ho (fun i => hh _ (hf i)) (compactLimit ht)).1
  have hc : IsCompact (closure A) := by
    let : T2Space (U →ᵤ[{K | IsCompact K}] ℂ) :=
      UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
        mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(U, ℂ) => (f : U → ℂ)) (𝔖 := {K | IsCompact K})
      (fun _ => id) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => (familyEquicontinuous ho A hh hb).equicontinuousOn K) ?_
    intro K _ x _
    obtain ⟨V, hV, M, hM⟩ := hb x
    refine ⟨closedBall 0 M, isCompact_closedBall _ _, fun f hf => ?_⟩
    simpa only [mem_closedBall, dist_zero_right] using hM f hf x (mem_of_mem_nhds hV)
  refine ⟨hcl, ?_⟩
  intro F hF
  obtain ⟨g, hg, φ, hφ, ht⟩ := hc.tendsto_subseq
    (x := F) (hF.elim (fun h i => subset_closure (h i)) id)
  exact ⟨g, hg, hcl g hg, φ, hφ, compactLimit ht⟩

theorem basicConsequences : Expected.basicConsequences :=
  ⟨@identityOnDomain, @maximumModulus, normalFamilies⟩

end FourVolumes.AN05
