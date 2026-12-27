import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.QuotientSeminorm

open Filter Topology
namespace JointAnalysis.AN07.C02_04

variable {𝕜 E ι Y : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] (M : Submodule 𝕜 E)

theorem restriction (p : ι → Seminorm 𝕜 E) (hp : WithSeminorms p) :
    WithSeminorms (fun i => (p i).comp M.subtype) :=
  Topology.IsInducing.withSeminorms (f := M.subtype) hp ⟨rfl⟩

theorem quotientFamily (p : ι → Seminorm 𝕜 E) (hp : WithSeminorms p) :
    WithSeminorms (fun s : Finset ι => QuotientSeminorm.quotient M (s.sup p)) := by
  let := hp.isTopologicalAddGroup
  let q : SeminormFamily 𝕜 (E ⧸ M) (Finset ι) :=
    fun s => QuotientSeminorm.quotient M (s.sup p)
  have image (s : Finset ι) (r : ℝ) :
      M.mkQ '' (s.sup p).ball 0 r = (q s).ball 0 r := by
    rw [Seminorm.ball_zero_eq, Seminorm.ball_zero_eq]
    exact QuotientSeminorm.imageBall _ _ _
  apply SeminormFamily.withSeminorms_of_hasBasis q
  refine ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩
  · have h : M.mkQ ⁻¹' U ∈ 𝓝 (0 : E) :=
      M.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨s, r, hr, hs⟩ := (hp.mem_nhds_iff 0 _).mp h
    refine ⟨_, q.basisSets_singleton_mem s hr, ?_⟩
    rw [id, ← image]
    exact Set.image_subset_iff.mpr hs
  · rintro ⟨V, hV, hsub⟩
    apply mem_of_superset _ hsub
    obtain ⟨t, r, hr, rfl⟩ := (q.basisSets_iff).mp hV
    rw [id, Seminorm.ball_finset_sup_eq_iInter _ _ _ hr]
    apply (biInter_finset_mem t).mpr
    intro s _
    rw [← image]
    have h := M.isOpenMap_mkQ.image_mem_nhds
      (hp.hasBasis.mem_of_mem (SeminormFamily.basisSets_mem p s hr))
    rwa [map_zero] at h

variable [IsTopologicalAddGroup E]

theorem projection (N : Submodule 𝕜 E) : IsLinearMap 𝕜 N.mkQ ∧ Continuous N.mkQ ∧ IsOpenMap N.mkQ :=
  ⟨N.mkQ.isLinear, N.continuous_mkQ, N.isOpenMap_mkQ⟩

theorem outgoing [TopologicalSpace Y] (N : Submodule 𝕜 E) (f : E ⧸ N → Y) :
    Continuous f ↔ Continuous (f ∘ N.mkQ) :=
  N.isQuotientMap_mkQ.continuous_iff

theorem hausdorff (N : Submodule 𝕜 E) : T2Space (E ⧸ N) ↔ IsClosed (N : Set E) := by
  constructor
  · intro h
    have he : (N : Set E) = N.mkQ ⁻¹' {0} := by
      ext x
      exact Submodule.Quotient.mk_eq_zero N |>.symm
    rw [he]
    exact isClosed_singleton.preimage N.continuous_mkQ
  · intro h
    infer_instance

end JointAnalysis.AN07.C02_04
