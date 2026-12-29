import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.PathCompactness
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.InclusionLimit
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Batteries.Tactic.OpenPrivate
open Set Filter MeasureTheory
open scoped NNReal Topology
noncomputable section
namespace FourVolumes.EQ02.PathCompactness
universe u
open private average from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.InclusionLimit
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → Set E} {T : ℝ}

theorem lipschitz_of_speed {x : ℝ → E} {L : ℝ≥0}
    (hp : InclusionPath K F (Icc 0 T) x)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖deriv x t‖ ≤ (L : ℝ)) :
    LipschitzOnWith L x (Icc 0 T) := by
  have aux : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T, s < r →
      dist (x r) (x s) ≤ L * dist r s := by
    intro r hr s hs h
    have sub : Icc s r ⊆ Icc 0 T := Icc_subset_Icc hs.1 hr.2
    have ha := hp.2.2.2.1 s r (by rwa [uIcc_of_le h.le])
    have av := average h ha (convex_closedBall (0 : E) (L : ℝ))
      Metric.isClosed_closedBall (by
        apply ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans sub)
        filter_upwards [hb, hp.2.2.2.2] with t ht hd
        obtain ⟨v, _, hv⟩ := hd
        exact ⟨v, by simpa [hv.deriv] using ht, hv⟩)
    have pos := sub_pos.mpr h
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos] at av
    rw [dist_eq_norm, Real.dist_eq, abs_of_pos pos, mul_comm]
    exact av
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro r hr s hs
  rcases lt_trichotomy s r with h|h|h
  · exact aux r hr s hs h
  · simp [h]
  · rw [dist_comm, dist_comm r]
    exact aux s hs r hr h

theorem pathCompactness :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E} {T : ℝ}, 0 ≤ T → IsClosed K →
    CompactValuesOn K F → ConvexValuesOn K F → InclusionUSCOn K F →
    (∀ A : Set E, IsCompact A → A ⊆ K → ∃ L : ℝ≥0, ∀ x : ℝ → E,
      InclusionPath K F (Icc 0 T) x → x 0 ∈ A →
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖deriv x t‖ ≤ (L : ℝ)) →
    (∀ A : Set E, IsCompact A → IsCompact (⋃ ξ ∈ A, InclusionPathsFrom K F T ξ)) ∧
    InclusionPathsUSCOn K F T := by
  intro E _ _ _ K F T hT hK hc hv hu hb
  let _ := FiniteDimensional.proper ℝ E
  let z : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have compact : ∀ A : Set E, IsCompact A → IsCompact (⋃ ξ ∈ A, InclusionPathsFrom K F T ξ) := by
    intro A hA
    obtain ⟨L, hL⟩ := hb (A ∩ K) (hA.inter_right hK) inter_subset_right
    let S := ⋃ ξ ∈ A, InclusionPathsFrom K F T ξ
    have rep : ∀ p ∈ S, ∃ x : ℝ → E, InclusionPath K F (Icc 0 T) x ∧
        x 0 ∈ A ∧ LipschitzOnWith L x (Icc 0 T) ∧ ∀ t : Icc (0 : ℝ) T, p t = x t := by
      intro p hp
      obtain ⟨ξ, hξ, x, hx, hi, he⟩ := mem_iUnion₂.mp hp
      have ha : x 0 ∈ A := hi.2.symm ▸ hξ
      exact ⟨x, hx, ha, lipschitz_of_speed hx (hL x hx ⟨ha, hx.2.2.1 hi.1⟩), he⟩
    have closed : IsClosed S := by
      apply IsSeqClosed.isClosed
      intro p q hp hq
      choose x hx ha hl he using fun n => rep (p n) (hp n)
      let y : ℝ → E := fun t => if ht : t ∈ Icc 0 T then q ⟨t, ht⟩ else 0
      have ey : ∀ t : Icc (0 : ℝ) T, q t = y t := fun t => by simp only [y, dite_eq_left t.property]
      have hy : TendstoUniformlyOn x y atTop (Icc 0 T) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp hq ε hε] with n hn
        intro t ht
        rw [← ey ⟨t, ht⟩, ← he n ⟨t, ht⟩, dist_comm]
        exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hn
      have hk : MapsTo y (Icc 0 T) K := fun t ht =>
        hK.mem_of_tendsto (hy.tendsto_at ht) (Eventually.of_forall fun n => (hx n).2.2.1 ht)
      have h0 : y 0 ∈ A := hA.isClosed.mem_of_tendsto (hy.tendsto_at z.property)
        (Eventually.of_forall ha)
      exact mem_iUnion₂.mpr ⟨y 0, h0, y, (InclusionLimit.exactLimit hc hv hu x hx hl hy hk).1,
        ⟨z.property, rfl⟩, ey⟩
    have lip : ∀ p ∈ S, ∀ t r : Icc (0 : ℝ) T, dist (p t) (p r) ≤ L * dist t r := by
      intro p hp t r
      obtain ⟨x, _, _, hl, he⟩ := rep p hp
      rw [he, he]
      exact lipschitzOnWith_iff_dist_le_mul.mp hl _ t.property _ r.property
    change IsCompact S
    have : T2Space (UniformOnFun (Icc (0 : ℝ) T) E {s | IsCompact s}) :=
      UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun t =>
        mem_sUnion_of_mem (mem_singleton t) isCompact_singleton)
    rw [← closed.closure_eq]
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun p : C(Icc (0 : ℝ) T, E) => ⇑p) (𝔖 := {s | IsCompact s})
      (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
    · intro B _
      apply Equicontinuous.equicontinuousOn
      refine Metric.equicontinuous_of_continuity_modulus (fun d => (L : ℝ) * d) ?_ _
        (fun t r p => lip p.val p.property t r)
      simpa using (tendsto_const_nhds (x := (L : ℝ))).mul (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    · intro B _ t _
      obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
      refine ⟨Metric.closedBall 0 (L * dist t z + R), isCompact_closedBall _ _, ?_⟩
      intro p hp
      obtain ⟨x, _, ha, _, he⟩ := rep p hp
      apply (dist_triangle (p t) (p z) 0).trans
      apply add_le_add (lip p hp t z)
      rw [he]
      exact hR ha
  refine ⟨compact, ?_⟩
  intro ξ _ ε hε
  let A := Metric.closedBall ξ 1
  let S := ⋃ η ∈ A, InclusionPathsFrom K F T η
  let D : Set C(Icc (0 : ℝ) T, E) :=
    ⋂ q ∈ InclusionPathsFrom K F T ξ, {p | ε ≤ dist p q}
  have hD : IsClosed D :=
    isClosed_biInter fun q _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
  let ev : C(Icc (0 : ℝ) T, E) → E := fun p => p z
  have closed : IsClosed (ev '' (S ∩ D)) :=
    ((compact A (isCompact_closedBall _ _)).inter_right hD |>.image
      (show Continuous ev from continuous_eval_const z)).isClosed
  have hout : ξ ∉ ev '' (S ∩ D) := by
    rintro ⟨p, ⟨hp, hd⟩, he⟩
    obtain ⟨η, _, x, hx, hi, hpx⟩ := mem_iUnion₂.mp hp
    have hpξ : p ∈ InclusionPathsFrom K F T ξ :=
      ⟨x, hx, ⟨hi.1, (hpx z).symm.trans he⟩, hpx⟩
    have hd0 : ε ≤ dist p p := mem_iInter₂.mp hd p hpξ
    exact (not_le.mpr hε) (hd0.trans (dist_self p).le)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds hout),
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds ξ zero_lt_one)] with η ho ha
  intro p hp
  by_contra! h
  obtain ⟨x, _, hi, he⟩ := (show p ∈ InclusionPathsFrom K F T η from hp)
  apply ho
  exact ⟨p, ⟨mem_iUnion₂.mpr ⟨η, ha, hp⟩, mem_iInter₂.mpr fun q hq => (h q hq).le⟩,
    (he z).trans hi.2⟩

end FourVolumes.EQ02.PathCompactness
