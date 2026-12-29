import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_08
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

open Set Filter Metric
open scoped Topology Pointwise

noncomputable section
namespace FourVolumes.EQ02.D03_08

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → Set E}

theorem closingGraph (hc : CompactValuesOn K F) :
    InclusionUSCOn K F ↔ InclusionClosedGraphOn K F ∧ InclusionLocallyBoundedOn K F := by
  constructor
  · intro h
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      rintro ⟨x, v⟩ (hv : v ∉ F x)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        ((hc x x.property).2.isClosed.isOpen_compl.mem_nhds hv)
      have hu := h x x.property (r / 2) (half_pos hr)
      rw [nhdsWithin_eq_map_subtype_coe x.property, eventually_map,
        smul_unitClosedBall, Real.norm_of_nonneg (half_pos hr).le] at hu
      have h₁ := (continuous_fst.tendsto (x, v)).eventually hu
      have h₂ := (continuous_snd.tendsto (x, v)).eventually
        (eventually_mem_nhds_iff.mpr (ball_mem_nhds v (half_pos hr)))
      filter_upwards [h₁, h₂] with p hp hnear
      intro hmem
      obtain ⟨a, ha, b, hb, he⟩ := mem_add.mp (hp hmem)
      apply hball _ ha
      have hd : dist a p.2 ≤ r / 2 := by
        rw [← he, dist_comm, dist_eq_norm, add_sub_cancel_left]
        simpa [mem_closedBall] using hb
      exact (dist_triangle a p.2 v).trans_lt
        ((add_lt_add_of_le_of_lt hd (mem_ball.mp (mem_of_mem_nhds hnear))).trans_eq (add_halves r))
    · intro x hx
      obtain ⟨R, hR⟩ := (hc x hx).2.exists_bound_of_continuousOn continuousOn_id
      refine ⟨R + 1, ?_⟩
      filter_upwards [h x hx 1 one_pos] with y hy
      intro v hv
      rw [one_smul] at hy
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (hy hv)
      exact (norm_add_le a b).trans (add_le_add (hR a ha) (by simpa [mem_closedBall] using hb))
  · rintro ⟨hg, hl⟩ x hx ε hε
    obtain ⟨R, hR⟩ := hl x hx
    let A := F x + ball (0 : E) ε
    have ho : IsOpen A := IsOpen.add_left isOpen_ball
    have ht := (isCompact_closedBall (0 : E) R).inter_right ho.isClosed_compl
    let z : K := ⟨x, hx⟩
    unfold InclusionClosedGraphOn at hg
    have hdis : ({z} : Set K) ×ˢ (closedBall (0 : E) R ∩ Aᶜ) ⊆
        {p : K × E | p.2 ∈ F p.1}ᶜ := by
      rintro ⟨y, w⟩ ⟨(rfl : y = z), _, hw⟩ hw'
      exact hw (mem_add.mpr ⟨w, hw', 0, mem_ball_self hε, add_zero w⟩)
    obtain ⟨u, t, hu, _, hzu, hst, hut⟩ :=
      generalized_tube_lemma isCompact_singleton ht hg.isOpen_compl hdis
    rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map] at hR ⊢
    rw [smul_unitClosedBall, Real.norm_of_nonneg hε.le]
    filter_upwards [hR, hu.mem_nhds (hzu (mem_singleton z))] with y hy hyu
    intro w hw
    have hwA : w ∈ A := by
      by_contra hn
      have hb : w ∈ closedBall (0 : E) R := by simpa [mem_closedBall] using hy w hw
      exact hut (show (y, w) ∈ u ×ˢ t from ⟨hyu, hst ⟨hb, hn⟩⟩) hw
    obtain ⟨a, ha, b, hb, he⟩ := mem_add.mp hwA
    exact mem_add.mpr ⟨a, ha, b, ball_subset_closedBall hb, he⟩

theorem reciprocalExample :
    let G : ℝ → Set ℝ := fun x => {1 / x}
    CompactValuesOn univ G ∧ InclusionClosedGraphOn univ G ∧
      ¬ InclusionLocallyBoundedOn univ G ∧ ¬ InclusionUSCOn univ G := by
  intro G
  have hc : CompactValuesOn univ G := fun _ _ => ⟨singleton_nonempty _, isCompact_singleton⟩
  have hg : InclusionClosedGraphOn univ G := by
    let X := (↥(univ : Set ℝ)) × ℝ
    have he : {p : X | p.2 ∈ G p.1} =
        {p : X | p.2 * p.1.val = 1} ∪
        ({p : X | p.1.val = 0} ∩ {p : X | p.2 = 0}) := by
      ext p
      change p.2 = 1 / p.1.val ↔ p.2 * p.1.val = 1 ∨ p.1.val = 0 ∧ p.2 = 0
      by_cases h : p.1.val = 0
      · simp [h]
      · rw [eq_div_iff h]
        simp [h]
    unfold InclusionClosedGraphOn
    rw [he]
    have h₁ : Continuous (fun p : X => p.1.val) := continuous_subtype_val.comp continuous_fst
    exact (isClosed_eq (continuous_snd.mul h₁) continuous_const).union
      ((isClosed_eq h₁ continuous_const).inter (isClosed_eq continuous_snd continuous_const))
  have hl : ¬ InclusionLocallyBoundedOn univ G := by
    intro h
    obtain ⟨R, hR⟩ := h 0 (mem_univ _)
    rw [nhdsWithin_univ] at hR
    have hi : ∀ᶠ x in 𝓝[>] (0 : ℝ), R < x⁻¹ :=
      tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop R)
    obtain ⟨x, hx, hbound⟩ := (hi.and (hR.filter_mono nhdsWithin_le_nhds)).exists
    have hle := hbound (1 / x) rfl
    rw [one_div, Real.norm_eq_abs] at hle
    exact hx.not_ge ((le_abs_self _).trans hle)
  exact ⟨hc, hg, hl, fun h => hl ((closingGraph hc).mp h).2⟩

end FourVolumes.EQ02.D03_08
