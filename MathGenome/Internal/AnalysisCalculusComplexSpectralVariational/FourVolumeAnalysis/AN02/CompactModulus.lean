import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.CompactModulus
import Mathlib.Analysis.Normed.Group.Bounded
open Filter Set Topology

namespace FourVolumeAnalysis.AN02
universe u v

private theorem uniform_increment {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {K U : Set E} {L : E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hL : ContinuousOn L U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ K, ∀ v : E, ‖v‖ ≤ δ →
      x + v ∈ U ∧ ‖L (x + v) - L x‖ < ε := by
  let S : Set (E × E) := {p | p.1 + p.2 ∈ U ∧ ‖L (p.1 + p.2) - L p.1‖ < ε}
  have hS : K ×ˢ ({0} : Set E) ⊆ interior S := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    obtain rfl : v = 0 := hv
    have hc := hL.continuousAt (hU.mem_nhds (hKU hx))
    have ha : ContinuousAt (fun p : E × E => p.1 + p.2) (x, 0) :=
      (continuous_fst.add continuous_snd).continuousAt
    have hu : (x, (0 : E)).1 + (x, (0 : E)).2 ∈ U := by simpa using hKU hx
    have hd : ContinuousAt (fun p : E × E => ‖L (p.1 + p.2) - L p.1‖) (x, 0) :=
      ((ContinuousAt.comp (f := fun p : E × E => p.1 + p.2) (hL.continuousAt (hU.mem_nhds hu)) ha).sub
        (hc.comp (f := Prod.fst) continuous_fst.continuousAt)).norm
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (ha.preimage_mem_nhds (hU.mem_nhds hu))
      (hd.preimage_mem_nhds (Iio_mem_nhds (by simpa using hε)))
  obtain ⟨A, B, _, hB, hA, h0, hab⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hS
  obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hB.mem_nhds (h0 (mem_singleton (0 : E))))
  refine ⟨δ, hδ, fun x hx v hv => ?_⟩
  have hb : v ∈ B := hd (by simpa [Metric.mem_closedBall] using hv)
  exact (show (x,v) ∈ S from interior_subset (hab (show (x,v) ∈ A ×ˢ B from ⟨hA hx, hb⟩)))

/-- Uniform control of increments and values on a tube around a compact set. -/
theorem compactModulus
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E} {L : E → F} :
    IsCompact K → IsOpen U → K ⊆ U → ContinuousOn L U →
    ∃ (ρ : ℝ) (ω : ℝ → ℝ) (M : ℝ), 0 < ρ ∧ 0 ≤ M ∧
      (∀ s ∈ Icc 0 ρ, 0 ≤ ω s) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ x ∈ K, ∀ (v : E) (s : ℝ), ‖v‖ ≤ s → s ≤ ρ →
        x + v ∈ U ∧ ‖L (x + v) - L x‖ ≤ ω s ∧ ‖L (x + v)‖ ≤ M := by
  intro hK hU hKU hL
  obtain ⟨ρ, hρ, h1⟩ := uniform_increment hK hU hKU hL zero_lt_one
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hL.mono hKU)
  -- Adjoining zero also covers the empty compact set.
  let S (s : ℝ) : Set ℝ := insert 0
    {r | ∃ x ∈ K, ∃ v : E, ‖v‖ ≤ s ∧ r = ‖L (x + v) - L x‖}
  have hz (s : ℝ) : 0 ∈ S s := mem_insert _ _
  have hb (s : ℝ) (hs : s ≤ ρ) : BddAbove (S s) := by
    refine ⟨1, ?_⟩
    rintro r (rfl | ⟨x, hx, v, hv, rfl⟩)
    · exact zero_le_one
    · exact (h1 x hx v (hv.trans hs)).2.le
  refine ⟨ρ, fun s => sSup (S s), max 0 (1 + C), hρ, le_max_left _ _,
    fun s hs => le_csSup (hb s hs.2) (hz s), ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := uniform_increment hK hU hKU hL (half_pos hε)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with s hs hr
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
      (le_csSup (hb s (le_of_lt hr)) (hz s))]
    refine lt_of_le_of_lt (csSup_le ⟨0, hz s⟩ ?_) (half_lt_self hε)
    rintro r (rfl | ⟨x, hx, v, hv, rfl⟩)
    · exact (half_pos hε).le
    · exact (hd x hx v (hv.trans (le_of_lt hs))).2.le
  · intro x hx v s hv hs
    obtain ⟨hu, hlt⟩ := h1 x hx v (hv.trans hs)
    refine ⟨hu, le_csSup (hb s hs) (Or.inr ⟨x, hx, v, hv, rfl⟩), ?_⟩
    exact (norm_le_norm_sub_add _ (L x)).trans
      ((add_le_add hlt.le (hC x hx)).trans (le_max_right _ _))

end FourVolumeAnalysis.AN02
