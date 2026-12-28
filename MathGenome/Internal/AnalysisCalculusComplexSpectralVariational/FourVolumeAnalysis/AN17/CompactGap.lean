import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CompactMap
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CompactGap
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter Topology
open scoped ENNReal

namespace FourVolumeAnalysis.AN17

universe u
variable {X : Type u} [NormedAddCommGroup X] {U : Set X}

theorem compactHomotopy_gap_pos
    {T : Icc (0 : ℝ) 1 × ↥(closure U) → X}
    {A : Set (Icc (0 : ℝ) 1 × ↥(closure U))}
    (hT : CompactHomotopy U T) (hA : IsClosed A) (hne : ∀ p ∈ A, p.2.val ≠ T p) :
    0 < ⨅ p : A, ‖p.val.2.val - T p.val‖ₑ := by
  let r : A → X := fun p => p.val.2.val - T p.val
  have hzero : (0 : X) ∉ closure (range r) := by
    intro hz
    obtain ⟨z, hzmem, hzlim⟩ := mem_closure_iff_seq_limit.mp hz
    choose p hp using hzmem
    have hr : Tendsto (fun n => r (p n)) atTop (𝓝 0) :=
      (funext hp).symm ▸ hzlim
    -- Extract time and image along the same subsequence.
    let q := fun n => ((p n).val.1, T (p n).val)
    have hc : IsCompact (univ ×ˢ closure (range T) : Set (Icc (0 : ℝ) 1 × X)) :=
      isCompact_univ.prod hT.2
    obtain ⟨⟨t, x⟩, _, φ, hφ, hq⟩ := hc.tendsto_subseq (x := q)
      (fun n => ⟨mem_univ _, subset_closure (mem_range_self _)⟩)
    have ht : Tendsto (fun n => (p (φ n)).val.1) atTop (𝓝 t) := (continuous_fst.tendsto _).comp hq
    have hi : Tendsto (fun n => T (p (φ n)).val) atTop (𝓝 x) := (continuous_snd.tendsto _).comp hq
    have hx : Tendsto (fun n => (p (φ n)).val.2.val) atTop (𝓝 x) := by
      simpa only [Function.comp_def, r, sub_add_cancel, zero_add] using
        (hr.comp hφ.tendsto_atTop).add hi
    have hxu : x ∈ closure U :=
      isClosed_closure.mem_of_tendsto hx (Eventually.of_forall fun n => (p (φ n)).val.2.property)
    have hlim : Tendsto (fun n => (p (φ n)).val) atTop (𝓝 (t, ⟨x, hxu⟩)) :=
      ht.prodMk_nhds (tendsto_subtype_rng.mpr hx)
    exact hne _ (hA.mem_of_tendsto hlim (Eventually.of_forall fun n => (p (φ n)).property))
      (tendsto_nhds_unique hi (hT.1.continuousAt.tendsto.comp hlim))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hzero)
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) (le_iInf fun p => ?_)
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_not_gt fun h => hb (show r p ∈ Metric.ball 0 ε by
    rwa [Metric.mem_ball, dist_zero_right]) (subset_closure (mem_range_self p))

theorem compactMap_gap_pos {T : ↥(closure U) → X} {A : Set ↥(closure U)}
    (hT : CompactMap T) (hA : IsClosed A) (hne : ∀ x ∈ A, x.val ≠ T x) :
    0 < ⨅ x : A, ‖x.val.val - T x.val‖ₑ := by
  let H : Icc (0 : ℝ) 1 × ↥(closure U) → X := fun p => T p.2
  have hc : CompactHomotopy U H :=
    ⟨hT.1.comp continuous_snd, hT.2.of_isClosed_subset isClosed_closure
      (closure_mono (by rintro _ ⟨p, rfl⟩; exact mem_range_self p.2))⟩
  have hg := compactHomotopy_gap_pos hc (hA.preimage continuous_snd) (fun p hp => hne p.2 hp)
  refine lt_of_lt_of_le hg (le_iInf fun x => ?_)
  exact iInf_le (fun p : (Prod.snd ⁻¹' A : Set (Icc (0 : ℝ) 1 × ↥(closure U))) =>
    ‖p.val.2.val - H p.val‖ₑ) ⟨(⟨0, le_rfl, zero_le_one⟩, x.val), x.property⟩

end FourVolumeAnalysis.AN17
