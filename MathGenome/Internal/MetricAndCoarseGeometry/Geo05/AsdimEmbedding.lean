import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Asdim
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Coarse

open scoped NNReal
open Filter

namespace Geo05

universe u v

/-- Pulling back bounded separated covers along a coarse embedding preserves the
asymptotic dimension bound. -/
theorem asdimLE_of_coarseEmbedding {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] {f : X → Y} {n : ℕ}
    (hf : IsCoarseEmbedding f) (hY : AsdimLE Y n) : AsdimLE X n := by
  obtain ⟨lower, upper, _, hUpper, hLimit, hControl⟩ := hf
  intro R hR
  let r : ℝ≥0 := ⟨R + 1, add_nonneg hR.le zero_le_one⟩
  let S : ℝ := (upper r : ℝ) + 1
  have hS : 0 < S := add_pos_of_nonneg_of_pos (upper r).coe_nonneg zero_lt_one
  obtain ⟨families, B, hCover, hDiam, hSeparated⟩ := hY S hS

  -- The lower control yields a single diameter bound for every preimage.
  let threshold : ℝ≥0 := ⟨max B 0 + 1, add_nonneg (le_max_right B 0) zero_le_one⟩
  have hThreshold : B < (threshold : ℝ) :=
    (le_max_left B 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨C, hC⟩ := tendsto_atTop_atTop.mp hLimit threshold

  let pulledBack (i : Fin (n + 1)) : Set (Set X) :=
    {t | ∃ s ∈ families i, t = f ⁻¹' s ∧ t.Nonempty}
  refine ⟨pulledBack, (C : ℝ), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, s, hs, hx⟩ := hCover (f x)
    exact ⟨i, f ⁻¹' s, ⟨s, hs, rfl, ⟨x, hx⟩⟩, hx⟩
  · rintro i t ⟨s, hs, rfl, _⟩ x hx y hy
    by_contra! h
    have hCx : C ≤ nndist x y := NNReal.coe_le_coe.mp h.le
    have hDist : threshold ≤ nndist (f x) (f y) :=
      (hC _ hCx).trans (hControl x y).1
    exact hThreshold.not_ge ((NNReal.coe_le_coe.mpr hDist).trans (hDiam i s hs _ hx _ hy))
  · rintro i t ⟨s, hs, rfl, _⟩ t' ⟨s', hs', rfl, _⟩ hne
    have hss' : s ≠ s' := fun heq => hne (congrArg (fun a => f ⁻¹' a) heq)
    obtain ⟨T, hST, hT⟩ := (setEDist_gt_iff hS.le).mp (hSeparated i s hs s' hs' hss')
    -- Use one lower bound above R for all pairs before taking the set distance.
    refine (setEDist_gt_iff hR.le).mpr ⟨R + 1, lt_add_of_pos_right _ zero_lt_one, ?_⟩
    intro x hx y hy
    by_contra! h
    have hr : nndist x y ≤ r := NNReal.coe_le_coe.mp h.le
    have hUpperDist : nndist (f x) (f y) ≤ upper r :=
      (hControl x y).2.trans (hUpper hr)
    have hDist : dist (f x) (f y) ≤ (upper r : ℝ) := NNReal.coe_le_coe.mpr hUpperDist
    have hSUpper : (upper r : ℝ) < S := lt_add_of_pos_right _ zero_lt_one
    exact (hSUpper.trans hST).not_ge ((hT _ hx _ hy).trans hDist)

end Geo05
