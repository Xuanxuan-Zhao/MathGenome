import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Coarse

open scoped NNReal
open Filter

namespace Geo05

private theorem nndist_le_of_endpoint_bounds {Y : Type*} [MetricSpace Y]
    {a b c d : Y} {A : ℝ≥0} (ha : nndist a c ≤ A) (hb : nndist b d ≤ A) :
    nndist a b ≤ nndist c d + (A + A) := by
  calc
    nndist a b ≤ nndist a c + nndist c b := nndist_triangle _ _ _
    _ ≤ nndist a c + (nndist c d + nndist d b) :=
      add_le_add_right (nndist_triangle _ _ _) _
    _ ≤ A + (nndist c d + A) := by
      rw [nndist_comm d b]
      exact add_le_add ha (add_le_add_right hb _)
    _ = _ := by ac_rfl

/-- An approximate right inverse inherits coarse controls and gives a
uniformly bounded error for the opposite composite. -/
theorem coarseEmbedding_inverseControls {X : Type*} {Y : Type*}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {f : X → Y} {g : Y → X} {A : ℝ≥0} (hf : IsCoarseEmbedding f)
    (hg : ∀ y, dist (f (g y)) y ≤ (A : ℝ)) :
    IsCoarseEmbedding g ∧ AtBoundedDistance (g ∘ f) id := by
  obtain ⟨lower, upper, hLower, hUpper, hTendsto, hPair⟩ := hf
  have hClose (y : Y) : nndist (f (g y)) y ≤ A := hg y
  let upperSet (s : ℝ≥0) := {t : ℝ≥0 | lower t ≤ s + (A + A)}
  have hUpperBounded (s : ℝ≥0) : BddAbove (upperSet s) := by
    obtain ⟨r, hr⟩ := exists_gt (s + (A + A))
    obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp hTendsto r
    refine ⟨R, ?_⟩
    intro t ht
    exact le_of_not_ge (fun hRt => (hr.trans_le (hR t hRt)).not_ge ht)
  -- Inserting s implements the cap even when the threshold set is empty.
  let lowerSet (s : ℝ≥0) := {t : ℝ≥0 | t = s ∨ s ≤ upper t + (A + A)}
  have hLowerNonempty (s : ℝ≥0) : (lowerSet s).Nonempty := ⟨s, Or.inl rfl⟩
  constructor
  · refine ⟨fun s => sInf (lowerSet s), fun s => sSup (upperSet s), ?_, ?_, ?_, ?_⟩
    · intro s s' hss'
      refine le_csInf (hLowerNonempty s') ?_
      intro t ht
      rcases (show t = s' ∨ s' ≤ upper t + (A + A) from ht) with rfl | ht
      · exact (csInf_le' (s := lowerSet s) (a := s) (Or.inl rfl)).trans hss'
      · exact csInf_le' (s := lowerSet s) (Or.inr (hss'.trans ht))
    · intro s s' hss'
      exact csSup_le_csSup' (hUpperBounded s') fun t ht =>
        (show lower t ≤ s + (A + A) from ht).trans (add_le_add_left hss' _)
    · refine tendsto_atTop_atTop.mpr fun r => ?_
      obtain ⟨R, hR⟩ := exists_gt (upper r + (A + A))
      refine ⟨max r R, fun s hs => le_csInf (hLowerNonempty s) ?_⟩
      intro t ht
      rcases (show t = s ∨ s ≤ upper t + (A + A) from ht) with rfl | ht
      · exact (le_max_left _ _).trans hs
      · by_contra! htr
        exact (hR.trans_le ((le_max_right _ _).trans hs)).not_ge
          (ht.trans (add_le_add_left (hUpper htr.le) _))
    · intro y y'
      have hForward := nndist_le_of_endpoint_bounds (hClose y) (hClose y')
      have hBackward := nndist_le_of_endpoint_bounds
        (by simpa only [nndist_comm] using hClose y)
        (by simpa only [nndist_comm] using hClose y')
      exact ⟨csInf_le' (s := lowerSet (nndist y y'))
          (Or.inr (hBackward.trans (add_le_add_left (hPair (g y) (g y')).2 _))),
        le_csSup (hUpperBounded _) ((hPair (g y) (g y')).1.trans hForward)⟩
  · refine ⟨sSup (upperSet 0), fun x => ?_⟩
    have h : lower (nndist (g (f x)) x) ≤ A :=
      (hPair (g (f x)) x).1.trans (hClose (f x))
    have hMem : nndist (g (f x)) x ∈ upperSet 0 := by
      exact h.trans (by simp)
    exact le_csSup (hUpperBounded 0) hMem

end Geo05
