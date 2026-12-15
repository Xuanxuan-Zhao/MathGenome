import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HDyadicChord
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

open Set unitInterval

namespace Geo05

universe u

/-- A chord over a parameter interval of width at most `2 ^ k` lies within
`L + ε + k * δ` of the values of the map between its endpoints. -/
theorem dyadicChord {X : Type u} [MetricSpace X] {δ L ε a b : ℝ}
    (hgeo : Geodesic X) (hslim : UniformlySlim X δ) (hL : 1 ≤ L) (_hε : 0 ≤ ε)
    (q : Icc a b → X)
    (hq : ∀ s t : Icc a b, dist (q s) (q t) ≤ L * |(s : ℝ) - (t : ℝ)| + ε)
    (k : ℕ) (s t : Icc a b) (hst : |(s : ℝ) - (t : ℝ)| ≤ (2 : ℝ) ^ k)
    (γ : GeodesicSegment (q s) (q t)) (v : I) :
    ∃ r : Icc a b, (r : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) ∧
      dist (γ.val v) (q r) ≤ L + ε + (k : ℝ) * δ := by
  induction k generalizing s t v with
  | zero =>
    refine ⟨s, left_mem_uIcc, ?_⟩
    have hwidth : |(s : ℝ) - (t : ℝ)| ≤ 1 := by simpa only [pow_zero] using hst
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hend : dist (q s) (q t) ≤ L + ε :=
      (hq s t).trans (add_le_add_left (mul_le_of_le_one_right hL₀ hwidth) ε)
    calc
      dist (γ.val v) (q s) = (v : ℝ) * dist (q s) (q t) := by
        rw [dist_comm, SegmentLaws.dist_source]
      _ ≤ dist (q s) (q t) := mul_le_of_le_one_left dist_nonneg v.property.2
      _ ≤ L + ε + ((0 : ℕ) : ℝ) * δ := by simpa using hend
  | succ k ih =>
    let m : Icc a b := ⟨((s : ℝ) + (t : ℝ)) / 2,
      by linarith [s.property.1, t.property.1],
      by linarith [s.property.2, t.property.2]⟩
    have hm : (m : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) := by
      change ((s : ℝ) + (t : ℝ)) / 2 ∈ uIcc (s : ℝ) (t : ℝ)
      rcases le_total (s : ℝ) (t : ℝ) with h | h
      · exact mem_uIcc_of_le (by linarith) (by linarith)
      · exact mem_uIcc_of_ge (by linarith) (by linarith)
    have half (d : ℝ) (hd : d = ((s : ℝ) - (t : ℝ)) / 2) :
        |d| ≤ (2 : ℝ) ^ k := by
      rw [hd, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      rw [pow_succ] at hst
      linarith only [hst]
    have htm : |(t : ℝ) - (m : ℝ)| ≤ (2 : ℝ) ^ k := by
      rw [abs_sub_comm]
      apply half
      change ((s : ℝ) + (t : ℝ)) / 2 - (t : ℝ) = _
      ring
    have hms : |(m : ℝ) - (s : ℝ)| ≤ (2 : ℝ) ^ k := by
      rw [abs_sub_comm]
      apply half
      change (s : ℝ) - ((s : ℝ) + (t : ℝ)) / 2 = _
      ring
    have hsegments := SegmentLaws.geodesic_iff_normalized.mp hgeo
    obtain ⟨γtm⟩ := hsegments (q t) (q m)
    obtain ⟨γms⟩ := hsegments (q m) (q s)
    let vertices : Fin 3 → X := ![q s, q t, q m]
    let T : GeodesicTriangle X :=
      { v := vertices
        side := Fin.cases (motive := fun i => GeodesicSegment (vertices i) (vertices (i + 1)))
          γ (Fin.cases γtm (Fin.cases γms (fun i => Fin.elim0 i))) }
    obtain ⟨z, hz, hvz⟩ := (hslim.2 T).2 0 (γ.val v) ⟨v, rfl⟩
    obtain ⟨⟨j, hj⟩, hjz⟩ := mem_iUnion.mp hz
    obtain ⟨w, rfl⟩ := hjz
    have lift_witness {s' t' : Icc a b} (γ' : GeodesicSegment (q s') (q t'))
        (hwidth : |(s' : ℝ) - (t' : ℝ)| ≤ (2 : ℝ) ^ k)
        (hsub : uIcc (s' : ℝ) (t' : ℝ) ⊆ uIcc (s : ℝ) (t : ℝ))
        (hnear : dist (γ.val v) (γ'.val w) ≤ δ) :
        ∃ r : Icc a b, (r : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) ∧
          dist (γ.val v) (q r) ≤ L + ε + ((k + 1 : ℕ) : ℝ) * δ := by
      obtain ⟨r, hr, hdist⟩ := ih s' t' hwidth γ' w
      refine ⟨r, hsub hr, ?_⟩
      calc
        dist (γ.val v) (q r) ≤ dist (γ.val v) (γ'.val w) + dist (γ'.val w) (q r) :=
          dist_triangle _ _ _
        _ ≤ δ + (L + ε + (k : ℝ) * δ) := add_le_add hnear hdist
        _ = L + ε + ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hjcases with rfl | rfl | rfl
    · exact (hj rfl).elim
    · exact lift_witness γtm htm (uIcc_subset_uIcc right_mem_uIcc hm) hvz
    · exact lift_witness γms hms (uIcc_subset_uIcc hm left_mem_uIcc) hvz

end Geo05
