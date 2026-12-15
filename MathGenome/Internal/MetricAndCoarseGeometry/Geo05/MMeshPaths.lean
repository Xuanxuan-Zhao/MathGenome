import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MMeshPaths
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Interpolating finite uniform meshes in geodesic spaces. -/

open Set unitInterval
open scoped NNReal

namespace Geo05

universe u

/-- The time of a vertex in a uniform mesh. -/
noncomputable abbrev meshTime {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) : I :=
  Specs.MMeshPaths.meshTimeValue hn i

variable {X : Type u} [MetricSpace X]

/-- Join unit-time segments with the same speed, controlling distances across the joins. -/
private theorem exists_meshInterpolation (hX : Geodesic X) (x : ℕ → X) (c : ℝ)
    (n : ℕ) (hstep : ∀ i < n, dist (x i) (x (i + 1)) = c) :
    ∃ f : ℝ → X, (∀ i : ℕ, i ≤ n → f i = x i) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ n → dist (f s) (f t) ≤ (t - s) * c := by
  induction n with
  | zero =>
    refine ⟨fun _ => x 0, ?_, ?_⟩
    · intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
    · intro s t hs hst ht
      have h : t - s = 0 := by push_cast at ht; linarith
      rw [dist_self, h, zero_mul]
  | succ n ih =>
    obtain ⟨f, hf, hbound⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨p⟩ := SegmentLaws.geodesic_iff_normalized.mp hX (x n) (x (n + 1))
    let param (t : ℝ) := projIcc (0 : ℝ) 1 zero_le_one (t - n)
    let g (t : ℝ) := if t ≤ n then f t else p.val (param t)
    have param_val (t : ℝ) (ht : (n : ℝ) ≤ t) (ht' : t ≤ (n : ℝ) + 1) :
        (param t : ℝ) = t - n := by
      change ((projIcc _ _ zero_le_one (t - n) : I) : ℝ) = _
      rw [projIcc_of_mem zero_le_one (show t - (n : ℝ) ∈ Icc (0 : ℝ) 1 from
        ⟨sub_nonneg.mpr ht, sub_le_iff_le_add.mpr (by simpa [add_comm] using ht')⟩)]
    have param_start : param n = 0 := Subtype.ext (by
      change (param n : ℝ) = 0
      rw [param_val _ le_rfl (by linarith), sub_self])
    have param_end : param ((n : ℝ) + 1) = 1 := Subtype.ext (by
      change (param ((n : ℝ) + 1) : ℝ) = 1
      rw [param_val _ (by linarith) le_rfl]
      ring)
    have g_old (t : ℝ) (ht : t ≤ (n : ℝ)) : g t = f t := ite_eq_left ht
    have g_new (t : ℝ) (ht : (n : ℝ) ≤ t) : g t = p.val (param t) := by
      by_cases h : t ≤ (n : ℝ)
      · rw [le_antisymm h ht, g_old _ le_rfl, hf n le_rfl, param_start, p.val.source]
      · exact ite_eq_right h
    have new_bound (s t : ℝ) (hs : (n : ℝ) ≤ s) (hst : s ≤ t)
        (ht : t ≤ (n : ℝ) + 1) :
        dist (g s) (g t) = (t - s) * c := by
      rw [g_new s hs, g_new t (hs.trans hst), p.property, hstep n (Nat.lt_succ_self n)]
      have hd : dist (param s) (param t) = t - s := by
        change |(param s : ℝ) - (param t : ℝ)| = _
        rw [param_val s hs (hst.trans ht), param_val t (hs.trans hst) ht]
        rw [abs_of_nonpos (by linarith : s - (n : ℝ) - (t - n) ≤ 0)]
        ring
      rw [hd]
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · push_cast
        rw [g_new _ (by linarith), param_end, p.val.target]
      · have hi' := Nat.le_of_lt_succ hi
        rw [g_old _ (Nat.cast_le.mpr hi'), hf i hi']
    · intro s t hs hst ht
      push_cast at ht
      by_cases ht' : t ≤ (n : ℝ)
      · rw [g_old t ht', g_old s (hst.trans ht')]
        exact hbound s t hs hst ht'
      · by_cases hs' : (n : ℝ) ≤ s
        · exact le_of_eq (new_bound s t hs' hst ht)
        · have hsn : s ≤ (n : ℝ) := le_of_not_ge hs'
          have hnt : (n : ℝ) ≤ t := le_of_not_ge ht'
          calc
            dist (g s) (g t) ≤ dist (g s) (g n) + dist (g n) (g t) :=
              dist_triangle _ _ _
            _ ≤ ((n : ℝ) - s) * c + (t - n) * c := by
              rw [new_bound _ _ le_rfl hnt ht, g_old _ hsn, g_old _ le_rfl]
              exact add_le_add_left (hbound s n hs hsn le_rfl) _
            _ = (t - s) * c := by ring

/-- Every tuple having the distances of a uniform geodesic mesh lies on a
constant-speed geodesic at the prescribed times. -/
theorem exists_geodesicPath_interpolating (hX : Geodesic X) {n : ℕ}
    (hn : 0 < n) (x : Fin (n + 1) → X)
    (hx : ∀ i j, dist (x i) (x j) =
      |(i.val : ℝ) - (j.val : ℝ)| * dist (x 0) (x (Fin.last n)) / n) :
    ∃ γ : GeodesicPath X, ∀ i, GeodesicPath.eval (meshTime hn i) γ = x i := by
  let y (i : ℕ) := x ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let D : ℝ := dist (x 0) (x (Fin.last n))
  have hy (i : Fin (n + 1)) : y i.val = x i := by
    unfold y
    congr 1
    exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  have hy0 : y 0 = x 0 := hy 0
  have hyn : y n = x (Fin.last n) := hy (Fin.last n)
  have hstep (i : ℕ) (hi : i < n) : dist (y i) (y (i + 1)) = D / n := by
    let a : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hi)⟩
    let b : Fin (n + 1) := ⟨i + 1, Nat.succ_lt_succ hi⟩
    change dist (y a.val) (y b.val) = _
    rw [hy a, hy b, hx a b]
    change |(i : ℝ) - ((i + 1 : ℕ) : ℝ)| * D / n = D / n
    push_cast
    rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_neg, abs_one, one_mul]
  obtain ⟨f, hf, hbound⟩ := exists_meshInterpolation hX y (D / n) n hstep
  let g (t : I) : X := f ((t : ℝ) * n)
  let L : ℝ≥0 := ⟨D, dist_nonneg⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ordered (s t : I) (hst : (s : ℝ) ≤ t) : dist (g s) (g t) ≤ L * dist s t := by
    have hs := mul_nonneg s.property.1 hnR.le
    have ht := mul_le_of_le_one_left hnR.le t.property.2
    have hst' := mul_le_mul_of_nonneg_right hst hnR.le
    refine (hbound _ _ hs hst' ht).trans_eq ?_
    change ((t : ℝ) * n - (s : ℝ) * n) * (D / n) = D * |(s : ℝ) - (t : ℝ)|
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    field_simp
    ring
  have hg : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun s t => by
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · exact ordered s t hst
    · rw [dist_comm (g s) (g t), dist_comm s t]
      exact ordered t s hts
  have hg0 : g 0 = x 0 := by
    change f (0 * (n : ℝ)) = x 0
    rw [zero_mul]
    simpa only [Nat.cast_zero] using (hf 0 (Nat.zero_le n)).trans hy0
  have hg1 : g 1 = x (Fin.last n) := by
    change f (1 * (n : ℝ)) = x (Fin.last n)
    rw [one_mul, hf n le_rfl, hyn]
  let p : Path (x 0) (x (Fin.last n)) := ⟨⟨g, hg.continuous⟩, hg0, hg1⟩
  have hp := SegmentLaws.isGeodesicSegment_of_lipschitz p hg (L := L) rfl
  refine ⟨⟨p.toContinuousMap, ?_⟩, ?_⟩
  · intro s t
    change dist (g s) (g t) = dist s t * dist (g 0) (g 1)
    rw [hg0, hg1]
    exact hp s t
  · intro i
    change f (((i.val : ℝ) / n) * n) = x i
    rw [div_mul_cancel₀ _ hnR.ne']
    exact (hf i.val (Nat.le_of_lt_succ i.isLt)).trans (hy i)

end Geo05
