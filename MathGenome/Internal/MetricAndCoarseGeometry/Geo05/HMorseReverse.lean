import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HMorseReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set unitInterval

namespace Geo05

universe u

/-- Reverse the chord-to-image distance bound for a possibly discontinuous quasigeodesic. -/
theorem morse_reverse {X : Type u} [MetricSpace X] {a b lam ε D₀ : ℝ} (hab : a ≤ b)
    (q : Icc a b → X)
    (γ : GeodesicSegment (q ⟨a, le_rfl, hab⟩) (q ⟨b, hab, le_rfl⟩))
    (hq : IsQuasiIsometricEmbeddingWith lam ε q)
    (hD : 0 ≤ D₀)
    (hnear : ∀ s : I, Metric.infDist (γ.val s) (range q) ≤ D₀)
    (t : Icc a b) :
    ∃ s : I, dist (q t) (γ.val s) ≤ lam ^ 2 * (2 * (D₀ + 1) + ε) + ε + D₀ + 1 := by
  let left : Set X := q '' Iic t
  let right : Set X := q '' Ici t
  have htLeft : q t ∈ left := ⟨t, by simp, rfl⟩
  have htRight : q t ∈ right := ⟨t, by simp, rfl⟩
  let A : Set I := {s | Metric.infDist (γ.val s) left ≤ D₀}
  let B : Set I := {s | Metric.infDist (γ.val s) right ≤ D₀}
  have hA : IsClosed A :=
    isClosed_le ((Metric.continuous_infDist_pt left).comp γ.val.continuous) continuous_const
  have hB : IsClosed B :=
    isClosed_le ((Metric.continuous_infDist_pt right).comp γ.val.continuous) continuous_const
  have h0 : (0 : I) ∈ A := by
    change Metric.infDist (γ.val 0) left ≤ D₀
    rw [γ.val.source, Metric.infDist_zero_of_mem]
    · exact hD
    · exact ⟨⟨a, le_rfl, hab⟩, t.property.1, rfl⟩
  have h1 : (1 : I) ∈ B := by
    change Metric.infDist (γ.val 1) right ≤ D₀
    rw [γ.val.target, Metric.infDist_zero_of_mem]
    · exact hD
    · exact ⟨⟨b, hab, le_rfl⟩, t.property.2, rfl⟩
  have hcover : (univ : Set I) ⊆ A ∪ B := by
    intro s _
    change Metric.infDist (γ.val s) left ≤ D₀ ∨ Metric.infDist (γ.val s) right ≤ D₀
    by_contra! h
    let r := min (Metric.infDist (γ.val s) left) (Metric.infDist (γ.val s) right)
    have hr : D₀ < r := lt_min h.1 h.2
    have hle : r ≤ Metric.infDist (γ.val s) (range q) := by
      apply (Metric.le_infDist ⟨q t, mem_range_self t⟩).2
      rintro _ ⟨v, rfl⟩
      rcases le_total v t with hv | hv
      · exact (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem (s := left) ⟨v, hv, rfl⟩)
      · exact (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem (s := right) ⟨v, hv, rfl⟩)
    exact hr.not_ge (hle.trans (hnear s))
  obtain ⟨s, -, hsA, hsB⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_univ : IsPreconnected (univ : Set I))
    A B hA hB hcover ⟨0, mem_univ _, h0⟩ ⟨1, mem_univ _, h1⟩
  obtain ⟨_, ⟨l, hl, rfl⟩, hls⟩ :=
    (Metric.infDist_lt_iff ⟨q t, htLeft⟩).1
      ((show Metric.infDist (γ.val s) left ≤ D₀ from hsA).trans_lt (lt_add_one D₀))
  obtain ⟨_, ⟨r, hr, rfl⟩, hrs⟩ :=
    (Metric.infDist_lt_iff ⟨q t, htRight⟩).1
      ((show Metric.infDist (γ.val s) right ≤ D₀ from hsB).trans_lt (lt_add_one D₀))
  have hdist : dist (q l) (q r) ≤ 2 * (D₀ + 1) := by
    have htri := dist_triangle (q l) (γ.val s) (q r)
    rw [dist_comm (q l) (γ.val s)] at htri
    linarith
  obtain ⟨hlam, _, hq⟩ := hq
  have hlamPos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hlr : dist l r ≤ lam * (2 * (D₀ + 1) + ε) := by
    have hlow := (hq l r).1.trans hdist
    have hdiv : dist l r / lam ≤ 2 * (D₀ + 1) + ε := by
      rw [div_eq_mul_inv, mul_comm (dist l r)]
      linarith
    simpa only [mul_comm (2 * (D₀ + 1) + ε) lam] using (div_le_iff₀ hlamPos).mp hdiv
  have htl : dist t l ≤ dist l r := by
    change |(t : ℝ) - (l : ℝ)| ≤ |(l : ℝ) - (r : ℝ)|
    have hl' : (l : ℝ) ≤ t := hl
    have hr' : (t : ℝ) ≤ r := hr
    rw [abs_of_nonneg (sub_nonneg.mpr hl'), abs_of_nonpos (sub_nonpos.mpr (hl'.trans hr'))]
    linarith
  refine ⟨s, ?_⟩
  calc
    dist (q t) (γ.val s) ≤ dist (q t) (q l) + dist (q l) (γ.val s) := dist_triangle _ _ _
    _ ≤ (lam * dist t l + ε) + (D₀ + 1) := by
      rw [dist_comm (q l) (γ.val s)]
      exact add_le_add (hq t l).2 hls.le
    _ ≤ lam * (lam * (2 * (D₀ + 1) + ε)) + ε + (D₀ + 1) :=
      add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left (htl.trans hlr) hlamPos.le) ε) _
    _ = lam ^ 2 * (2 * (D₀ + 1) + ε) + ε + D₀ + 1 := by ring

end Geo05
