import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlimExtrema
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HShortBridge
import Mathlib.Tactic.Linarith

open Set unitInterval

namespace Geo05

open LinearAlgebraicGroups.Geometry.GeodesicSegment (subpath reverse)

variable {X : Type*} [MetricSpace X]

private theorem endpoints_mem_otherSides (T : GeodesicTriangle X) (i : Fin 3) :
    T.v i ∈ otherTriangleSides T i ∧ T.v (i + 1) ∈ otherTriangleSides T i := by
  have h₂ : i + 2 ≠ i := by fin_cases i <;> decide
  have h₁ : i + 1 ≠ i := by fin_cases i <;> decide
  have hcycle : i + 2 + 1 = i := by fin_cases i <;> decide
  constructor
  · apply mem_iUnion.mpr
    refine ⟨⟨i + 2, h₂⟩, 1, ?_⟩
    exact (T.side (i + 2)).val.target.trans (congrArg T.v hcycle)
  · exact mem_iUnion.mpr ⟨⟨i + 1, h₁⟩, 0, (T.side (i + 1)).val.source⟩

private theorem exists_centered_subsegment {a b : X} (ab : GeodesicSegment a b) (t : I)
    {r : ℝ} (hr : 0 < r) (ha : r ≤ dist a (ab.val t)) (hb : r ≤ dist (ab.val t) b) :
    ∃ l h : I, dist (ab.val l) (ab.val t) = r ∧ dist (ab.val h) (ab.val t) = r ∧
      dist (ab.val l) (ab.val h) = 2 * r ∧
      ∃ s : I, (subpath ab l h).val s = ab.val t := by
  have hd : 0 < dist a b := by
    rw [SegmentLaws.dist_source] at ha
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos t.property.1 h
    linarith
  let d := r / dist a b
  have hd0 : 0 ≤ d := div_nonneg hr.le hd.le
  have hl : d ≤ (t : ℝ) := (div_le_iff₀ hd).2 (by rwa [SegmentLaws.dist_source] at ha)
  have hh : d ≤ 1 - (t : ℝ) := (div_le_iff₀ hd).2 (by rwa [SegmentLaws.dist_target] at hb)
  let l : I := ⟨(t : ℝ) - d, sub_nonneg.mpr hl, by linarith [t.property.2]⟩
  let h : I := ⟨(t : ℝ) + d, add_nonneg t.property.1 hd0, by linarith⟩
  have hmul : d * dist a b = r := div_mul_cancel₀ _ hd.ne'
  have hlt : l ≤ t := sub_le_self _ hd0
  have hth : t ≤ h := le_add_of_nonneg_right hd0
  refine ⟨l, h, ?_, ?_, ?_, ?_⟩
  · rw [ab.property, Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (l : ℝ) ≤ (t : ℝ) from hlt))]
    change ((t : ℝ) - ((t : ℝ) - d)) * dist a b = r
    rw [sub_sub_cancel, hmul]
  · rw [ab.property, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (h : ℝ) from hth))]
    change (((t : ℝ) + d) - (t : ℝ)) * dist a b = r
    rw [add_sub_cancel_left, hmul]
  · rw [ab.property, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (show (l : ℝ) ≤ (h : ℝ) from hlt.trans hth))]
    change ((t : ℝ) + d - ((t : ℝ) - d)) * dist a b = 2 * r
    linear_combination 2 * hmul
  · obtain ⟨s, hs⟩ : ∃ s : I, t = Icc.convexComb l h s :=
      ⟨_, Icc.eq_convexComb hlt hth⟩
    refine ⟨s, ?_⟩
    rw [SegmentLaws.subpath_apply, ← hs]

private def chosenTriangle {a b c : X} (ab : GeodesicSegment a b)
    (bc : GeodesicSegment b c) (ac : GeodesicSegment a c) : GeodesicTriangle X where
  v := Fin.cases a (Fin.cases b (fun _ => c))
  side := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact ab
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact bc
      · intro k
        have hk : k = 0 := Subsingleton.elim _ _
        subst k
        exact reverse ac

private theorem close_to_other_segments {a b c : X} (ab : GeodesicSegment a b)
    (bc : GeodesicSegment b c) (ac : GeodesicSegment a c) (s : I)
    {P δ : ℝ} (hP : dist a b + dist b c + dist c a ≤ P)
    (hδ : slimnessFunction X P ≤ δ) :
    ∃ q : X, dist (ab.val s) q ≤ δ ∧
      ((∃ t : I, bc.val t = q) ∨ (∃ t : I, ac.val t = q)) := by
  let T := chosenTriangle ab bc ac
  have hperim : T.perimeter ≤ P := by
    change (∑ j : Fin 3, dist (T.v j) (T.v (j + 1))) ≤ P
    rw [Fin.sum_univ_three]
    exact hP
  have hslim : SlimTriangle T δ := (slimTriangle_iff_triangleSlimness_le T δ).2
    ((triangleSlimness_le_slimnessFunction T P hperim).trans hδ)
  obtain ⟨q, hq, hdist⟩ := hslim.2 0 (ab.val s) ⟨s, rfl⟩
  refine ⟨q, hdist, ?_⟩
  obtain ⟨⟨j, hj⟩, hjq⟩ := mem_iUnion.mp hq
  obtain ⟨t, ht⟩ := hjq
  fin_cases j
  · exact (hj rfl).elim
  · exact Or.inl ⟨t, ht⟩
  · exact Or.inr ⟨σ t, (SegmentLaws.reverse_apply ac t).symm.trans ht⟩

/-- Localize the point of maximal slimness to a short bridge toward the other sides. -/
theorem exists_shortBridge [Nonempty X] (hgeo : Geodesic X)
    (T : GeodesicTriangle X) (i : Fin 3) (x y : X) (ell : ℝ)
    (hell : 1 ≤ ell) (hx : x ∈ triangleSide T i) (_hy : y ∈ otherTriangleSides T i)
    (hslim : triangleSlimness T = ell)
    (hinf : Metric.infDist x (otherTriangleSides T i) = ell)
    (_hxy : dist x y = ell)
    (hsmall : ∀ t ≥ ell, slimnessFunction X t ≤ (1 / 100 : ℝ) * t)
    (xy : GeodesicSegment x y) (s : I) (hz : dist x (xy.val s) = ell / 3) :
    ∃ w ∈ otherTriangleSides T i,
      dist w x ≤ 4 * ell / 3 ∧ dist w (xy.val s) ≤ 5 * ell / 3 ∧
      ∃ (zw : GeodesicSegment (xy.val s) w) (r : I),
        dist x (zw.val r) ≤ (16 / 3 : ℝ) * (1 / 100 : ℝ) * ell := by
  let z := xy.val s
  have hz' : dist x z = ell / 3 := hz
  have lower (w : X) (hw : w ∈ otherTriangleSides T i) : ell ≤ dist x w :=
    hinf ▸ Metric.infDist_le_dist_of_mem hw
  have ha := lower _ (endpoints_mem_otherSides T i).1
  have hb := lower _ (endpoints_mem_otherSides T i).2
  rw [dist_comm x] at ha
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨l, h, hl, hh, hlh, m, hm⟩ :=
    exists_centered_subsegment (T.side i) t (r := ell / 3)
      (by linarith) (by linarith) (by linarith)
  let x₁ := (T.side i).val l
  let x₂ := (T.side i).val h
  let x := (T.side i).val t
  change dist x₁ x = ell / 3 at hl
  change dist x₂ x = ell / 3 at hh
  change dist x₁ x₂ = 2 * (ell / 3) at hlh
  have segments := geodesic_iff_normalized.mp hgeo
  obtain ⟨x₁z⟩ := segments x₁ z
  obtain ⟨x₂z⟩ := segments x₂ z
  have h₁z : dist x₁ z ≤ 2 * ell / 3 := by linarith [dist_triangle x₁ x z]
  have h₂z : dist x₂ z ≤ 2 * ell / 3 := by linarith [dist_triangle x₂ x z]
  -- Compare the point on the original subsegment with the two sides toward z.
  have hp₁ : dist x₁ x₂ + dist x₂ z + dist z x₁ ≤ 2 * ell := by
    rw [dist_comm z x₁]
    linarith
  obtain ⟨u, hu, huSide⟩ :=
    close_to_other_segments (subpath (T.side i) l h) x₂z x₁z m hp₁
      (hsmall _ (by linarith))
  rw [hm] at hu
  have localize :
      ∃ (p : X) (pz : GeodesicSegment p z),
        p ∈ triangleSide T i ∧ dist p x = ell / 3 ∧ ∃ t : I, pz.val t = u := by
    rcases huSide with h₂ | h₁
    · exact ⟨x₂, x₂z, ⟨h, rfl⟩, hh, h₂⟩
    · exact ⟨x₁, x₁z, ⟨l, rfl⟩, hl, h₁⟩
  obtain ⟨p, pz, hp, hpx, t', rfl⟩ := localize
  obtain ⟨w, hw, hpw⟩ := ((slimTriangle_iff_triangleSlimness_le T ell).2 hslim.le).2 i p hp
  have hwx : dist w x ≤ 4 * ell / 3 := by
    calc
      dist w x ≤ dist w p + dist p x := dist_triangle w p x
      _ ≤ 4 * ell / 3 := by rw [dist_comm w p, hpx]; linarith
  have hwz : dist w z ≤ 5 * ell / 3 := by linarith [dist_triangle w x z]
  have hpz : dist p z ≤ 2 * ell / 3 := by linarith [dist_triangle p x z]
  obtain ⟨pw⟩ := segments p w
  obtain ⟨zw⟩ := segments z w
  have hp₂ : dist p z + dist z w + dist w p ≤ 10 * ell / 3 := by
    rw [dist_comm w p]
    linarith only [hpz, hpw, dist_triangle z p w, dist_comm z p]
  obtain ⟨v, hv, hvSide⟩ := close_to_other_segments pz zw pw t' hp₂
    (hsmall _ (by linarith))
  have hxv : dist x v ≤ (16 / 3 : ℝ) * (1 / 100 : ℝ) * ell := by
    linarith [dist_triangle x (pz.val t') v]
  refine ⟨w, hw, hwx, hwz, zw, ?_⟩
  rcases hvSide with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r, hxv⟩
  · -- Additivity on pw would put w strictly closer to x than the infimum distance.
    have hadd : dist p (pw.val r) + dist (pw.val r) w = dist p w := by
      rw [SegmentLaws.dist_source, SegmentLaws.dist_target]
      ring
    exfalso
    linarith [lower w hw, dist_triangle x (pw.val r) w, dist_triangle p (pw.val r) x,
      dist_comm (pw.val r) x]

end Geo05
