import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChartMesh
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChartTuples
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KEndpointCharts
import Batteries.Tactic.OpenPrivate

/-! Isometric endpoint charts for the uniform metric on based local geodesics. -/

open Set unitInterval
open scoped ENNReal

namespace Geo05.KEndpointCharts

open KChartGrid (right halfway)
open ChartMeshSpec (meshTime)
open EndpointChartSpec (Interpolates Samples ChartsAt)
open LocalGeodesic (endpoint)
open private restrictSegment from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChartGrid
open private dist_parameter dist_convexComb from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLocalJoins

universe u

variable {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}

private def next (i : Fin n) (hi : i.val + 1 < n) : Fin n :=
  ⟨i.val + 1, hi⟩

private theorem order_pos (G : KChartGrid o δ n) : 0 < (n : ℝ) := by
  exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide : 0 < 2) G.order_ge_two)

private theorem time_zero (n : ℕ) : meshTime (0 : Fin (n + 1)) = 0 := by
  apply Subtype.ext
  simp [meshTime]

private theorem time_last (hn : 0 < (n : ℝ)) : meshTime (Fin.last n) = 1 := by
  apply Subtype.ext
  exact div_self hn.ne'

private theorem scaled_time (hn : 0 < (n : ℝ)) (j : Fin (n + 1)) :
    (meshTime j : ℝ) * n = j.val :=
  div_mul_cancel₀ _ hn.ne'

private theorem time_le (hn : 0 < (n : ℝ)) {i j : Fin (n + 1)} (h : i.val ≤ j.val) :
    meshTime i ≤ meshTime j := by
  change (i.val : ℝ) / n ≤ (j.val : ℝ) / n
  gcongr

private theorem edge_span (hn : 0 < (n : ℝ)) (i : Fin n) :
    (meshTime i.succ : ℝ) - (meshTime i.castSucc : ℝ) = 1 / n := by
  apply (eq_div_iff hn.ne').2
  rw [sub_mul, scaled_time hn, scaled_time hn]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private theorem pair_span (hn : 0 < (n : ℝ)) (i : Fin n) (hi : i.val + 1 < n) :
    (meshTime (right i hi) : ℝ) - (meshTime i.castSucc : ℝ) = 2 / n := by
  apply (eq_div_iff hn.ne').2
  rw [sub_mul, scaled_time hn, scaled_time hn]
  simp [right, ChartGridSpec.right, Nat.cast_add]

private theorem midpoint_time (hn : 0 < (n : ℝ)) (i : Fin n) (hi : i.val + 1 < n) :
    Icc.convexComb (meshTime i.castSucc) (meshTime (right i hi)) halfway = meshTime i.succ := by
  apply Subtype.ext
  apply (mul_left_inj' hn.ne').mp
  rw [Icc.coe_convexComb, add_mul, mul_assoc, mul_assoc, scaled_time hn, scaled_time hn,
    scaled_time hn]
  change (1 - 1 / 2) * (i.val : ℝ) + (1 / 2) * (↑(i.val + 2) : ℝ) = ↑(i.val + 1)
  push_cast
  ring

private theorem edge_cover (hn : 0 < (n : ℝ)) (t : I) :
    ∃ i : Fin n, meshTime i.castSucc ≤ t ∧ t ≤ meshTime i.succ := by
  have h₀ : 0 ≤ (t : ℝ) * n := mul_nonneg t.property.1 hn.le
  rcases lt_or_eq_of_le t.property.2 with ht | ht
  · have hi : ⌊(t : ℝ) * (n : ℝ)⌋₊ < n :=
      (Nat.floor_lt h₀).2 (by nlinarith only [mul_lt_mul_of_pos_right ht hn])
    refine ⟨⟨_, hi⟩, ?_, ?_⟩
    · exact (div_le_iff₀ hn).2 (Nat.floor_le h₀)
    · exact (le_div_iff₀ hn).2 (by
        simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one] using
          (Nat.lt_floor_add_one ((t : ℝ) * n)).le)
  · have hn' : 0 < n := by exact_mod_cast hn
    let i : Fin n := ⟨n - 1, by omega⟩
    have hi : i.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
    have ht' : t = 1 := Subtype.ext ht
    exact ⟨i, (ht' ▸ (meshTime i.castSucc).property.2), by rw [hi, time_last hn, ht']⟩

private theorem edge_coordinates (hn : 0 < (n : ℝ)) (t : I) :
    ∃ (i : Fin n) (a : I),
      t = Icc.convexComb (meshTime i.castSucc) (meshTime i.succ) a := by
  obtain ⟨i, h₀, h₁⟩ := edge_cover hn t
  exact ⟨i, _, Icc.eq_convexComb h₀ h₁⟩

private theorem edge_endpoints_in {G : KChartGrid o δ n} {p : Fin (n + 1) → X}
    (hp : G.Perturbation p) (i : Fin n) {C : Set X}
    (hC : Metric.ball (G.vertices i.castSucc) (6 * δ) ⊆ C) :
    p i.castSucc ∈ C ∧ p i.succ ∈ C := by
  refine ⟨hC ?_, hC ?_⟩
  · exact (hp.2 _).trans_lt (by linarith [G.radius_pos])
  · have h := dist_triangle (p i.succ) (G.vertices i.succ) (G.vertices i.castSucc)
    rw [dist_comm (G.vertices i.succ)] at h
    exact h.trans_lt (by linarith [hp.2 i.succ, G.edge_lt i, G.radius_pos])

private theorem edge_unique {G : KChartGrid o δ n} {p : Fin (n + 1) → X}
    (hp : G.Perturbation p) (i : Fin n) :
    Nonempty (Unique (GeodesicSegment (p i.castSucc) (p i.succ))) := by
  obtain ⟨C, hC, hc, hcat⟩ := G.region i.castSucc
  obtain ⟨ha, hb⟩ := edge_endpoints_in hp i hC
  exact uniqueSegmentInRegion hc hcat ha hb

/-- Compare two interpolants at the same fraction of the same grid edge. -/
theorem interpolantDist : EndpointChartSpec.interpolantDist.{u} := by
  intro X _ o δ n G y y' p p' c c' hp hp' hc hc' t
  obtain ⟨i, a, rfl⟩ := edge_coordinates (order_pos G) t
  obtain ⟨s, hs⟩ := hc i
  obtain ⟨s', hs'⟩ := hc' i
  obtain ⟨C, hC, hconv, hcat⟩ := G.region i.castSucc
  obtain ⟨ha, hb⟩ := edge_endpoints_in hp.1 i hC
  obtain ⟨ha', hb'⟩ := edge_endpoints_in hp'.1 i hC
  have h := KConvexity.distAlongSegments hcat
    (restrictSegment hconv (a := ⟨_, ha⟩) (b := ⟨_, hb⟩) s)
    (restrictSegment hconv (a := ⟨_, ha'⟩) (b := ⟨_, hb'⟩) s') a
  rw [hs, hs', Icc.coe_convexComb]
  change dist (s.val a) (s'.val a) ≤
    ((1 - (a : ℝ)) * (meshTime i.castSucc : ℝ) + (a : ℝ) * (meshTime i.succ : ℝ)) *
      dist y y'
  refine (show dist (s.val a) (s'.val a) ≤
    (1 - (a : ℝ)) * dist (p i.castSucc) (p' i.castSucc) +
      (a : ℝ) * dist (p i.succ) (p' i.succ) from h).trans ?_
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (KChartTuples.solutionDist G hp hp' _) (sub_nonneg.mpr a.property.2))
    (mul_le_mul_of_nonneg_left (KChartTuples.solutionDist G hp hp' _) a.property.1)

private theorem segmentOn {c : C(I, X)} {v : ℝ} (hv : IsLocalGeodesicWithSpeed c v)
    {a b : I} (hab : a ≤ b) {C : Set X} (hcat : CAT 0 C) (hC : MapsTo c (Icc a b) C) :
    ∃ s : GeodesicSegment (c a) (c b),
      ∀ t : I, s.val t = c (Icc.convexComb a b t) := by
  let p : Path (c a) (c b) :=
    ⟨⟨c ∘ Icc.convexComb a b, c.continuous.comp (Icc.continuous_convexComb a b)⟩,
      by simp, by simp⟩
  have h (s t : I) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      dist (c s) (c t) = v * dist s t := by
    rw [dist_parameter]
    exact KLocalJoins.distOnSubinterval s t C hv hcat
      (fun _ hx => hC (uIcc_subset_Icc hs ht hx))
  refine ⟨⟨p, fun s t => ?_⟩, fun _ => rfl⟩
  change dist (c (Icc.convexComb a b s)) (c (Icc.convexComb a b t)) = _
  rw [h _ _ ⟨Icc.le_convexComb hab _, Icc.convexComb_le hab _⟩
    ⟨Icc.le_convexComb hab _, Icc.convexComb_le hab _⟩, dist_convexComb,
    h _ _ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩]
  ring

/-- A local geodesic in the closed uniform ball restricts to the grid segments and satisfies the midpoint equations. -/
theorem recoverTuple : EndpointChartSpec.recoverTuple.{u} := by
  intro X _ o δ n G c hG d hd
  let p : Fin (n + 1) → X := fun i => d.val (meshTime i)
  change G.MidpointEquations (endpoint d) p ∧ Interpolates p d
  have hn := order_pos G
  obtain ⟨v, hv⟩ := c.property.2
  obtain ⟨w, hw⟩ := d.property.2
  let cPath : Path o (c.val 1) := ⟨c.val, c.property.1, rfl⟩
  have hs : v * (1 / (n : ℝ)) < δ := by
    let i : Fin n := ⟨0, by have := G.order_ge_two; omega⟩
    have h := hG.2 i
    change pathLength (cPath.subpath (meshTime i.castSucc) (meshTime i.succ)) < _ at h
    have ht : (meshTime i.castSucc : ℝ) ≤ (meshTime i.succ : ℝ) := time_le hn (by simp)
    rw [KLocalJoins.subpathLength cPath hv, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht), edge_span hn] at h
    exact (ENNReal.ofReal_lt_ofReal_iff G.radius_pos).1 h
  have hclose := (LocalGeodesic.dist_le_iff d c δ).1 hd
  have contain (i : Fin n) {b : I}
      (hb : (b : ℝ) - (meshTime i.castSucc : ℝ) ≤ 2 / n) {C : Set X}
      (hC : Metric.ball (G.vertices i.castSucc) (6 * δ) ⊆ C) :
      MapsTo d.val (Icc (meshTime i.castSucc) b) C := by
    intro t ht
    apply hC
    have hct := (KLocalJoins.lipschitz (v := ⟨v, hv.1⟩) hv).dist_le_mul t (meshTime i.castSucc)
    change dist (c.val t) (c.val (meshTime i.castSucc)) ≤ v * dist t (meshTime i.castSucc) at hct
    have ht₀ : (meshTime i.castSucc : ℝ) ≤ (t : ℝ) := ht.1
    rw [dist_parameter, abs_of_nonneg (sub_nonneg.mpr ht₀)] at hct
    have ht₁ : (t : ℝ) ≤ (b : ℝ) := ht.2
    have htime : (t : ℝ) - (meshTime i.castSucc : ℝ) ≤ 2 / n :=
      (sub_le_sub_right ht₁ _).trans hb
    have hlength := mul_le_mul_of_nonneg_left htime hv.1
    have htri := dist_triangle (d.val t) (c.val t) (c.val (meshTime i.castSucc))
    change dist (d.val t) (G.vertices i.castSucc) < 6 * δ
    rw [hG.1]
    rw [show (2 : ℝ) / n = 2 * (1 / n) by ring, ← mul_assoc, mul_comm v 2, mul_assoc] at hlength
    linarith [hclose t, G.radius_pos]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simpa only [p, time_zero] using d.property.1
  · intro i
    rw [hG.1]
    exact hclose _
  · simp only [p, time_last hn]
    rfl
  · intro i hi
    obtain ⟨C, hC, _, hcat⟩ := G.region i.castSucc
    obtain ⟨s, hs⟩ := segmentOn hw (time_le hn (by simp [right, ChartGridSpec.right]))
      hcat (contain i (pair_span hn i hi).le hC)
    exact ⟨s, (hs halfway).trans (congrArg d.val (midpoint_time hn i hi))⟩
  · intro i
    obtain ⟨C, hC, _, hcat⟩ := G.region i.castSucc
    have he : (meshTime i.succ : ℝ) - (meshTime i.castSucc : ℝ) ≤ 2 / n := by
      rw [edge_span hn]
      gcongr
      norm_num
    obtain ⟨s, hs⟩ := segmentOn hw (time_le hn (by simp)) hcat (contain i he hC)
    exact ⟨s, fun t => (hs t).symm⟩


private theorem scaled_affine (hn : 0 < (n : ℝ)) (i : Fin n) (a : I) :
    (Icc.convexComb (meshTime i.castSucc) (meshTime i.succ) a : ℝ) * n = i.val + (a : ℝ) := by
  rw [Icc.coe_convexComb, add_mul, mul_assoc, mul_assoc, scaled_time hn, scaled_time hn]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem edge_agree (hn : 0 < (n : ℝ)) {p : Fin (n + 1) → X}
    (s : ∀ i : Fin n, GeodesicSegment (p i.castSucc) (p i.succ))
    (i j : Fin n) (a b : I)
    (h : Icc.convexComb (meshTime i.castSucc) (meshTime i.succ) a =
      Icc.convexComb (meshTime j.castSucc) (meshTime j.succ) b) :
    (s i).val a = (s j).val b := by
  have equal := congrArg (fun t : I => (t : ℝ) * n) h
  rw [scaled_affine hn, scaled_affine hn] at equal
  have ordered (i j : Fin n) (a b : I)
      (hij : i.val ≤ j.val) (he : (i.val : ℝ) + (a : ℝ) = j.val + (b : ℝ)) :
      (s i).val a = (s j).val b := by
    rcases eq_or_lt_of_le hij with hij | hij
    · obtain rfl : i = j := Fin.ext hij
      obtain rfl : a = b := Subtype.ext (by linarith)
      rfl
    · have hle : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      have ha : a = 1 := Subtype.ext (by
        change (a : ℝ) = 1
        linarith [a.property.2, b.property.1])
      have hb : b = 0 := Subtype.ext (by
        change (b : ℝ) = 0
        linarith [a.property.2, b.property.1])
      have hnext : i.succ = j.castSucc := Fin.ext (by
        have hj : (i.val : ℝ) + 1 = j.val := by
          linarith [a.property.2, b.property.1]
        exact_mod_cast hj)
      rw [ha, hb, (s i).val.target, (s j).val.source, hnext]
  rcases le_total i.val j.val with hle | hle
  · exact ordered i j a b hle equal
  · exact (ordered j i b a hle equal.symm).symm

private theorem pair_neighborhood (hn : 0 < (n : ℝ)) (h₂ : 2 ≤ n) (t : I) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), ∀ s : I,
      dist s t < 1 / (2 * n) → s ∈ Icc (meshTime i.castSucc) (meshTime (right i hi)) := by
  obtain ⟨j, hj₀, hj₁⟩ := edge_cover hn t
  have lower : (j.val : ℝ) ≤ (t : ℝ) * n := (div_le_iff₀ hn).1 hj₀
  have upper : (t : ℝ) * n ≤ (j.val : ℝ) + 1 := by
    simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hn).1 hj₁
  have near (s : I) (hs : dist s t < 1 / (2 * n)) :
      (t : ℝ) * n - 1 / 2 < (s : ℝ) * n ∧ (s : ℝ) * n < (t : ℝ) * n + 1 / 2 := by
    rw [dist_parameter, abs_lt] at hs
    have h₀ := mul_lt_mul_of_pos_right hs.1 hn
    have h₁ := mul_lt_mul_of_pos_right hs.2 hn
    rw [neg_mul, sub_mul, show (1 : ℝ) / (2 * n) * n = 1 / 2 by field_simp] at h₀
    rw [sub_mul, show (1 : ℝ) / (2 * n) * n = 1 / 2 by field_simp] at h₁
    constructor <;> linarith
  have mem (i : Fin n) (hi : i.val + 1 < n) (s : I)
      (h₀ : (i.val : ℝ) ≤ (s : ℝ) * n) (h₁ : (s : ℝ) * n ≤ (i.val : ℝ) + 2) :
      s ∈ Icc (meshTime i.castSucc) (meshTime (right i hi)) := by
    refine ⟨(div_le_iff₀ hn).2 h₀, (le_div_iff₀ hn).2 ?_⟩
    simpa only [right, ChartGridSpec.right, Nat.cast_add, Nat.cast_ofNat] using h₁
  by_cases hleft : (t : ℝ) * n ≤ (j.val : ℝ) + 1 / 2
  · by_cases hj : j.val = 0
    · refine ⟨j, by omega, fun s hs => mem j _ s ?_ ?_⟩
      · simp [hj, mul_nonneg s.property.1 hn.le]
      · linarith [(near s hs).2]
    · let i : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hi : i.val + 1 < n := by dsimp [i]; have := j.isLt; omega
      have hij : (i.val : ℝ) + 1 = j.val := by
        exact_mod_cast (show j.val - 1 + 1 = j.val by omega)
      exact ⟨i, hi, fun s hs => mem i hi s (by linarith [(near s hs).1])
        (by linarith [(near s hs).2])⟩
  · by_cases hj : j.val + 1 < n
    · exact ⟨j, hj, fun s hs => mem j hj s (by linarith [(near s hs).1])
        (by linarith [(near s hs).2])⟩
    · let i : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hj' : j.val + 1 = n := by have := j.isLt; omega
      have hi : i.val + 1 < n := by dsimp [i]; omega
      have hij : (i.val : ℝ) + 1 = j.val := by
        exact_mod_cast (show j.val - 1 + 1 = j.val by omega)
      have hjn : (j.val : ℝ) + 1 = n := by exact_mod_cast hj'
      exact ⟨i, hi, fun s hs => mem i hi s (by linarith [(near s hs).1])
        (by linarith [mul_le_mul_of_nonneg_right s.property.2 hn.le])⟩

private theorem endpoint_of_interpolates (hn : 0 < (n : ℝ)) {p : Fin (n + 1) → X}
    {c : LocalGeodesic o} (hc : Interpolates p c) : endpoint c = p (Fin.last n) := by
  have hn' : 0 < n := by exact_mod_cast hn
  let i : Fin n := ⟨n - 1, by omega⟩
  have hi : i.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
  obtain ⟨s, hs⟩ := hc i
  change c.val 1 = p (Fin.last n)
  simpa only [Icc.convexComb_one, hi, time_last hn, s.val.target] using hs 1

private theorem affine_affine (l r a b t : I) :
    Icc.convexComb (Icc.convexComb l r a) (Icc.convexComb l r b) t =
      Icc.convexComb l r (Icc.convexComb a b t) := by
  apply Subtype.ext
  simp only [Icc.coe_convexComb]
  ring

private def relabel {a b a' b' : X} (s : GeodesicSegment a b)
    (ha : a' = a) (hb : b' = b) : GeodesicSegment a' b' :=
  ⟨s.val.cast ha hb, fun t r => by
    change dist (s.val t) (s.val r) = dist t r * dist a' b'
    rw [ha, hb]
    exact s.property t r⟩

private theorem pair_halves {p : Fin (n + 1) → X}
    (s : ∀ i : Fin n, GeodesicSegment (p i.castSucc) (p i.succ))
    {G : KChartGrid o δ n} (hp : G.Perturbation p)
    (i : Fin n) (hi : i.val + 1 < n) (q : GeodesicSegment (p i.castSucc) (p (right i hi)))
    (hq : q.val halfway = p i.succ) :
    (∀ t : I, (s i).val t = q.val (Icc.convexComb 0 halfway t)) ∧
    (∀ t : I, (s (next i hi)).val t = q.val (Icc.convexComb halfway 1 t)) := by
  let left : GeodesicSegment (p i.castSucc) (p i.succ) :=
    relabel (LinearAlgebraicGroups.Geometry.GeodesicSegment.subpath q 0 halfway)
      q.val.source.symm hq.symm
  let rightHalf : GeodesicSegment (p (next i hi).castSucc) (p (next i hi).succ) :=
    relabel (LinearAlgebraicGroups.Geometry.GeodesicSegment.subpath q halfway 1)
      hq.symm q.val.target.symm
  obtain ⟨hl⟩ := edge_unique hp i
  obtain ⟨hr⟩ := edge_unique hp (next i hi)
  have el : s i = left := (hl.uniq _).trans (hl.uniq _).symm
  have er : s (next i hi) = rightHalf := (hr.uniq _).trans (hr.uniq _).symm
  exact ⟨fun t => congrArg (fun z : GeodesicSegment _ _ => z.val t) el,
    fun t => congrArg (fun z : GeodesicSegment _ _ => z.val t) er⟩

private theorem edge_lengths {G : KChartGrid o δ n} {y : X} {p : Fin (n + 1) → X}
    (hp : G.MidpointEquations y p) (i : Fin n) (hi : i.val + 1 < n) :
    dist (p i.castSucc) (p i.succ) = dist (p (next i hi).castSucc) (p (next i hi).succ) := by
  obtain ⟨q, hq⟩ := hp.2.2 i hi
  change dist (p i.castSucc) (p i.succ) = dist (p i.succ) (p (right i hi))
  rw [← hq, SegmentLaws.dist_source, SegmentLaws.dist_target]
  change (1 / 2 : ℝ) * _ = (1 - 1 / 2) * _
  ring

/-- Join a fixed tuple by segments. Adjacent segments are halves of one segment, which gives the same speed across grid vertices. -/
theorem interpolate : EndpointChartSpec.interpolate.{u} := by
  classical
  intro X _ o δ n G y p hp
  have hn := order_pos G
  have h₂ := G.order_ge_two
  let first : Fin n := ⟨0, by omega⟩
  let L : ℝ := dist (p first.castSucc) (p first.succ)
  have hL (i : Fin n) : dist (p i.castSucc) (p i.succ) = L := by
    suffices ∀ k (hk : k < n),
        dist (p (Fin.castSucc (⟨k, hk⟩ : Fin n))) (p (Fin.succ (⟨k, hk⟩ : Fin n))) = L by
      exact this i.val i.isLt
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      exact (edge_lengths hp ⟨k, by omega⟩ hk).symm.trans (ih (by omega))
  let s (i : Fin n) := (Classical.choice (edge_unique hp.1 i)).default
  have existsValue (t : I) : ∃ x : X, ∃ (i : Fin n) (a : I),
      t = Icc.convexComb (meshTime i.castSucc) (meshTime i.succ) a ∧ x = (s i).val a := by
    obtain ⟨i, a, ha⟩ := edge_coordinates hn t
    exact ⟨_, i, a, ha, rfl⟩
  let f (t : I) : X := (existsValue t).choose
  have hf (i : Fin n) (a : I) :
      f (Icc.convexComb (meshTime i.castSucc) (meshTime i.succ) a) = (s i).val a := by
    obtain ⟨j, b, h, he⟩ := (existsValue (Icc.convexComb (meshTime i.castSucc)
      (meshTime i.succ) a)).choose_spec
    exact he.trans (edge_agree hn s _ _ _ _ h.symm)
  have onPair (i : Fin n) (hi : i.val + 1 < n) :
      ∀ a b : I, a ∈ Icc (meshTime i.castSucc) (meshTime (right i hi)) →
        b ∈ Icc (meshTime i.castSucc) (meshTime (right i hi)) →
        dist (f a) (f b) = (L * n) * |(a : ℝ) - (b : ℝ)| := by
    obtain ⟨q, hq⟩ := hp.2.2 i hi
    obtain ⟨hleft, hright⟩ := pair_halves s hp.1 i hi q hq
    let l := meshTime i.castSucc
    let m := meshTime i.succ
    let r := meshTime (right i hi)
    have hm : Icc.convexComb l r halfway = m := midpoint_time hn i hi
    have hqeval (t : I) (ht : t ∈ Icc l r) :
        ∃ v : I, t = Icc.convexComb l r v ∧ f t = q.val v := by
      rcases le_total t m with htm | hmt
      · obtain ⟨a, ha⟩ : ∃ a : I, t = Icc.convexComb l m a := ⟨_, Icc.eq_convexComb ht.1 htm⟩
        refine ⟨Icc.convexComb 0 halfway a, ?_, ?_⟩
        · rw [ha, ← affine_affine, Icc.convexComb_zero, hm]
        · rw [ha]
          exact (hf i a).trans (hleft a)
      · obtain ⟨a, ha⟩ : ∃ a : I, t = Icc.convexComb m r a := ⟨_, Icc.eq_convexComb hmt ht.2⟩
        refine ⟨Icc.convexComb halfway 1 a, ?_, ?_⟩
        · rw [ha, ← affine_affine, Icc.convexComb_one, hm]
        · rw [ha]
          exact (hf (next i hi) a).trans (hright a)
    have hqlen : dist (p i.castSucc) (p (right i hi)) = 2 * L := by
      have h := SegmentLaws.dist_source q halfway
      rw [hq, hL] at h
      change L = (1 / 2 : ℝ) * _ at h
      linarith
    have hd : dist l r = 2 / (n : ℝ) := by
      have hlr : (l : ℝ) ≤ (r : ℝ) := time_le hn (by simp [right, ChartGridSpec.right])
      rw [dist_parameter, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlr)]
      exact pair_span hn i hi
    intro a b ha hb
    obtain ⟨a', ea, fa⟩ := hqeval a ha
    obtain ⟨b', eb, fb⟩ := hqeval b hb
    rw [fa, fb, q.property, hqlen, ← dist_parameter, ea, eb, dist_convexComb, hd]
    rw [show (L * (n : ℝ)) * (2 / n * dist a' b') = dist a' b' * (2 * L) by
      field_simp]
  have localDist (t : I) : ∃ ε > 0, ∀ a b : I, dist a t < ε → dist b t < ε →
      dist (f a) (f b) = L * n * |(a : ℝ) - (b : ℝ)| := by
    obtain ⟨i, hi, H⟩ := pair_neighborhood hn h₂ t
    exact ⟨_, by positivity, fun a b ha hb => onPair i hi a b (H a ha) (H b hb)⟩
  have hfcont : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro t ε hε
    obtain ⟨η, hη, H⟩ := localDist t
    have hL₀ : 0 ≤ L * (n : ℝ) := mul_nonneg dist_nonneg hn.le
    refine ⟨min η (ε / (L * n + 1)), lt_min hη (by positivity), fun a ha => ?_⟩
    rw [H a t (ha.trans_le (min_le_left _ _)) (by simpa), ← dist_parameter]
    have h := (lt_div_iff₀ (by linarith : 0 < L * (n : ℝ) + 1)).1
      (ha.trans_le (min_le_right _ _))
    nlinarith only [h, dist_nonneg (x := a) (y := t)]
  let c : LocalGeodesic o := ⟨⟨f, hfcont⟩, by
    change f 0 = o
    have h := hf first 0
    simpa only [Icc.convexComb_zero, show first.castSucc = 0 from rfl, time_zero,
      (s first).val.source, hp.1.1] using h,
      ⟨L * n, mul_nonneg dist_nonneg hn.le, localDist⟩⟩
  have hc : Interpolates p c := fun i => ⟨s i, hf i⟩
  refine ⟨c, hc, fun d hd => ?_⟩
  apply dist_eq_zero.mp
  apply le_antisymm ((LocalGeodesic.dist_le_iff d c 0).2 (fun t => ?_)) dist_nonneg
  have h := interpolantDist G hp hp hd hc t
  simpa using h

/-- The same subdivision radius gives closed and open isometric endpoint charts. -/
theorem endpointCharts : EndpointChartSpec.endpointCharts.{u} := by
  intro X _ _ o δ n G c hG
  have hn := order_pos G
  have base : dist c c ≤ δ := by simpa using G.radius_pos.le
  have hbase := recoverTuple G hG c base
  have hend : G.vertices (Fin.last n) = endpoint c := by
    rw [hG.1, time_last hn]
    rfl
  have lower (a b : LocalGeodesic o) : dist (endpoint a) (endpoint b) ≤ dist a b :=
    (LocalGeodesic.dist_le_iff a b _).1 le_rfl 1
  have upper (a b : LocalGeodesic o) (ha : dist a c ≤ δ) (hb : dist b c ≤ δ) :
      dist a b ≤ dist (endpoint a) (endpoint b) := by
    have hpa := recoverTuple G hG a ha
    have hpb := recoverTuple G hG b hb
    apply (LocalGeodesic.dist_le_iff a b _).2
    intro t
    exact (interpolantDist G hpa.1 hpb.1 hpa.2 hpb.2 t).trans
      (mul_le_of_le_one_left dist_nonneg t.property.2)
  have isom (a b : LocalGeodesic o) (ha : dist a c ≤ δ) (hb : dist b c ≤ δ) :
      dist a b = dist (endpoint a) (endpoint b) :=
    le_antisymm (upper a b ha hb) (lower a b)
  have onto (y : X) (hy : dist y (endpoint c) ≤ δ) :
      ∃ a : LocalGeodesic o, endpoint a = y ∧ dist a c = dist y (endpoint c) := by
    obtain ⟨p, hp, _⟩ := KChartTuples.existsUniqueSolution G y (by rwa [hend])
    obtain ⟨a, ha, _⟩ := interpolate G hp
    have hea : endpoint a = y := (endpoint_of_interpolates hn ha).trans hp.2.1
    refine ⟨a, hea, le_antisymm ?_ (by simpa only [hea] using lower a c)⟩
    apply (LocalGeodesic.dist_le_iff a c _).2
    intro t
    exact (interpolantDist G hp hbase.1 ha hbase.2 t).trans
      (mul_le_of_le_one_left dist_nonneg t.property.2)
  have inj (a b : LocalGeodesic o) (ha : dist a c ≤ δ) (hb : dist b c ≤ δ)
      (he : endpoint a = endpoint b) : a = b := by
    apply dist_eq_zero.mp
    rw [isom a b ha hb, he, dist_self]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro a ha
    exact (lower a c).trans ha
  · intro a ha b hb he
    exact inj a b ha hb he
  · intro y hy
    obtain ⟨a, ha, hd⟩ := onto y hy
    exact ⟨a, hd.trans_le hy, ha⟩
  · intro a ha b hb
    exact isom a b ha hb
  · intro a ha
    exact (lower a c).trans_lt ha
  · intro a ha b hb he
    exact inj a b (Metric.mem_ball.mp ha).le (Metric.mem_ball.mp hb).le he
  · intro y hy
    obtain ⟨a, ha, hd⟩ := onto y (Metric.mem_ball.mp hy).le
    exact ⟨a, hd.trans_lt hy, ha⟩
  · intro a ha b hb
    exact isom a b (Metric.mem_ball.mp ha).le (Metric.mem_ball.mp hb).le

/-- Every based local geodesic in a complete locally CAT(0) length space has an isometric endpoint chart. -/
theorem existsEndpointCharts : EndpointChartSpec.existsEndpointCharts.{u} := by
  intro X _ _ hX hloc o c
  obtain ⟨δ, n, G, _, hs, hl⟩ := KChartMesh.meshExists hX hloc c
  exact ⟨δ, G.radius_pos, endpointCharts G ⟨hs, hl⟩⟩

end Geo05.KEndpointCharts
