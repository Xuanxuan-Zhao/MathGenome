import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLocalSegments
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KConvexity
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PathOps
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.LengthLaws

/-! Constant-speed local geodesics and their subpaths. -/

open Set unitInterval
open scoped NNReal ENNReal

namespace Geo05.KLocalJoins

open LinearAlgebraicGroups.Geometry (IsGeodesicSegment)

universe u

variable {X : Type u} [MetricSpace X]

private theorem dist_parameter (s t : I) : dist s t = |(s : ℝ) - (t : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq]

private theorem dist_parameter_of_le {s t : I} (h : s ≤ t) :
    dist s t = (t : ℝ) - (s : ℝ) := by
  rw [dist_parameter, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from h))]

private theorem dist_parameter_add {s m t : I} (hsm : s ≤ m) (hmt : m ≤ t) :
    dist s m + dist m t = dist s t := by
  rw [dist_parameter_of_le hsm, dist_parameter_of_le hmt,
    dist_parameter_of_le (hsm.trans hmt)]
  ring

private theorem uniform_local_distance {c : C(I, X)} {v : ℝ}
    (h : IsLocalGeodesicWithSpeed c v) :
    ∃ δ > 0, ∀ s t : I, dist s t < δ → dist (c s) (c t) = v * dist s t := by
  choose ε hε heq using h.2
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric
    (c := fun i : I => Metric.ball i (ε i)) isCompact_univ
    (fun _ => Metric.isOpen_ball) (fun i _ =>
      mem_iUnion.mpr ⟨i, Metric.mem_ball_self (hε i)⟩)
  refine ⟨δ, hδ, fun s t hst => ?_⟩
  obtain ⟨i, hi⟩ := hcover s (mem_univ s)
  rw [dist_parameter]
  exact heq i s t (hi (Metric.mem_ball_self hδ)) (hi (by
    simpa [Metric.mem_ball, dist_comm] using hst))

/-- An interval property that holds on uniformly short intervals and is stable
under joining adjacent intervals holds on all ordered subintervals. -/
private theorem interval_induction (P : I → I → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hshort : ∀ s t : I, s ≤ t → dist s t < δ → P s t)
    (hjoin : ∀ s m t : I, s ≤ m → m ≤ t → P s m → P m t → P s t) :
    ∀ s t : I, s ≤ t → P s t := by
  have hpow (n : ℕ) : ∀ s t : I, s ≤ t → dist s t < 2 ^ n * δ → P s t := by
    induction n with
    | zero => simpa using hshort
    | succ n ih =>
      intro s t hst hd
      let m : I := Icc.convexComb s t ⟨1 / 2, by constructor <;> norm_num⟩
      have hsm : s ≤ m := Icc.le_convexComb hst _
      have hmt : m ≤ t := Icc.convexComb_le hst _
      have hm : (m : ℝ) = ((s : ℝ) + (t : ℝ)) / 2 := by
        dsimp [m, Icc.coe_convexComb]
        ring
      rw [pow_succ, dist_parameter_of_le hst] at hd
      apply hjoin s m t hsm hmt
      · apply ih s m hsm
        rw [dist_parameter_of_le hsm, hm]
        linarith
      · apply ih m t hmt
        rw [dist_parameter_of_le hmt, hm]
        linarith
  intro s t hst
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist s t / δ) (by norm_num : (1 : ℝ) < 2)
  exact hpow n s t hst ((div_lt_iff₀ hδ).mp hn)

/-- A constant-speed local geodesic is globally Lipschitz with its given speed. -/
theorem lipschitz {c : C(I, X)} {v : ℝ≥0}
    (h : IsLocalGeodesicWithSpeed c v) : LipschitzWith v c := by
  obtain ⟨δ, hδ, heq⟩ := uniform_local_distance h
  have hordered := interval_induction
    (fun s t => dist (c s) (c t) ≤ (v : ℝ) * dist s t) hδ
    (fun s t _ hd => (heq s t hd).le)
    (fun s m t hsm hmt h₁ h₂ => calc
      dist (c s) (c t) ≤ dist (c s) (c m) + dist (c m) (c t) := dist_triangle ..
      _ ≤ (v : ℝ) * dist s m + (v : ℝ) * dist m t := add_le_add h₁ h₂
      _ = (v : ℝ) * dist s t := by rw [← mul_add, dist_parameter_add hsm hmt])
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rcases le_total s t with hst | hts
  · exact hordered s t hst
  · simpa only [dist_comm] using hordered t s hts

private theorem curveLength_eq {x y : X} (p : Path x y) {v : ℝ}
    (h : IsLocalGeodesicWithSpeed p.toContinuousMap v) :
    ∀ s t : I, s ≤ t →
      curveLength p.extend (s : ℝ) (t : ℝ) = ENNReal.ofReal (v * dist s t) := by
  let K : ℝ≥0 := ⟨v, h.1⟩
  have hlip : LipschitzWith K p := lipschitz (c := p.toContinuousMap) h
  obtain ⟨δ, hδ, heq⟩ := uniform_local_distance h
  apply interval_induction (fun s t =>
    curveLength p.extend (s : ℝ) (t : ℝ) = ENNReal.ofReal (v * dist s t)) hδ
  · intro s t hst hd
    have hle : (s : ℝ) ≤ (t : ℝ) := hst
    have hedist := edist_le_curveLength p.extend hle
    rw [p.extend_extends' s, p.extend_extends' t, edist_dist] at hedist
    have hsmall : dist (p s) (p t) = v * dist s t := heq s t hd
    rw [hsmall] at hedist
    apply le_antisymm _ hedist
    have hsub : LipschitzOnWith K p.extend (Icc (s : ℝ) (t : ℝ)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro a ha b hb
      have haI : a ∈ (Icc 0 1 : Set ℝ) := ⟨s.2.1.trans ha.1, ha.2.trans t.2.2⟩
      have hbI : b ∈ (Icc 0 1 : Set ℝ) := ⟨s.2.1.trans hb.1, hb.2.trans t.2.2⟩
      rw [p.extend_apply haI, p.extend_apply hbI]
      exact hlip.dist_le_mul ⟨a, haI⟩ ⟨b, hbI⟩
    have hup := curveLength_le_of_lipschitzOnWith hsub
    rw [dist_parameter_of_le hst, ENNReal.ofReal_mul h.1]
    rw [← ENNReal.ofReal_coe_nnreal] at hup
    exact hup
  · intro s m t hsm hmt h₁ h₂
    rw [curveLength_add p.extend (show (s : ℝ) ≤ m from hsm)
      (show (m : ℝ) ≤ t from hmt), h₁, h₂,
      ← ENNReal.ofReal_add (mul_nonneg h.1 dist_nonneg) (mul_nonneg h.1 dist_nonneg),
      ← mul_add, dist_parameter_add hsm hmt]

/-- The length of a subpath is speed times the elapsed parameter distance. -/
theorem subpathLength {x y : X} (p : Path x y) {v : ℝ}
    (h : IsLocalGeodesicWithSpeed p.toContinuousMap v) (s t : I) :
    pathLength (p.subpath s t) = ENNReal.ofReal (v * |(s : ℝ) - (t : ℝ)|) := by
  rw [pathLength_subpath, ← dist_parameter]
  rcases le_total s t with hst | hts
  · rw [min_eq_left (show (s : ℝ) ≤ t from hst), max_eq_right (show (s : ℝ) ≤ t from hst)]
    exact curveLength_eq p h s t hst
  · rw [min_eq_right (show (t : ℝ) ≤ s from hts), max_eq_left (show (t : ℝ) ≤ s from hts),
      dist_comm]
    exact curveLength_eq p h t s hts

/-- On the unit interval, length equals the speed. -/
theorem length {x y : X} (p : Path x y) {v : ℝ}
    (h : IsLocalGeodesicWithSpeed p.toContinuousMap v) :
    pathLength p = ENNReal.ofReal v := by
  change curveLength p.extend 0 1 = _
  simpa [dist_parameter] using curveLength_eq p h 0 1 (by simp)

private theorem dist_convexComb (s t a b : I) :
    dist (Icc.convexComb s t a) (Icc.convexComb s t b) = dist s t * dist a b := by
  rw [dist_comm s t]
  simp only [dist_parameter, Icc.coe_convexComb, ← abs_mul]
  congr 1
  ring

private theorem dist_parameter_le_one (s t : I) : dist s t ≤ 1 := by
  rw [dist_parameter, abs_le]
  constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]

private theorem dist_of_cat {c : C(I, X)} {v : ℝ}
    (h : IsLocalGeodesicWithSpeed c v) (hcat : CAT 0 X) (s t : I) :
    dist (c s) (c t) = v * dist s t := by
  let K : ℝ≥0 := ⟨v, h.1⟩
  have hlip : LipschitzWith K c := lipschitz h
  let p : Path (c 0) (c 1) :=
    { toContinuousMap := c
      source' := rfl
      target' := rfl }
  have hsegment (a b : I) (hab : dist (c a) (c b) = v * dist a b) :
      IsGeodesicSegment (p.subpath a b) := by
    let L : ℝ≥0 := ⟨v * dist a b, mul_nonneg h.1 dist_nonneg⟩
    apply SegmentLaws.isGeodesicSegment_of_lipschitz (L := L)
    · apply LipschitzWith.of_dist_le_mul
      intro r q
      change dist (c (Icc.convexComb a b r)) (c (Icc.convexComb a b q)) ≤
        (v * dist a b) * dist r q
      rw [mul_assoc, ← dist_convexComb]
      exact hlip.dist_le_mul _ _
    · exact hab.symm
  obtain ⟨δ, hδ, heq⟩ := uniform_local_distance h
  have hordered : ∀ a b : I, a ≤ b → dist (c a) (c b) = v * dist a b := by
    apply interval_induction (fun a b => dist (c a) (c b) = v * dist a b) hδ
    · exact fun a b _ => heq a b
    · intro a m b ham hmb h₁ h₂
      -- Use the same positive fraction of each leg so CAT(0) convexity
      -- bounds the short distance by that fraction of the full distance.
      let r : I := ⟨min 1 (δ / 2), ⟨le_min zero_le_one (by positivity), min_le_left ..⟩⟩
      have hr : 0 < (r : ℝ) := lt_min zero_lt_one (by positivity)
      have hrδ : (r : ℝ) < δ := (min_le_right 1 (δ / 2)).trans_lt (by linarith)
      let a' := Icc.convexComb m a r
      let b' := Icc.convexComb m b r
      have ha' : a' ≤ m := by
        rw [show a' = Icc.convexComb a m (σ r) from (Icc.convexComb_symm a m r).symm]
        exact Icc.convexComb_le ham _
      have hb' : m ≤ b' := Icc.le_convexComb hmb _
      have hd : dist a' b' = (r : ℝ) * dist a b := by
        rw [dist_parameter_of_le (ha'.trans hb'), dist_parameter_of_le (ham.trans hmb)]
        simp only [a', b', Icc.coe_convexComb]
        ring
      have hshort : dist a' b' < δ := by
        rw [hd]
        exact (mul_le_of_le_one_right hr.le (dist_parameter_le_one a b)).trans_lt hrδ
      let pa : GeodesicSegment (p m) (p a) :=
        ⟨p.subpath m a, hsegment m a (by simpa only [dist_comm] using h₁)⟩
      let pb : GeodesicSegment (p m) (p b) := ⟨p.subpath m b, hsegment m b h₂⟩
      have hcomp := KConvexity.distAlongSegments hcat pa pb r
      change dist (c a') (c b') ≤ (1 - (r : ℝ)) * dist (c m) (c m) +
        (r : ℝ) * dist (c a) (c b) at hcomp
      rw [heq a' b' hshort, hd, dist_self, mul_zero, zero_add, ← mul_left_comm] at hcomp
      exact le_antisymm (hlip.dist_le_mul a b) ((mul_le_mul_iff_right₀ hr).mp hcomp)
  rcases le_total s t with hst | hts
  · exact hordered s t hst
  · simpa only [dist_comm] using hordered t s hts

/-- A local geodesic in a CAT(0) space is a normalized segment. -/
theorem isGeodesicSegment {x y : X} (p : Path x y) {v : ℝ}
    (h : IsLocalGeodesicWithSpeed p.toContinuousMap v) (hcat : CAT 0 X) :
    IsGeodesicSegment p ∧ dist x y = v := by
  have heq (s t : I) : dist (p s) (p t) = v * dist s t := dist_of_cat h hcat s t
  have hv : dist x y = v := by
    simpa [dist_parameter] using heq 0 1
  exact ⟨fun s t => by rw [hv, mul_comm]; exact heq s t, hv⟩

/-- Minimization on a subinterval contained in a CAT(0) subset with the restricted metric. -/
theorem distOnSubinterval {c : C(I, X)} {v : ℝ} (s t : I) (U : Set X)
    (h : IsLocalGeodesicWithSpeed c v) (hcat : CAT 0 U) (hU : MapsTo c (uIcc s t) U) :
    dist (c s) (c t) = v * |(s : ℝ) - (t : ℝ)| := by
  let a : I → I := Icc.convexComb s t
  have ha (r : I) : c (a r) ∈ U :=
    hU (Path.range_subpathAux s t ▸ mem_range_self r)
  let q : C(I, U) :=
    ⟨fun r => ⟨c (a r), ha r⟩, (c.continuous.comp (Icc.continuous_convexComb s t)).subtype_mk ha⟩
  obtain ⟨δ, hδ, heq⟩ := uniform_local_distance h
  have hq : IsLocalGeodesicWithSpeed q (v * dist s t) := by
    refine ⟨mul_nonneg h.1 dist_nonneg, fun r => ⟨δ / 2, by positivity, ?_⟩⟩
    intro b d hb hd
    have hbd : dist b d < δ := lt_of_le_of_lt (dist_triangle b r d) (by
      rw [dist_comm r d]
      linarith)
    have habd : dist (a b) (a d) < δ := by
      rw [dist_convexComb]
      exact (mul_le_of_le_one_left dist_nonneg (dist_parameter_le_one s t)).trans_lt hbd
    change dist (c (a b)) (c (a d)) = _
    rw [heq _ _ habd, dist_convexComb, dist_parameter b d, mul_assoc]
  have hend := dist_of_cat hq hcat 0 1
  change dist (c (a 0)) (c (a 1)) = v * dist s t * dist (0 : I) 1 at hend
  simpa [a, dist_parameter] using hend

end Geo05.KLocalJoins
