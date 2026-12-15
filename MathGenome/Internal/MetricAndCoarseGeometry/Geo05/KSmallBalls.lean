import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLocalUpper
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KConvexity
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.GeodesicLength
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSmallBalls

/-! The local metric balls used in the proof of metric Cartan–Hadamard. -/

set_option autoImplicit false

open Set unitInterval
open scoped ENNReal Topology
open LinearAlgebraicGroups.Geometry.GeodesicSegment (mapIsometry)

namespace Geo05

universe u v

variable {X : Type u} [MetricSpace X]

theorem intrinsicDist_eq_on_quarterBall (hX : LengthSpace X)
    {x : X} {R : ℝ} {U : Set X} (hR : 0 < R) (hU : Metric.ball x R ⊆ U)
    (p q : U) (hp : (p : X) ∈ Metric.ball x (R / 4))
    (hq : (q : X) ∈ Metric.ball x (R / 4)) :
    intrinsicDist p q = edist (p : X) (q : X) := by
  apply le_antisymm _ (edist_le_intrinsicDist p q)
  by_contra! hlt
  have hp' := Metric.mem_ball.mp hp
  have hq' := Metric.mem_ball.mp hq
  have hd : dist (p : X) (q : X) < R / 2 := by
    have ht := dist_triangle (p : X) x (q : X)
    rw [dist_comm x (q : X)] at ht
    linarith
  have hmin : intrinsicDist (p : X) (q : X) <
      min (intrinsicDist p q) (ENNReal.ofReal (R / 2)) := by
    rw [hX, lt_min_iff]
    exact ⟨hlt, by simpa only [edist_dist] using (ENNReal.ofReal_lt_ofReal_iff
      (by positivity : 0 < R / 2)).mpr hd⟩
  obtain ⟨a, b, γ, hγ, hpa, hqb, hlen⟩ := exists_curveLength_lt_of_intrinsicDist_lt hmin
  have hstay : ∀ t ∈ Icc a b, γ t ∈ U := by
    intro t ht
    apply hU
    rw [Metric.mem_ball]
    have htlen : edist (p : X) (γ t) ≤ curveLength γ a b := by
      rw [← hpa, curveLength_add γ ht.1 ht.2]
      exact (edist_le_curveLength γ ht.1).trans le_self_add
    have htd : dist (p : X) (γ t) < R / 2 := by
      rw [edist_dist] at htlen
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
        (htlen.trans_lt ((lt_min_iff.mp hlen).2))
    have httri := dist_triangle (γ t) (p : X) x
    rw [dist_comm (γ t) (p : X)] at httri
    linarith
  let P := normalizePath γ hγ.1 hγ.2
  have hP (t : I) : P t ∈ U := by
    have ht : P t ∈ γ '' Icc a b :=
      normalizePath_range γ hγ.1 hγ.2 ▸ mem_range_self t
    obtain ⟨s, hs, heq⟩ := ht
    exact heq ▸ hstay s hs
  let Q : Path p q :=
    { toFun := fun t => ⟨P t, hP t⟩
      continuous_toFun := P.continuous.subtype_mk _
      source' := Subtype.ext (P.source.trans hpa)
      target' := Subtype.ext (P.target.trans hqb) }
  have hQ : pathLength Q = curveLength γ a b := by
    calc
      pathLength Q = pathLength P := by
        unfold pathLength
        rw [← curveLength_subtype_val U Q.extend]
        apply curveLength_congr
        intro t ht
        simp only [Function.comp_apply, Path.extend_apply _ ht]
        rfl
      _ = curveLength γ a b := pathLength_normalizePath γ hγ.1 hγ.2
  have hle := intrinsicDist_le_pathLength Q
  rw [hQ] at hle
  exact (not_lt_of_ge hle) (lt_min_iff.mp hlen).1

private theorem cat_zero_of_isometric_embedding
    {Y : Type v} [MetricSpace Y] (hY : CAT 0 Y) {f : X → Y} (hf : Isometry f)
    (hgeo : ∀ a b : X, Nonempty (GeodesicSegment a b)) : CAT 0 X := by
  refine ⟨fun a b _ => hgeo a b, ?_⟩
  intro T _ i j s t
  let S : GeodesicTriangle Y :=
    ⟨f ∘ T.v, fun i => mapIsometry hf (T.side i)⟩
  have hS : ENNReal.ofReal S.perimeter < 2 * KModels.D 0 := by
    have hD : Specs.Geo05.KModels.DValue 0 = ⊤ := ite_eq_right (lt_irrefl (0 : ℝ))
    change ENNReal.ofReal S.perimeter < 2 * Specs.Geo05.KModels.DValue 0
    simp [hD, ENNReal.mul_top]
  have h := hY.2 S hS i j s t
  change dist (f ((T.side i).val s)) (f ((T.side j).val t)) ≤
    modelSideDistance 0 (f ∘ T.v) i j s t at h
  simpa only [hf.dist_eq, modelSideDistance, ComparisonSpec.modelSideDistance,
    Function.comp_apply] using h

private theorem geodesicConvex_ball_of_cat_zero (h : CAT 0 X) (x : X) (r : ℝ) :
    GeodesicConvex (Metric.ball x r) := by
  intro a b ha hb P t
  let C : GeodesicSegment x x := ⟨Path.refl x, by intro s t; simp⟩
  have hc := KConvexity.distAlongSegments h P C t
  change dist (P.val t) x ≤ _ at hc
  let d := max (dist a x) (dist b x)
  have hbound : (1 - (t : ℝ)) * dist a x + (t : ℝ) * dist b x ≤ d := by
    calc
      _ ≤ (1 - (t : ℝ)) * d + (t : ℝ) * d :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr t.2.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) t.2.1)
      _ = d := by ring
  exact Metric.mem_ball.mpr ((hc.trans hbound).trans_lt
    (max_lt (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb)))

private def restrictSegment {S : Set X} {a b : X} (p : GeodesicSegment a b)
    (ha : a ∈ S) (hb : b ∈ S) (hp : ∀ t, p.val t ∈ S) :
    GeodesicSegment (⟨a, ha⟩ : S) ⟨b, hb⟩ :=
  ⟨{ toFun := fun t => ⟨p.val t, hp t⟩
     continuous_toFun := p.val.continuous.subtype_mk _
     source' := Subtype.ext p.val.source
     target' := Subtype.ext p.val.target }, p.property⟩

theorem hasConvexCATZeroBalls_of_locallyCATZero (hX : LengthSpace X)
    (h : LocallyCATZero X) : HasConvexCATZeroBalls X := by
  intro x
  obtain ⟨U, hU, _, m, hm, hcat⟩ := h x
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let _ : MetricSpace (IntrinsicCopy U) := m
  let _ : PseudoEMetricSpace (IntrinsicCopy U) := m.toPseudoEMetricSpace
  let B := Metric.ball x (R / 4)
  let π : IntrinsicCopy U → X := fun p => p.point
  have hdom (p q : IntrinsicCopy U) : dist (π p) (π q) ≤ dist p q := by
    have he : edist (π p) (π q) ≤ m.toEDist.edist p q :=
      (edist_le_intrinsicDist p.point q.point).trans_eq (hm p q).symm
    rw [edist_dist, @edist_dist _ m.toPseudoMetricSpace] at he
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp he
  let f : B → IntrinsicCopy U := fun y =>
    ⟨⟨y, hsub (Metric.ball_subset_ball (by linarith : R / 4 ≤ R) y.property)⟩⟩
  have hf : Isometry f := by
    intro a b
    exact (hm (f a) (f b)).trans
      (intrinsicDist_eq_on_quarterBall hX hR hsub (f a).point (f b).point a.property b.property)
  have hx : x ∈ B := Metric.mem_ball_self (by positivity)
  let c := f ⟨x, hx⟩
  refine ⟨R / 12, by positivity, ?_⟩
  intro r hr hrR
  have hsmall : Metric.ball x r ⊆ B := Metric.ball_subset_ball (by linarith)
  let A := Metric.ball x r
  let C := Metric.ball c r
  have hC : GeodesicConvex C := geodesicConvex_ball_of_cat_zero hcat c r
  let F : A → IntrinsicCopy U := fun a => f ⟨a, hsmall a.property⟩
  have hF : Isometry F := fun a b =>
    hf ⟨a, hsmall a.property⟩ ⟨b, hsmall b.property⟩
  have hFC (a : A) : F a ∈ C := by
    rw [Metric.mem_ball]
    exact (hF.dist_eq a ⟨x, Metric.mem_ball_self hr⟩).trans_lt a.property
  have hπ (y : C) : π y.val ∈ A :=
    Metric.mem_ball.mpr ((hdom y.val c).trans_lt y.property)
  let G : C → A := fun y => ⟨π y.val, hπ y⟩
  have hFG (y : C) : F (G y) = y.val := by
    cases y with
    | mk y hy =>
      cases y
      rfl
  have hG : Isometry G := Isometry.of_dist_eq fun a b => by
    change dist (G a) (G b) = dist a.val b.val
    rw [← hF.dist_eq (G a) (G b), hFG, hFG]
  constructor
  · apply cat_zero_of_isometric_embedding hcat hF
    intro a b
    obtain ⟨P⟩ := (KConvexity.uniquelyGeodesic hcat (F a) (F b)).1
    let Q := restrictSegment P (hFC a) (hFC b) (hC (hFC a) (hFC b) P)
    exact ⟨mapIsometry hG Q⟩
  · intro a b ha hb P t
    have hstay (s : I) : P.val s ∈ B := by
      have ha' := Metric.mem_ball.mp ha
      have hb' := Metric.mem_ball.mp hb
      have hab := dist_triangle a x b
      rw [dist_comm x b] at hab
      have hs := SegmentLaws.dist_source P s
      have hs' : (s : ℝ) * dist a b ≤ dist a b := by
        simpa using mul_le_mul_of_nonneg_right s.2.2 (dist_nonneg (x := a) (y := b))
      have htri := dist_triangle (P.val s) a x
      rw [dist_comm (P.val s) a, hs] at htri
      exact Metric.mem_ball.mpr (by linarith)
    let Q := mapIsometry hf (restrictSegment P (hsmall ha) (hsmall hb) hstay)
    have hQt := hC (hFC ⟨a, ha⟩) (hFC ⟨b, hb⟩) Q t
    exact hπ ⟨Q.val t, hQt⟩

theorem locallyCATZero_of_hasConvexCATZeroBalls (h : HasConvexCATZeroBalls X) :
    LocallyCATZero X := by
  intro x
  obtain ⟨R, hR, hballs⟩ := h x
  have hr : 0 < R / 2 := by positivity
  obtain ⟨hcat, _⟩ := hballs (R / 2) hr (by linarith)
  let U := Metric.ball x (R / 2)
  have hcatU : CAT 0 U := hcat
  have hgeo (p q : U) : Nonempty (GeodesicSegment p q) :=
    (KConvexity.uniquelyGeodesic hcatU p q).1
  have hlen : LengthSpace U :=
    lengthSpace_of_geodesic (SegmentLaws.geodesic_iff_normalized.mpr hgeo)
  have hfin (p q : U) : intrinsicDist p q < ⊤ := by rw [hlen]; exact edist_lt_top _ _
  let m := intrinsicMetricSpace hfin
  refine ⟨U, Metric.ball_mem_nhds x hr, hfin, m, fun _ _ => rfl, ?_⟩
  let _ : MetricSpace (IntrinsicCopy U) := m
  let _ : PseudoEMetricSpace (IntrinsicCopy U) := m.toPseudoEMetricSpace
  let f : IntrinsicCopy U → U := fun p => p.point
  have hf : Isometry f := by
    intro p q
    exact (hlen p.point q.point).symm
  let g : U → IntrinsicCopy U := fun p => ⟨p⟩
  have hg : Isometry g := fun p q => hlen p q
  apply cat_zero_of_isometric_embedding hcatU hf
  intro p q
  obtain ⟨P⟩ := hgeo p.point q.point
  exact ⟨mapIsometry hg P⟩

end Geo05
