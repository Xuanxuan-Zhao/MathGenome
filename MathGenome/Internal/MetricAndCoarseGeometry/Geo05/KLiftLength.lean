import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLiftLocal
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLiftLength
import Batteries.Tactic.OpenPrivate

/-! Path lengths and local intrinsic CAT(0) for the lifted metric. -/

open Set Bundle
open scoped ENNReal Topology
open LinearAlgebraicGroups.Geometry.GeodesicSegment (mapIsometry)

namespace Geo05

open private isOpen_sheet from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLiftLocal
open private cat_zero_of_isometric_embedding from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSmallBalls

variable {E Y : Type*} [MetricSpace E] [MetricSpace Y] {p : E → Y}

private theorem exists_liftedNeighborhood (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (hY : LengthSpace Y) (hcat : LocallyCATZero Y)
    (hdist : ∀ a b, edist a b = liftedDistance p a b) (x : E) :
    ∃ (U : Set E), IsOpen U ∧ x ∈ U ∧
      ∃ r > 0, CAT 0 (Metric.ball (p x) r) ∧
        ∃ f : U ≃ᵢ Metric.ball (p x) r, ∀ z : U, (f z).val = p z := by
  obtain ⟨hdisc, t, R, hR, hcharts⟩ := liftedBallCharts p hp hs hY hcat (p x)
  let _ := hdisc
  let r := R / 2
  have hr : 0 < r := half_pos hR
  obtain ⟨hsub, hbaseCat, _⟩ := hcharts r hr (half_lt_self hR)
  let B := Metric.ball (p x) r
  let i := (t x).2
  let U := Specs.Geo05.KLiftLocal.sheet t B i
  let f : U → B := fun z => ⟨p z, z.property.1⟩
  have hf : Isometry f := fun a b =>
    (hdist a b).trans (liftedDistanceOnSheet hp.continuous t (p x) r
      hsub hbaseCat i a b a.property b.property) |>.symm
  let g (z : B) : U := by
    let a := t.toOpenPartialHomeomorph.symm (z, i)
    have hproj : p a = z.val := t.proj_symm_apply' (hsub z.property)
    have hcoords : t a = (z.val, i) :=
      t.toOpenPartialHomeomorph.right_inv (t.mem_target.mpr (hsub z.property))
    have hi := congrArg Prod.snd hcoords
    exact ⟨a, ⟨hproj.symm ▸ z.property, hi⟩⟩
  have hfg (z : B) : f (g z) = z :=
    Subtype.ext (t.proj_symm_apply' (hsub z.property))
  exact ⟨U, isOpen_sheet hp.continuous t Metric.isOpen_ball hsub i,
    ⟨Metric.mem_ball_self hr, rfl⟩, r, hr, hbaseCat,
    IsometryEquiv.mk' f g hfg hf, fun _ => rfl⟩

private theorem curveLength_eq_of_edist_eq (c : ℝ → E) (d : ℝ → Y) (a b : ℝ)
    (he : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, edist (c s) (c t) = edist (d s) (d t)) :
    curveLength c a b = curveLength d a b := by
  simp only [curveLength, eVariationOn]
  congr 1 with q : 1
  exact Finset.sum_congr rfl fun i _ => he _ (q.2.property.2 _) _ (q.2.property.2 _)

theorem lifted_curveLength_eq : Specs.Geo05.KLiftLength.ProjectedCurveLength := by
  intro E Y τ m n p hp hs hY hcat hm c a b hab hc
  obtain ⟨rfl, hdist⟩ := hm
  choose U hopen hmem r hr hbase f hf using
    exists_liftedNeighborhood hp hs hY hcat hdist
  let V (x : E) : Set (Icc a b) := (fun t : Icc a b => c t) ⁻¹' U x
  have hVopen (x : E) : IsOpen (V x) := (hopen x).preimage hc.domRestrict
  have hcover : univ ⊆ ⋃ x, V x := fun t _ => mem_iUnion.mpr ⟨c t, hmem (c t)⟩
  obtain ⟨t, hstart, hmono, ⟨N, hend⟩, hpieces⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hVopen hcover
  have hstep (k : ℕ) :
      curveLength c (t k) (t (k + 1)) = curveLength (p ∘ c) (t k) (t (k + 1)) := by
    obtain ⟨x, hx⟩ := hpieces k
    have hmemU (s : ℝ) (hs : s ∈ Icc (t k : ℝ) (t (k + 1) : ℝ)) : c s ∈ U x := by
      let u : Icc a b := ⟨s, (t k).property.1.trans hs.1, hs.2.trans (t (k + 1)).property.2⟩
      exact hx (show u ∈ Icc (t k) (t (k + 1)) from hs)
    apply curveLength_eq_of_edist_eq
    intro s hs u hu
    let s' : U x := ⟨c s, hmemU s hs⟩
    let u' : U x := ⟨c u, hmemU u hu⟩
    have he := (f x).isometry.edist_eq s' u'
    change edist ((f x s').val) ((f x u').val) = edist (c s) (c u) at he
    simpa only [hf, Function.comp_apply] using he.symm
  have hprefix (k : ℕ) : curveLength c a (t k) = curveLength (p ∘ c) a (t k) := by
    induction k with
    | zero => rw [hstart, curveLength_self, curveLength_self]
    | succ k ih =>
        rw [curveLength_add c (t k).property.1 (hmono (Nat.le_succ k)),
          curveLength_add (p ∘ c) (t k).property.1 (hmono (Nat.le_succ k)), ih, hstep]
  change curveLength c a b = curveLength (p ∘ c) a b
  simpa only [hend N le_rfl] using hprefix N

theorem lifted_lengthSpace : Specs.Geo05.KLiftLength.LiftedLengthSpace := by
  intro E Y τ m n p hp hs hY hcat hm
  obtain ⟨rfl, hdist⟩ := hm
  intro a b
  change intrinsicDist a b = edist a b
  rw [show edist a b = liftedDistance p a b from hdist a b,
    intrinsicDist_eq_iInf_pathLength, liftedDistance_eq_iInf_path]
  congr 1 with c
  exact lifted_curveLength_eq _ p hp hs hY hcat ⟨rfl, hdist⟩ c.extend zero_le_one
    c.continuous_extend.continuousOn

theorem lifted_locallyCATZero : Specs.Geo05.KLiftLength.LiftedLocallyCATZero := by
  intro E Y τ m n p hp hs hY hcat hm x
  obtain ⟨rfl, hdist⟩ := hm
  obtain ⟨U, hU, hx, r, _, hcatB, f, _⟩ := exists_liftedNeighborhood hp hs hY hcat hdist x
  have hgeoB (a b : Metric.ball (p x) r) : Nonempty (GeodesicSegment a b) :=
    hcatB.1 a b (by simp [Specs.Geo05.KModels.DValue])
  have hgeo (a b : U) : Nonempty (GeodesicSegment a b) := by
    obtain ⟨s⟩ := hgeoB (f a) (f b)
    simpa only [f.symm_apply_apply] using
      (show Nonempty (GeodesicSegment (f.symm (f a)) (f.symm (f b))) from
        ⟨mapIsometry f.symm.isometry s⟩)
  have hlen : LengthSpace U :=
    lengthSpace_of_geodesic (SegmentLaws.geodesic_iff_normalized.mpr hgeo)
  have hfin (a b : U) : intrinsicDist a b < ⊤ := by
    rw [hlen]
    exact edist_lt_top _ _
  let mU := intrinsicMetricSpace hfin
  refine ⟨U, hU.mem_nhds hx, hfin, mU, fun _ _ => rfl, ?_⟩
  let _ : MetricSpace (IntrinsicCopy U) := mU
  let g : IntrinsicCopy U → Metric.ball (p x) r := fun a => f a.point
  have hg : Isometry g := fun a b =>
    (f.isometry.edist_eq a.point b.point).trans (hlen a.point b.point).symm
  have hcopy : Isometry (fun a : U => (⟨a⟩ : IntrinsicCopy U)) :=
    fun a b => hlen a b
  apply cat_zero_of_isometric_embedding hcatB hg
  intro a b
  obtain ⟨s⟩ := hgeo a.point b.point
  cases a
  cases b
  exact ⟨mapIsometry hcopy s⟩

end Geo05
