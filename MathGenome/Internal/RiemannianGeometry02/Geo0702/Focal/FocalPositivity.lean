import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalPositivity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalEndpoint
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.IndexLemma
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace Geo0702.Focal.FocalPositivity

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.MetricData P202.GeodesicData
open P202.SecondVariationData P202.Geometry
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData Specs.Geo0702.Index.ParallelReduction
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.FocalPositivity

open private dot_limit from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalEndpoint
open private dot_derivative dot_neg_right from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalMatrix
open private dot_single clamped_velocity from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction
open private base_smooth fieldRegular_c1 from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData
open private piece_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.IndexParts

private theorem operator_derivative {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E]
    {s : Set ℝ} {t : ℝ} {L : ℝ → E →L[ℝ] G} {D : E →L[ℝ] G}
    (hL : ∀ x, HasDerivWithinAt (fun r => L r x) (D x) s t) :
    HasDerivWithinAt L D s t := by
  classical
  let e := Module.finBasis ℝ E
  let S (A : E →L[ℝ] G) :=
    ∑ i, smulRightL ℝ E G (e.coord i).toContinuousLinearMap (A (e i))
  have hS (A : E →L[ℝ] G) : S A = A := by
    ext x
    change (∑ i, smulRightL ℝ E G (e.coord i).toContinuousLinearMap (A (e i))) x = A x
    rw [sum_apply]
    change (∑ i, (e.coord i x) • A (e i)) = A x
    calc
      _ = A (∑ i, (e.repr x i) • e i) := by simp only [map_sum, map_smul, Module.Basis.coord_apply]
      _ = A x := congrArg A (e.sum_repr x)
  have h : HasDerivWithinAt (fun r => S (L r)) (S D) s t := by
    apply HasDerivWithinAt.fun_sum
    intro i _
    exact (smulRightL ℝ E G (e.coord i).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t
      (hL (e i))
  simpa only [hS] using h

private theorem dot_add_left {m : ℕ} (x y z : Euclidean m) :
    dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_add_right {m : ℕ} (x y z : Euclidean m) :
    dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private theorem dot_comm {m : ℕ} (x y : Euclidean m) : dot x y = dot y x :=
  Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

private theorem dot_self_nonneg {m : ℕ} (x : Euclidean m) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem dot_self_eq_zero {m : ℕ} (x : Euclidean m) (hx : dot x x = 0) : x = 0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp hx i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {D : EmbeddedSubmanifold S T f g h} {b : ℝ}

section Coordinates

variable (c : NormalSegment D b)
  (P : (t : Icc (0 : ℝ) b) → Euclidean m ≃ₗ[ℝ] TangentSpace T (c.segment.phase t).1)
  (hiso : ∀ t x y, pairing h (c.segment.phase t).1 (P t x) (P t y) = dot x y)
  (hpar : ∀ x t, t ∈ Icc (0 : ℝ) b →
      HasCovariantDerivativeWithinAt D.geometry.ambientLeviCivita
        (fun s => (c.segment.phaseRepresentative s).1)
        (c.segment.fieldRepresentative (fun s => P s x)) (Icc 0 b) t 0)

local notation "C" => D.geometry.ambientLeviCivita
local notation "p" => projIcc 0 b c.segment.ordered.le
local notation "X" => (fun V : c.segment.Field => clampCoordinates c.segment (coordinates c.segment P V))

include hiso hpar in
private theorem coordinate_derivative (V : c.segment.Field) {J : Set ℝ} (hJ : J ⊆ Icc 0 b)
    {t : ℝ} (ht : t ∈ J) (hu : UniqueDiffWithinAt ℝ J t)
    {d : TangentSpace T (baseCurve c.segment t)}
    (hd : HasCovariantDerivativeWithinAt C (baseCurve c.segment) (extendField c.segment V) J t d) :
    HasDerivWithinAt (X V) ((P (p t)).symm d) J t := by
  apply hasDerivWithinAt_pi.mpr
  intro k
  have hp := SecondVariation.hasCovariantDerivativeWithinAt_mono C
    (hpar (Pi.single k 1) t (hJ ht)) hJ
  have hpair := ParallelTransport.metric_pairing_deriv C h D.geometry.isAmbientLeviCivita.2 ht hu hd hp
  have coordinate (s : ℝ) (v : TangentSpace T (baseCurve c.segment s)) :
      pairing h (baseCurve c.segment s) v (c.segment.fieldRepresentative (fun t => P t (Pi.single k 1)) s) =
        (P (p s)).symm v k := by
    change pairing h (c.segment.phase (p s)).1 v (P (p s) (Pi.single k 1)) = _
    rw [← (P (p s)).apply_symm_apply v, hiso, dot_single, LinearEquiv.symm_apply_apply]
  have hform (s : ℝ) (hs : s ∈ J) :
      pairing h (baseCurve c.segment s) (extendField c.segment V s)
        (c.segment.fieldRepresentative (fun t => P t (Pi.single k 1)) s) = X V s k := by
    rw [coordinate, extendField, ite_eq_left (show 0 ≤ s ∧ s ≤ b from hJ hs)]
    rfl
  change HasDerivWithinAt (fun s => pairing h (baseCurve c.segment s) (extendField c.segment V s)
      (c.segment.fieldRepresentative (fun t => P t (Pi.single k 1)) s))
      (pairing h (baseCurve c.segment t) d (c.segment.fieldRepresentative (fun t => P t (Pi.single k 1)) t) +
        pairing h (baseCurve c.segment t) (extendField c.segment V t) 0) J t at hpair
  rw [LinearMap.BilinForm.zero_right, add_zero, coordinate] at hpair
  exact hpair.congr (fun s hs => (hform s hs).symm) (hform t ht).symm

include hiso hpar in
private theorem coordinate_continuous (V : c.segment.Field) (Q : Partition 0 b)
    (hQ : ∀ i, FieldRegularOn 1 c.segment V (Q.piece i)) :
    ContinuousOn (X V) (Icc 0 b) := by
  have hall : ∀ i, ContinuousOn (X V) (Q.piece i) := by
    intro i t ht
    have hi := Q.strictMono (Fin.castSucc_lt_succ (i := i))
    have hs := piece_smooth c.segment Q i
    have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    obtain ⟨d, hd⟩ := CurveCovariantDerivative.exists_covariantDerivative C ht
      (FirstVariation.variation_coordinateC1On_slice hs hz)
      (FirstVariation.variation_continuousOn_slice hs hz) (fieldRegular_c1 le_rfl (hQ i))
    exact (coordinate_derivative c P hiso hpar V (Q.piece_subset i) ht
      (uniqueDiffOn_Icc hi t ht) hd).continuousWithinAt
  simpa only [Q.first, Q.last] using
    IndexLemma.continuousOn_of_partition Q.node Q.strictMono.monotone hall

private theorem segment_velocity {t : ℝ} (ht : t ∈ Icc 0 b) :
    segmentTangent T (baseCurve c.segment) 0 b t = (c.segment.phaseRepresentative t).2 := by
  obtain ⟨I, q, hsub, hq, heq⟩ := c.segment.extends_geodesic
  have hγ : c.segment = restrictSegmentValue C I q hq c.segment.ordered hsub := by
    generalize c.segment = seg at *
    cases seg with
    | mk ordered phase hext =>
      dsimp [restrictSegmentValue] at heq ⊢
      congr 1
      exact funext fun t => (heq t).symm
  rw [hγ]
  exact clamped_velocity hq c.segment.ordered hsub ht

end Coordinates

theorem focalPositivity : FocalPositivity.{u} := by
  classical
  intro n m M N _ _ S T f g h D b c hnf W hterminal hne
  let γ := c.segment
  let C := D.geometry.ambientLeviCivita
  let V := W.val.val
  have hb : 0 < b := γ.ordered
  obtain ⟨P, i, A₀, B₀, hiso, haxis, hpar, hinit, hder, _hjets, hbij, hsym⟩ :=
    Geo0702.Focal.FocalMatrix.focalMatrix c
  obtain ⟨F, hF, _, _, hlimit⟩ :=
    Geo0702.Focal.FocalEndpoint.focalEndpoint c P i A₀ B₀ hiso haxis hpar hinit hder hbij hnf W
  let E := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).ker
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let inc : E →L[ℝ] Euclidean m := E.subtype.toContinuousLinearMap
  let R : Euclidean m →L[ℝ] E := E.subtype.leftInverse.toContinuousLinearMap
  have hR (v : E) : R v.val = v := LinearMap.leftInverse_apply_of_inj E.ker_subtype v
  let p := projIcc 0 b hb.le
  have hp (t : Icc (0 : ℝ) b) : p t.val = t := projIcc_of_mem hb.le t.property
  let X := clampCoordinates γ (coordinates γ P V)
  have hX (t : Icc (0 : ℝ) b) : X t.val = (P t).symm (V t) :=
    congrArg (fun z => (P z).symm (V z)) (hp t)
  let A (t : ℝ) : E →L[ℝ] E := (A₀ (p t)).toContinuousLinearMap
  let B (t : ℝ) : E →L[ℝ] E := (B₀ (p t)).toContinuousLinearMap
  let rad (t : ℝ) : Euclidean m →ₗ[ℝ] Euclidean m :=
    let q := γ.phase (p t)
    let L := (LinearMap.applyₗ q.2).comp ((LinearMap.applyₗ q.2).comp
      ((ambientCurvature D).val q.1))
    (P (p t)).symm.toLinearMap.comp (L.comp (P (p t)).toLinearMap)
  have hAd (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivWithinAt A (B t) (Icc 0 b) t := by
    apply operator_derivative
    intro v
    have hv := (hder v ⟨t, ht⟩).1
    change HasDerivWithinAt (fun r => (A r v).val) (B₀ ⟨t, ht⟩ v).val (Icc 0 b) t at hv
    have he := R.hasFDerivAt.comp_hasDerivWithinAt t hv
    change HasDerivWithinAt (fun r => R (A r v).val) (R (B₀ ⟨t, ht⟩ v).val) (Icc 0 b) t at he
    have hbt : B t v = B₀ ⟨t, ht⟩ v := congrArg (fun z => B₀ z v) (hp ⟨t, ht⟩)
    simpa only [hR, hbt] using he
  have hBd (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivWithinAt (fun r => inc.comp (B r))
      (-((rad t).toContinuousLinearMap.comp (inc.comp (A t)))) (Icc 0 b) t := by
    apply operator_derivative
    intro v
    have hv := (hder v ⟨t, ht⟩).2
    change HasDerivWithinAt (fun r => (B r v).val)
      (-(P (p t)).symm ((ambientCurvature D).val (γ.phase (p t)).1
        (P (p t) (A₀ (p t) v).val)
        (γ.phase (p t)).2 (γ.phase (p t)).2)) (Icc 0 b) t
    rw [hp ⟨t, ht⟩]
    exact hv
  obtain ⟨Q, hQ⟩ := W.val.property
  let nodes := Finset.univ.image Q.node
  have hQbase : P202.FirstVariationData.SmoothVariationOn T (fun z => baseCurve γ z.2) 1
      (Q.node 0) (Q.node (Fin.last (Q.interiorNodes + 1))) := by
    rw [Q.first, Q.last]
    exact base_smooth γ
  have hQreg (j : Fin (Q.interiorNodes + 1)) := fieldRegular_c1 le_rfl (hQ j)
  have hXc := coordinate_continuous c P hiso hpar V Q hQ
  let e := indexIntegrand h C (ambientCurvature D) (baseCurve γ) 0 b
    (extendField γ V) (extendField γ V)
  have hei : IntervalIntegrable e volume 0 b :=
    Geo0702.Index.IndexParts.indexIntegrable h (ambientCurvature D) W.val W.val
  have hec : ContinuousOn e (Ioo 0 b \ (nodes : Set ℝ)) := by
    simpa only [Q.first, Q.last] using
      IndexLemma.indexIntegrand_piecewise_continuousOn h C (ambientCurvature D) Q.node
        Q.strictMono hQbase hQreg hQreg
  have hXder (t : ℝ) (ht : t ∈ Ioo 0 b) (hn : t ∉ nodes) :
      ∃ v : Euclidean m, HasDerivAt X v t ∧ e t = dot v v - dot (rad t (X t)) (X t) := by
    have hn' (j : Fin (Q.interiorNodes + 2)) : t ≠ Q.node j :=
      fun h => hn (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
    have ht' : t ∈ Ioo (Q.node 0) (Q.node (Fin.last (Q.interiorNodes + 1))) := by
      rwa [Q.first, Q.last]
    have hd := SecondVariation.piecewise_exists_covariantDerivative C Q.node Q.strictMono
      hQbase hQreg ht' hn'
    rw [Q.first, Q.last] at hd
    obtain ⟨d, hd⟩ := hd
    have hm := Ioo_subset_Icc_self ht
    have hu := uniqueDiffOn_Icc hb t hm
    have hdx := coordinate_derivative c P hiso hpar V Subset.rfl hm hu hd
    refine ⟨_, hdx.hasDerivAt (Icc_mem_nhds ht.1 ht.2), ?_⟩
    have dval := CurveCovariantDerivative.covariantDerivativeWithin_eq C hm hu hd
    unfold e indexIntegrand
    rw [dval, segment_velocity c hm,
      extendField, ite_eq_left (show 0 ≤ t ∧ t ≤ b from hm)]
    change pairing h (γ.phase (p t)).1 d d -
      pairing h (γ.phase (p t)).1
        ((ambientCurvature D).val (γ.phase (p t)).1 (V (p t))
          (γ.phase (p t)).2 (γ.phase (p t)).2) (V (p t)) = _
    have his (v w : TangentSpace T (γ.phase (p t)).1) :
        pairing h (γ.phase (p t)).1 v w = dot ((P (p t)).symm v) ((P (p t)).symm w) := by
      simpa only [LinearEquiv.apply_symm_apply] using
        hiso (p t) ((P (p t)).symm v) ((P (p t)).symm w)
    rw [his, his]
    change _ = dot ((P (p t)).symm d) ((P (p t)).symm d) -
      dot ((P (p t)).symm ((ambientCurvature D).val (γ.phase (p t)).1
        (P (p t) ((P (p t)).symm (V (p t)))) (γ.phase (p t)).2 (γ.phase (p t)).2))
        ((P (p t)).symm (V (p t)))
    rw [LinearEquiv.apply_symm_apply]
  let w := fun t => R (X t)
  let u := fun t => Ring.inverse (A t) (w t)
  let J := {t : Icc (0 : ℝ) b // 0 < t.val}
  let r := fun t : J => t.val.val
  have hApos (t : ℝ) (ht : t ∈ Ioc 0 b) : Function.Bijective (A t) := by
    have hpt : (p t).val = t := congrArg Subtype.val (hp ⟨t, ht.1.le, ht.2⟩)
    have hpos : 0 < (p t).val := hpt.symm ▸ ht.1
    exact (hbij (p t) hpos).mpr (hnf (p t) hpos)
  have huF (t : J) : u (r t) = F t := by
    have hu := ContinuousLinearMap.isUnit_iff_bijective.mpr (hApos (r t) ⟨t.property, t.val.property.2⟩)
    have hv : A (r t) (F t) = w (r t) := by
      have hh : (A₀ t.val (F t)).val = X (r t) := by
        rw [hX t.val]
        simpa only [LinearEquiv.symm_apply_apply] using congrArg (P t.val).symm (hF t)
      change A₀ (p (r t)) (F t) = R (X (r t))
      rw [hp t.val, ← hh, hR]
    rw [show u (r t) = Ring.inverse (A (r t)) (w (r t)) from rfl, ← hv]
    exact congrArg (fun L : E →L[ℝ] E => L (F t)) (Ring.inverse_mul_cancel _ hu)
  have hAu (t : ℝ) (ht : t ∈ Ioc 0 b) : (A t (u t)).val = X t := by
    let j : J := ⟨⟨t, ht.1.le, ht.2⟩, ht.1⟩
    change (A (r j) (u (r j))).val = X (r j)
    rw [huF j]
    change (A₀ (p (r j)) (F j)).val = X j.val.val
    rw [hp j.val, hX j.val]
    simpa only [LinearEquiv.symm_apply_apply] using congrArg (P j.val).symm (hF j)
  have hAc : ContinuousOn A (Icc 0 b) := by
    intro t ht
    exact HasDerivWithinAt.continuousWithinAt (f := A) (hAd t ht)
  have huc : ContinuousOn u (Ioc 0 b) :=
    IndexLemma.inverse_apply_continuousOn A w (hAc.mono Ioc_subset_Icc_self)
      ((R.continuous.comp_continuousOn hXc).mono Ioc_subset_Icc_self) hApos
  have hub : u b = 0 := by
    have hv : (A b (u b)).val = 0 := by
      have hvb : V γ.right = 0 := hterminal
      rw [hAu b ⟨hb, le_rfl⟩]
      change X γ.right.val = 0
      rw [hX γ.right, hvb, map_zero]
    apply (hApos b ⟨hb, le_rfl⟩).1
    rw [map_zero]
    exact Subtype.ext hv
  let c₀ := pairing g c.point (D.geometry.shape c.point c.normal (c.initialProjection V))
    (c.initialProjection V)
  let q := fun t => dot (A t (u t)).val (B t (u t)).val
  let G := Function.update (fun t => q t + c₀) 0 0
  have hGc : ContinuousOn G (Icc 0 b) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      apply continuousWithinAt_update_same.mpr
      have hq : Tendsto (q ∘ r) (comap r (𝓝 0)) (𝓝 (-c₀)) := by
        apply hlimit.congr'
        exact Eventually.of_forall fun j => by
          change _ = dot (A₀ (p (r j)) (u (r j))).val (B₀ (p (r j)) (u (r j))).val
          rw [hp j.val, huF j]
      have hrange : range r = Icc (0 : ℝ) b \ {0} := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j.val.property, j.property.ne'⟩
        · intro hx
          exact ⟨⟨⟨x, hx.1⟩, lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)⟩, rfl⟩
      have hq' : Tendsto q (𝓝[Icc (0 : ℝ) b \ {0}] 0) (𝓝 (-c₀)) := by
        rw [← hrange, nhdsWithin, ← Filter.map_comap]
        exact hq
      simpa only [neg_add_cancel] using hq'.add (tendsto_const_nhds (x := c₀))
    · have htp : t ∈ Ioc (0 : ℝ) b := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
      rw [continuousWithinAt_update_of_ne ht0]
      have hset : Ioc (0 : ℝ) b ∈ 𝓝[Icc (0 : ℝ) b] t :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Ioi 0, Ioi_mem_nhds htp.1, fun s hs => ⟨hs.1, hs.2.2⟩⟩
      apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ hset
      have h1 := (hAc t ht).mono Ioc_subset_Icc_self
      have h2 := (HasDerivWithinAt.continuousWithinAt (f := fun r => inc.comp (B r))
        (hBd t ht)).mono Ioc_subset_Icc_self
      have h3 := huc t htp
      exact (dot_limit
        (inc.continuous.continuousAt.tendsto.comp (h1.clm_apply h3).tendsto)
        (h2.clm_apply h3).tendsto).add tendsto_const_nhds
  have hG0 : G 0 = 0 := Function.update_self _ _ _
  have hGb : G b = c₀ := by
    simp [G, q, hb.ne', hub, dot]
  have hsquare (t : ℝ) (ht : t ∈ Ioo 0 b) (hn : t ∉ nodes) :
      ∃ d : E, HasDerivAt u d t ∧
        HasDerivAt G (e t - dot (A t d).val (A t d).val) t := by
    obtain ⟨v, hv, hev⟩ := hXder t ht hn
    have hm := Ioo_subset_Icc_self ht
    have hN := Icc_mem_nhds ht.1 ht.2
    have hAd' := HasDerivWithinAt.hasDerivAt (f := A) (hAd t hm) hN
    have hBd' := HasDerivWithinAt.hasDerivAt (f := fun r => inc.comp (B r)) (hBd t hm) hN
    have huunit := ContinuousLinearMap.isUnit_iff_bijective.mpr
      (hApos t ⟨ht.1, ht.2.le⟩)
    have hI : DifferentiableAt ℝ Ring.inverse (A t) := by
      simpa only [huunit.unit_spec] using
        (contDiffAt_ringInverse ℝ huunit.unit (n := 1)).differentiableAt (by simp)
    have hinv : DifferentiableAt ℝ (Ring.inverse ∘ A) t :=
      DifferentiableAt.comp (f := A) (g := Ring.inverse) t hI hAd'.differentiableAt
    have hw : DifferentiableAt ℝ w t :=
      (R.hasFDerivAt.comp_hasDerivAt t hv).differentiableAt
    have hud : DifferentiableAt ℝ u t := DifferentiableAt.clm_apply (c := Ring.inverse ∘ A) hinv hw
    let d := deriv u t
    have hdu : HasDerivAt u d t := hud.hasDerivAt
    refine ⟨d, hdu, ?_⟩
    have hAu' := inc.hasFDerivAt.comp_hasDerivAt t (hAd'.clm_apply hdu)
    have hBu' := hBd'.clm_apply hdu
    have hloc : ∀ᶠ s in 𝓝 t, s ∈ Ioc (0 : ℝ) b :=
      mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self
    have hxe : (fun s => inc (A s (u s))) =ᶠ[𝓝 t] X :=
      hloc.mono fun s hs => hAu s hs
    have hv' : v = (B t (u t)).val + (A t d).val := by
      have hvv := hAu'.congr_of_eventuallyEq hxe.symm
      exact hv.unique hvv
    have hdq := hasDerivWithinAt_univ.mp
      (dot_derivative hAu'.hasDerivWithinAt hBu'.hasDerivWithinAt)
    change HasDerivAt q
      (dot ((B t (u t)).val + (A t d).val) (B t (u t)).val +
        dot (A t (u t)).val (-rad t (A t (u t)).val + (B t d).val)) t at hdq
    have hsym' : dot (A t (u t)).val (B t d).val =
        dot (B t (u t)).val (A t d).val := hsym (p t) (u t) d
    have hid : dot ((B t (u t)).val + (A t d).val) (B t (u t)).val +
        dot (A t (u t)).val (-rad t (A t (u t)).val + (B t d).val) =
        e t - dot (A t d).val (A t d).val := by
      rw [dot_add_right, hsym', dot_neg_right, hev, hv', ← hAu t ⟨ht.1, ht.2.le⟩]
      simp only [dot_add_right, dot_add_left, dot_comm (A t (u t)).val]
      ring
    rw [hid] at hdq
    have hdG := hdq.add_const c₀
    apply hdG.congr_of_eventuallyEq
    exact hloc.mono fun s hs => Function.update_of_ne hs.1.ne' _ _
  let remainder (t : ℝ) := dot (A t (deriv u t)).val (A t (deriv u t)).val
  have hrem (t : ℝ) (ht : t ∈ Ioo 0 b) (hn : t ∉ nodes) :
      HasDerivAt G (e t - remainder t) t := by
    obtain ⟨d, hd, hG⟩ := hsquare t ht hn
    simpa only [remainder, hd.deriv] using hG
  let H := fun t => (∫ x in (0 : ℝ)..t, e x) - G t
  have hHc : ContinuousOn H (Icc 0 b) := by
    apply ContinuousOn.sub _ hGc
    simpa only [uIcc_of_le hb.le] using
      intervalIntegral.continuousOn_primitive_interval' hei (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 b)
  have hHd (t : ℝ) (ht : t ∈ Ioo 0 b) (hn : t ∉ nodes) : HasDerivAt H (remainder t) t := by
    let O := Ioo (0 : ℝ) b \ (nodes : Set ℝ)
    have hO : IsOpen O := isOpen_Ioo.sdiff nodes.finite_toSet.isClosed
    have hAt (s : ℝ) (hs : s ∈ O) : ContinuousAt e s := hec.continuousAt (hO.mem_nhds hs)
    have hit : IntervalIntegrable e volume 0 t :=
      hei.mono_set (by
        rw [uIcc_of_le hb.le, uIcc_of_le ht.1.le]
        exact Icc_subset_Icc le_rfl ht.2.le)
    have hd := intervalIntegral.integral_hasDerivAt_right hit
      (ContinuousAt.stronglyMeasurableAtFilter hO hAt t ⟨ht, hn⟩) (hAt t ⟨ht, hn⟩)
    convert hd.sub (hrem t ht hn) using 1 <;> ring
  have hHmono := IndexLemma.monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset
    nodes hHc hHd (fun t _ _ => dot_self_nonneg (A t (deriv u t)).val)
  have hH0 : H 0 = 0 := by simp [H, hG0]
  have hHb : H b = c.focalIndexForm W W := by
    rw [Geo0702.Focal.FocalData.NormalSegment.focalIndexForm_apply]
    change (∫ x in (0 : ℝ)..b, e x) - G b = (∫ x in (0 : ℝ)..b, e x) - c₀
    rw [hGb]
  have hleft : (0 : ℝ) ∈ Icc 0 b := γ.left.property
  have hright : b ∈ Icc 0 b := γ.right.property
  have hnonneg : 0 ≤ c.focalIndexForm W W := by
    simpa only [hH0, hHb] using hHmono hleft hright hb.le
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hHconst (t : ℝ) (ht : t ∈ Icc 0 b) : H t = 0 := by
    have ha := hHmono hleft ht ht.1
    have hz := hHmono ht hright ht.2
    rw [hH0] at ha
    rw [hHb, ← hzero] at hz
    exact le_antisymm hz ha
  have hud0 (t : ℝ) (ht : t ∈ Ioo 0 b) (hn : t ∉ nodes) :
      HasDerivAt (fun s => (u s).val) 0 t := by
    have hN : ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) b := Icc_mem_nhds ht.1 ht.2
    have hd0 : HasDerivAt H 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (hN.mono fun s hs => hHconst s hs)
    have hp0 := (hHd t ht hn).unique hd0
    have hA0 : A t (deriv u t) = 0 := Subtype.ext (dot_self_eq_zero _ hp0)
    have hdu0 : deriv u t = 0 :=
      (hApos t ⟨ht.1, ht.2.le⟩).1 (hA0.trans (map_zero _).symm)
    obtain ⟨d, hd, _⟩ := hsquare t ht hn
    have hd' : HasDerivAt u 0 t := (hd.deriv.symm.trans hdu0) ▸ hd
    simpa only [map_zero] using! inc.hasFDerivAt.comp_hasDerivAt t hd'
  have hu0 : ∀ t ∈ Ioc (0 : ℝ) b, (u t).val = 0 :=
    IndexLemma.eq_zero_of_hasDerivAt_zero_off_finset nodes (inc.continuous.comp_continuousOn huc)
      hud0 (congrArg Subtype.val hub)
  have hxp : EqOn X (fun _ => 0) (Ioc 0 b) := by
    intro t ht
    rw [← hAu t ht, show u t = 0 from Subtype.ext (hu0 t ht), map_zero]
    rfl
  have hx0 : EqOn X (fun _ => 0) (Icc 0 b) :=
    hxp.of_subset_closure hXc continuousOn_const Ioc_subset_Icc_self (by rw [closure_Ioc hb.ne])
  apply hne
  apply Subtype.ext
  apply Subtype.ext
  funext t
  have hv := hx0 t.property
  rw [hX t] at hv
  exact (P t).symm.injective (hv.trans (map_zero _).symm)

end Geo0702.Focal.FocalPositivity
