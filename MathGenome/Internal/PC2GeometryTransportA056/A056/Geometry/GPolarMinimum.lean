import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarMinimum
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarFunctional
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_02
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Function
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
namespace A056.Geometry
abbrev GPolarMinimum.santaloPoint {n : ℕ} (K : Set (E n)) : E n :=
  A056.Geometry.santaloPoint K

open private pol pol_compact from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarFunctional
variable {n : ℕ} [NeZero n] (K : ConvexBody (E n))

private lemma support_normal (hi : (interior (K : Set (E n))).Nonempty)
    {q : E n} (hq : q ∈ frontier (K : Set (E n))) :
    ∃ u : E n, ‖u‖ = 1 ∧ ∀ x ∈ K, ⟪u,x-q⟫ ≤ 0 := by
  have ht : affineSpan ℝ (K : Set (E n)) = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hi).symm.le.trans
      (affineSpan_mono ℝ interior_subset))
  have hn : q ∉ intrinsicInterior ℝ (K : Set (E n)) := by
    rintro ⟨x,hx,rfl⟩
    have ho : IsOpen (affineSpan ℝ (K : Set (E n)) : Set (E n)) := by
      rw [ht]; exact isOpen_univ
    apply hq.2
    exact interior_maximal (image_subset_iff.mpr interior_subset) (ho.isOpenMap_subtype_val _ isOpen_interior)
      ⟨x,hx,rfl⟩
  obtain ⟨u,_,hu,h,_⟩ := relativeBoundary_unit_support K.nonempty K.convex q ⟨hq.1,hn⟩
  exact ⟨u,hu,h⟩

private lemma packing {u : E n} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r)
    (k : ℕ) {S : Set (E n)} (hs : IsCompact S)
    (hin : ∀ i : ℕ, i < k → ball (((i : ℝ) * (2*r)) • u) r ⊆ S) :
    k * volume.real (ball (0 : E n) r) ≤ volume.real S := by
  let B (i : ℕ) := ball (((i : ℝ) * (2*r)) • u) r
  have hd : Pairwise (Disjoint on B) := by
    intro i j hij
    apply ball_disjoint_ball
    rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hij with h|h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact le_trans (by nlinarith : r+r ≤ -((i:ℝ)*(2*r)-j*(2*r))) (neg_le_abs _)
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_trans (by nlinarith : r+r ≤ (i:ℝ)*(2*r)-j*(2*r)) (le_abs_self _)
  have hsub : (⋃ i ∈ Finset.range k, B i) ⊆ S :=
    iUnion₂_subset fun i hi => hin i (Finset.mem_range.mp hi)
  have H := measureReal_mono (μ := volume) hsub hs.measure_lt_top.ne
  rw [measureReal_biUnion_finset (hd.set_pairwise _) (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at H
  simpa [B, measureReal_def, Measure.addHaar_ball_of_pos _ _ hr] using H

private lemma polar_balls :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ (K : Set (E n)), ∀ w : E n,
      (∀ x ∈ K, ⟪w,x-z⟫ ≤ 1/2) → ball w r ⊆ pol K z := by
  obtain ⟨R,hR,h⟩ := K.isBounded.exists_pos_norm_le
  refine ⟨1/(4*R), by positivity, ?_⟩
  intro z hz w hw y hy
  rintro _ ⟨x,hx,rfl⟩
  have h1 := real_inner_le_norm (y-w) (x-z)
  rw [inner_sub_left] at h1
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity : 0 < 4*R)] at hy
  have h3 : ‖x-z‖ ≤ 2*R := by linarith [norm_sub_le x z, h x hx, h z hz]
  linarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg (y-w)), hw x hx]

theorem polarVolume_boundary (hi : (interior (K : Set (E n))).Nonempty)
    (q : E n) (hq : q ∈ frontier (K : Set (E n))) :
    Tendsto (polarVolume K) (𝓝[interior (K : Set (E n))] q) atTop := by
  obtain ⟨r,hr,hin⟩ := polar_balls K
  obtain ⟨u,hu,hs⟩ := support_normal K hi hq
  have hp : 0 < volume.real (ball (0 : E n) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt (a / volume.real (ball (0 : E n) r))
  have H : ∀ᶠ z in 𝓝 q, ∀ i ∈ Finset.range k,
      ((i:ℝ)*(2*r)) * ⟪u,q-z⟫ < 1/2 := by
    apply (eventually_all_finset _).2
    intro i _
    exact (show Continuous (fun z => ((i:ℝ)*(2*r)) * ⟪u,q-z⟫) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [mem_nhdsWithin_of_mem_nhds H, self_mem_nhdsWithin] with z hz hzi
  refine ((div_lt_iff₀ hp).mp hk).le.trans (packing hu hr k (pol_compact K hzi) ?_)
  intro i hi'
  apply hin z (interior_subset hzi)
  intro x hx
  rw [real_inner_smul_left, ← sub_add_sub_cancel x q z, inner_add_right, mul_add]
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (hs x hx))).trans (hz i (Finset.mem_range.mpr hi')).le

private lemma minimum_closed {C : Set (E n)} (hc : IsClosed C)
    (hne : (interior (K : Set (E n)) ∩ C).Nonempty) :
    ∃ z ∈ interior (K : Set (E n)) ∩ C,
      IsMinOn (polarVolume K) (interior (K : Set (E n)) ∩ C) z := by
  obtain ⟨x,hx,hxc⟩ := hne
  let S := interior (K : Set (E n)) ∩ C ∩ {y | polarVolume K y ≤ polarVolume K x}
  have hxs : x ∈ S := ⟨⟨hx,hxc⟩,by exact le_refl (polarVolume (K : Set (E n)) x)⟩
  have hb : closure S ⊆ (K : Set (E n)) :=
    closure_minimal (fun _ h => interior_subset h.1.1) K.isCompact.isClosed
  have hi : closure S ⊆ interior (K : Set (E n)) := by
    intro q hq
    by_contra h
    have H := (polarVolume_boundary K ⟨x,hx⟩ q ⟨subset_closure (hb hq),h⟩).eventually
      (eventually_gt_atTop (polarVolume K x))
    obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually
      (eventually_nhdsWithin_iff.mp H)).exists
    exact (hy' hy.1.1).not_ge hy.2
  obtain ⟨z,hz,hm⟩ := (K.isCompact.of_isClosed_subset isClosed_closure hb).exists_isMinOn
    ⟨x,subset_closure hxs⟩ (f := polarVolume K)
    (fun y hy => (polarVolume_gradient K (hi hy)).hasFDerivAt.continuousAt.continuousWithinAt)
  refine ⟨z,⟨hi hz,closure_minimal (show S ⊆ C from fun _ h => h.1.2) hc hz⟩,
    isMinOn_iff.mpr fun y hy => ?_⟩
  rcases le_total (polarVolume K y) (polarVolume K x) with h|h
  · exact hm (subset_closure (show y ∈ S from ⟨hy,h⟩))
  · exact (isMinOn_iff.mp hm x (subset_closure hxs)).trans h

private lemma point_spec (S : Set (E n))
    (h : ∃ z ∈ interior S, IsMinOn (polarVolume S) (interior S) z) :
    santaloPoint S ∈ interior S ∧ IsMinOn (polarVolume S) (interior S) (santaloPoint S) :=
  Classical.epsilon_spec (p := fun z => z ∈ interior S ∧ IsMinOn (polarVolume S) (interior S) z) h

private lemma point_min (hi : (interior (K : Set (E n))).Nonempty) :
    santaloPoint K ∈ interior (K : Set (E n)) ∧
    IsMinOn (polarVolume K) (interior (K : Set (E n))) (santaloPoint K) := by
  apply point_spec (K : Set (E n))
  simpa using minimum_closed K isClosed_univ (by simpa using hi)

theorem santaloPoint_minimum (hi : (interior (K : Set (E n))).Nonempty) :
    santaloPoint K ∈ interior (K : Set (E n)) ∧
    ∀ z ∈ interior (K : Set (E n)),
      IsMinOn (polarVolume K) (interior (K : Set (E n))) z ↔ z = santaloPoint K := by
  obtain ⟨hs,hm⟩ := point_min K hi
  exact ⟨hs, fun z hz => ⟨fun h => (polarVolume_strictConvexOn K).eq_of_isMinOn h hm hz hs,
    fun e => e.symm ▸ hm⟩⟩

theorem santaloPoint_affine (hi : (interior (K : Set (E n))).Nonempty)
    (T : E n ≃ₗ[ℝ] E n) (b : E n) :
    santaloPoint ((fun x => T x + b) '' (K : Set (E n))) = T (santaloPoint K) + b := by
  let e := T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight b)
  let L := e '' (K : Set (E n))
  have he : e '' interior (K : Set (E n)) = interior L := e.image_interior _
  have hv (x : E n) : polarVolume L (e x) = |T.det.val|⁻¹ * polarVolume K x :=
    (polarVolume_affine (K : Set (E n)) T b x).2
  have hp : 0 < |T.det.val|⁻¹ := inv_pos.mpr (abs_pos.mpr T.det.ne_zero)
  obtain ⟨hs,hm⟩ := point_min K hi
  have H : santaloPoint L ∈ interior L ∧ IsMinOn (polarVolume L) (interior L) (santaloPoint L) := by
    apply point_spec L
    refine ⟨e (santaloPoint K),he ▸ mem_image_of_mem e hs,isMinOn_iff.mpr ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (show y ∈ e '' interior (K : Set (E n)) by rw [he]; exact hy)
    rw [hv,hv]
    exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hm x hx) hp.le
  obtain ⟨x,hx,hxe⟩ := (show santaloPoint L ∈ e '' interior (K : Set (E n)) by rw [he]; exact H.1)
  change santaloPoint L = e (santaloPoint K)
  rw [← hxe]
  apply congrArg e
  apply ((santaloPoint_minimum K hi).2 x hx).mp
  refine isMinOn_iff.mpr fun y hy => ?_
  have h := isMinOn_iff.mp H.2 (e y) (by rw [← he]; exact mem_image_of_mem e hy)
  rw [← hxe,hv,hv] at h
  exact le_of_mul_le_mul_left h hp

private lemma line_deriv {z : E n} (hz : z ∈ interior (K : Set (E n))) (y : E n) :
    HasDerivAt (polarVolume K ∘ AffineMap.lineMap z y)
      ⟪gradient (polarVolume K) z,y-z⟫ (0 : ℝ) := by
  have h : HasDerivAt (AffineMap.lineMap z y) (y-z) (0 : ℝ) := by
    simpa only [show (AffineMap.lineMap z y : ℝ → E n) = fun t => t • (y-z) + z from
      funext (AffineMap.lineMap_apply_module' z y), one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (y-z)).add_const z)
  have h' := (polarVolume_gradient K hz).hasFDerivAt
  rw [inner_gradient_left, h'.fderiv]
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  simpa using h'

theorem polarVolume_min_iff_centroid {z : E n} (hz : z ∈ interior (K : Set (E n))) :
    IsMinOn (polarVolume K) (interior (K : Set (E n))) z ↔
      (polarVolume K z)⁻¹ • (∫ y in diamondPolar ((fun x => x - z) '' (K : Set (E n))),
        y ∂euclideanVolume n) = 0 := by
  obtain ⟨r,hr,hin⟩ := polar_balls K
  have hp : 0 < polarVolume K z := ENNReal.toReal_pos
    ((measure_ball_pos volume 0 hr).trans_le (measure_mono
      (hin z (interior_subset hz) 0 (by simp)))).ne' (pol_compact K hz).measure_lt_top.ne
  have hg := (polarVolume_gradient K hz).gradient
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  rw [smul_eq_zero_iff_right (inv_ne_zero hp.ne'), ← smul_eq_zero_iff_right hn, ← hg]
  constructor
  · intro h
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    rw [toDual_gradient, map_zero]
    exact (h.isLocalMin (isOpen_interior.mem_nhds hz)).fderiv_eq_zero
  intro h
  refine isMinOn_iff.mpr fun y hy => ?_
  have hd := line_deriv K hz y
  rw [h,inner_zero_left] at hd
  have hc := (polarVolume_strictConvexOn K).convexOn.comp_affineMap
    (AffineMap.lineMap z y : ℝ →ᵃ[ℝ] E n)
  have H := hc.le_slope_of_hasDerivAt (by simpa using hz) (by simpa using hy)
    (show (0 : ℝ) < 1 by norm_num) hd
  simpa [slope_def_field] using H

theorem polarVolume_hyperplane (u : E n) (m : ℝ) :
    let S := interior (K : Set (E n)) ∩ {x | ⟪u,x⟫ = m}
    S.Nonempty → ∃ z ∈ S, IsMinOn (polarVolume K) S z ∧
      (∀ y ∈ S, IsMinOn (polarVolume K) S y → y = z) ∧
      ∀ v : E n, ⟪u,v⟫ = 0 → ⟪gradient (polarVolume K) z,v⟫ = 0 := by
  intro S hne
  have hc : IsClosed {x : E n | ⟪u,x⟫ = m} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  obtain ⟨z,hz,hm⟩ := minimum_closed K hc hne
  refine ⟨z,hz,hm,?_,?_⟩
  · have hv : Convex ℝ {x : E n | ⟪u,x⟫ = m} := by
      intro x hx y hy a b _ _ hab
      change ⟪u,x⟫ = m at hx
      change ⟪u,y⟫ = m at hy
      change ⟪u,a • x + b • y⟫ = m
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy,
        ← add_mul, hab, one_mul]
    exact fun y hy h => ((polarVolume_strictConvexOn K).subset inter_subset_left
      (K.convex.interior.inter hv)).eq_of_isMinOn h hm hy hz
  intro v hv
  let g := (AffineMap.lineMap z (v+z) : ℝ →ᵃ[ℝ] E n)
  have he (t : ℝ) : g t = t • v + z := by simp [g,AffineMap.lineMap_apply_module']
  have hg : Continuous g := by
    rw [show (⇑g) = fun t => t • v + z from funext he]
    fun_prop
  have hloc : IsLocalMin (polarVolume K ∘ g) 0 := by
    have h0 : g 0 = z := by simp [he]
    have hnear := hg.continuousAt (x := 0) |>.eventually
      (isOpen_interior.eventually_mem (show g 0 ∈ interior (K : Set (E n)) by rw [h0]; exact hz.1))
    change ∀ᶠ t in 𝓝 (0 : ℝ), polarVolume K (g 0) ≤ polarVolume K (g t)
    rw [h0]
    filter_upwards [hnear] with t ht
    refine isMinOn_iff.mp hm _ ⟨ht,?_⟩
    change ⟪u,g t⟫ = m
    rw [he,inner_add_right,real_inner_smul_right,hv,mul_zero,zero_add]
    exact hz.2
  simpa using hloc.hasDerivAt_eq_zero (line_deriv K hz.1 (v+z))

end A056.Geometry
