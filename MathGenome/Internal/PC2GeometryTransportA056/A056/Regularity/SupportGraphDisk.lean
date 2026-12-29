import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SupportGraphDisk
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizingPlaneControl
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_LIPSCHITZ_APPROX

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MinimizingPlaneControl
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology
namespace A056.Varifold
namespace DiskProof
variable {N m : ℕ} {P : G N m} {V : Varifold (ball (0 : E N) 1) m}
  {F : ↥(ball (0 : E N) 1) → E N}

-- Choose the slope and curvature threshold together, before the tilt threshold.
private lemma small (m : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ (1+d^2)^m * (1-(1/2:ℝ)^m) < Real.exp (-d) := by
  have h : ∀ᶠ d : ℝ in 𝓝 0, (1+d^2)^m * (1-(1/2:ℝ)^m) < Real.exp (-d) :=
    (show Continuous (fun d : ℝ => (1+d^2)^m * (1-(1/2:ℝ)^m)) by fun_prop).continuousAt.eventually_lt
      (show Continuous (fun d : ℝ => Real.exp (-d)) by fun_prop).continuousAt
      (by simp)
  have hh : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 ∧ (1+d^2)^m * (1-(1/2:ℝ)^m) < Real.exp (-d) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      h.filter_mono nhdsWithin_le_nhds] with d hd hd1 he using ⟨hd,hd1,he⟩
  exact hh.exists

private lemma disk (z : planeSubspace P) {s : ℝ} (hs : 0 < s) :
    H m (ball z s) = ω m * ENNReal.ofReal s ^ m := by
  obtain ⟨b⟩ := plane_frame P
  let L := b.repr.symm
  have he : ball z s = L '' ball (L.symm z) s := by
    ext y
    constructor
    · intro hy
      exact ⟨L.symm y, by simpa [mem_ball] using hy, L.apply_symm_apply y⟩
    · rintro ⟨x,hx,rfl⟩
      rw [mem_ball, ← L.apply_symm_apply z, L.isometry.dist_eq]
      exact hx
  rw [he, H, Measure.smul_apply, L.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
  change H m (ball (L.symm z) s) = _
  rw [H_eq_lebesgueVolume, lebesgueVolume_ball _ hs]

variable {f : planeSubspace P → ↥(planeSubspace P)ᗮ} {d : ℝ}

private def liftGraph (f : planeSubspace P → ↥(planeSubspace P)ᗮ) (z : planeSubspace P) :=
  (z : E N) + (f z : E N)

private lemma projected (z : planeSubspace P) : P.val (liftGraph f z) = z := by
  rw [plane_projection, Submodule.starProjection_apply]
  simp only [liftGraph, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (f z).property, add_zero]

private lemma graphLip (hd : 0 < d) (hf : LipschitzWith d.toNNReal f) :
    LipschitzWith (1+d^2).toNNReal (liftGraph f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (by positivity)]
  have hh := hf.dist_le_mul x y
  rw [Real.coe_toNNReal _ hd.le, dist_eq_norm, dist_eq_norm] at hh
  rw [dist_eq_norm, dist_eq_norm, liftGraph, liftGraph, add_sub_add_comm]
  have ho := (planeSubspace P).mem_orthogonal _ |>.mp (f x - f y).property _ (x-y).property
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  change ‖(x.val-y.val)+(↑(f x)-↑(f y) : E N)‖ * ‖(x.val-y.val)+(↑(f x)-↑(f y) : E N)‖ = ‖x-y‖ * ‖x-y‖ + ‖f x-f y‖ * ‖f x-f y‖ at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, hs]
  have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
  nlinarith [sq_nonneg (d^2 * ‖x-y‖), sq_nonneg (d * ‖x-y‖)]

-- Minimize on the closed disk of radius a/2 using a closed ambient representative
-- of the relative support. Comparison with zero places the minimizer inside a/4.
private lemma closest (hd : 0 < d) (hd1 : d < 1) (hf : LipschitzWith d.toNNReal f)
    (h0 : liftGraph f 0 = 0) (hv : (0:E N) ∈ V.relativeSupport)
    (w : planeSubspace P) (hw : w ∈ planeDisk P ((1/128)/8)) :
    ∃ z : planeSubspace P, liftGraph f z ∈ V.relativeSupport ∧
      ball (liftGraph f z) (dist z w) ⊆ ball 0 (1/128) ∧
      dist z w ≤ ‖w‖ ∧ ∀ y, liftGraph f y ∈ V.relativeSupport → dist z w ≤ dist y w := by
  obtain ⟨S,hS,hpre⟩ := isClosed_induced_iff.mp (show IsClosed V.M from Measure.isClosed_support)
  have hsub : V.relativeSupport ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact show x ∈ Subtype.val ⁻¹' S from hpre.symm ▸ hx
  have hg := graphLip hd hf
  have hb (y : planeSubspace P) : dist (liftGraph f y) 0 ≤ 2 * dist y 0 := by
    have h := hg.dist_le_mul y 0
    rw [h0, Real.coe_toNNReal _ (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg)
  have hc := (isCompact_closedBall (0 : planeSubspace P) (1/256)).inter_right
    (hS.preimage hg.continuous)
  have hz0 : (0 : planeSubspace P) ∈ closedBall 0 (1/256) ∩ liftGraph f ⁻¹' S :=
    ⟨mem_closedBall_self (by norm_num), by simpa [h0] using hsub hv⟩
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn ⟨0,hz0⟩ (continuous_id.dist (continuous_const (y := w))).continuousOn
  have hzw : dist z w ≤ ‖w‖ := by simpa using (show dist z w ≤ dist 0 w from hmin hz0)
  have hw' : ‖w‖ < (1/128)/8 := by simpa [planeDisk,mem_ball] using hw
  have hz' := dist_triangle z w 0
  rw [dist_zero_right w] at hz'
  have hu : liftGraph f z ∈ ball 0 1 := mem_ball.mpr (by linarith [hb z])
  refine ⟨z,⟨⟨_,hu⟩,?_,rfl⟩,ball_subset_ball' (by linarith [hb z]),hzw,?_⟩
  · rw [← hpre]
    exact hz.2
  · intro y hy
    by_contra! h
    have ht := dist_triangle y w 0
    rw [dist_zero_right w] at ht
    exact h.not_ge (hmin ⟨mem_closedBall.mpr (by linarith),hsub hy⟩)

-- Hausdorff distortion on the disk with the midpoint ball removed suffices in place of the area formula.
private lemma gap (z u : planeSubspace P) {s : ℝ} (hs : 0 < s)
    (hin : ball u (s/2) ⊆ ball z s)
    (hd : 0 < d) (hf : LipschitzWith d.toNNReal f)
    (hgap : (1+d^2)^m * (1-(1/2:ℝ)^m) < Real.exp (-d)) :
    H m (liftGraph f '' (ball z s \ ball u (s/2))) <
      ENNReal.ofReal (Real.exp (-d)) * ω m * ENNReal.ofReal s ^ m := by
  refine lt_of_le_of_lt (H_image_le_lipschitz (graphLip hd hf).lipschitzOnWith
    (Nat.cast_nonneg m)) ?_
  have hs' : 0 < s/2 := by positivity
  have hfin : H m (ball u (s/2)) ≠ ∞ := by
    rw [disk u hs']
    exact ENNReal.mul_ne_top (ω_lt_top m).ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [measure_sdiff hin measurableSet_ball.nullMeasurableSet hfin, disk z hs, disk u hs',
    ENNReal.rpow_natCast]
  let B := ω m * ENNReal.ofReal s ^ m
  have hb : B ≠ ∞ := ENNReal.mul_ne_top (ω_lt_top m).ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hp : B ≠ 0 := mul_ne_zero (ω_pos m).ne' (pow_ne_zero m (ENNReal.ofReal_pos.mpr hs).ne')
  have he : ω m * ENNReal.ofReal (s/2) ^ m = ENNReal.ofReal ((1/2:ℝ)^m) * B := by
    rw [show s/2 = (1/2)*s by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
      mul_pow, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2), mul_left_comm]
  have ht := ENNReal.mul_lt_mul_left hp hb (ENNReal.ofReal_lt_ofReal_iff
    (Real.exp_pos _ ) |>.mpr hgap)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, mul_assoc,
    ENNReal.sub_mul (fun _ _ => hb), one_mul] at ht
  rw [he, mul_assoc (ENNReal.ofReal (Real.exp (-d)))]
  exact ht

private lemma lower (h : V.UnitScale P F d) {x : E N} (hx : x ∈ V.relativeSupport)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hball : ball x s ⊆ ball 0 (1/128)) :
    ENNReal.ofReal (Real.exp (-d)) * ω m * ENNReal.ofReal s ^ m ≤ V.ballMass x s := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨hi,ν,hν,hF⟩ := h.2.2.2.2.2.1.1
  let lam : LocalVectorMeasure (ball (0 : E N) 1) (E N) :=
    ⟨fun W => -ν.val W, fun W => by simpa [VectorMeasure.variation_neg] using ν.property.1 W,
      fun W Z hw => by rw [VectorMeasure.restrict_neg, ν.property.2 W Z hw]⟩
  have he : Real.exp (-d) ≤ Real.exp (-(d*s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right h.2.2.1 hs1))
  refine (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _) _).trans
    (ballMass_lower_of_integral V h.1 h.2.2.2.1 y hy s d hs
      (hball.trans (ball_subset_ball (by norm_num))) lam ?_ F ?_
      hi.aestronglyMeasurable.restrict (ae_restrict_of_ae (PlaneLimit.bound h)))
  · intro X W hX
    simp [lam, VectorMeasure.integral_neg_vectorMeasure,hν X W hX]
  · intro W A hA _ hw
    simp [lam,hF W A hA,inter_eq_left.mpr hw]

private lemma fill (hd : 0 < d) (hd1 : d < 1)
    (hgap : (1+d^2)^m * (1-(1/2:ℝ)^m) < Real.exp (-d))
    (h : V.UnitScale P F d)
    (hμ : V.ambientWeight.restrict (ball 0 (1/128)) =
        (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)))
    (hf : LipschitzWith d.toNNReal f) (h0 : liftGraph f 0 = 0)
    (hcover : V.relativeSupport ∩ ball 0 (1/128) ⊆ liftGraph f '' planeDisk P (1/128)) :
    liftGraph f '' planeDisk P ((1/128)/8) ⊆ V.relativeSupport ∩ ball 0 (1/128) := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨z,hz,hball,hzw,hmin⟩ := closest hd hd1 hf h0 h.2.2.2.2.1 w hw
  have hw' : ‖w‖ < (1/128)/8 := by simpa [planeDisk,mem_ball] using hw
  by_cases he : z = w
  · subst z
    have hb := (graphLip hd hf).dist_le_mul w 0
    rw [h0,Real.coe_toNNReal _ (by positivity),dist_zero_right w] at hb
    have ht := mul_le_mul_of_nonneg_right (show 1+d^2 ≤ 2 by nlinarith) (norm_nonneg w)
    exact ⟨hz,mem_ball.mpr (by linarith)⟩
  let s := dist z w
  -- The open half-radius ball at the midpoint lies inside both projection disks.
  let u := midpoint ℝ z w
  have hs : 0 < s := dist_pos.mpr he
  have hzu : ball u (s/2) ⊆ ball z s := by
    apply ball_subset_ball'
    simp only [u, s, dist_midpoint_left, Real.norm_ofNat]
    linarith
  have hwu : ball u (s/2) ⊆ ball w s := by
    apply ball_subset_ball'
    simp only [u, s, dist_midpoint_right, Real.norm_ofNat]
    linarith
  have hl := lower h hz hs (by unfold s; linarith) hball
  exfalso
  apply (gap z u hs hzu hd hf hgap).not_ge
  refine hl.trans ?_
  have hmass := congrArg (fun μ : Measure (E N) => μ (ball (liftGraph f z) s)) hμ
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left hball,
    Measure.restrict_apply measurableSet_ball] at hmass
  refine hmass.le.trans (measure_mono ?_)
  rintro x ⟨hx,hx'⟩
  obtain ⟨y,_,rfl⟩ := hcover hx'
  refine ⟨y,⟨?_,fun hy => (hmin y hx'.1).not_gt (mem_ball.mp (hwu hy))⟩,rfl⟩
  have ht : ‖P.val (liftGraph f y - liftGraph f z)‖ ≤ ‖liftGraph f y - liftGraph f z‖ := by
    rw [plane_projection]
    exact (planeSubspace P).norm_starProjection_apply_le _
  rw [map_sub, projected, projected] at ht
  rw [mem_ball,dist_eq_norm] at hx ⊢
  exact ht.trans_lt hx

end DiskProof
open DiskProof

theorem supportGraphDisk_conditional
    (control : PlaneControlSpec.minimizingPlaneControl) :
    SupportGraphDiskSpec.supportGraphDisk := by
  intro N m hm hn
  obtain ⟨d,hd,hd1,hgap⟩ := small m
  refine ⟨d,hd,hd1,?_⟩
  intro l hl hld
  obtain ⟨δ,C,hδ,hC,hc⟩ := control hm hn
  obtain ⟨t,_,ht,_,ha⟩ := lipschitzApprox (N := N) (m := m) l hl (hld.trans_lt hd1)
  obtain ⟨e,he,ha⟩ := ha (1/2048) (by norm_num) (by norm_num)
  refine ⟨min (min δ e) (min d (t/C)), by positivity, ?_⟩
  intro ε hε P V F h
  obtain ⟨⟨hδ',he'⟩,hd',ht'⟩ := (show (ε ≤ δ ∧ ε ≤ e) ∧ ε ≤ d ∧ ε ≤ t/C by
    simpa only [le_min_iff] using hε)
  obtain ⟨hμ,hθ,_,_,f,hf,_,_,hg,_⟩ := ha P V F (Good.enlarge h he')
  have hcover : V.relativeSupport ∩ ball 0 (1/128) ⊆ liftGraph f '' planeDisk P (1/128) := by
    intro x hx
    refine hg ⟨hx,?_⟩
    intro s hs hs'
    refine (hc ε hδ' P V F h x ⟨hx.1,ball_subset_ball (by norm_num) hx.2⟩ s hs
      (by linarith)).2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp ht'
  obtain ⟨z,_,hz⟩ := hcover ⟨h.2.2.2.2.1,mem_ball_self (by norm_num)⟩
  have hz0 : z = 0 := by
    apply Subtype.ext
    rw [← projected (f := f) z,hz,map_zero]
    rfl
  subst z
  have hzero : f 0 = 0 := by
    apply Subtype.ext
    simpa [liftGraph] using hz
  exact ⟨hμ,hθ,f,hf,hzero,hcover,fill hd hd1 hgap (Good.enlarge h hd') hμ
    (hf.weaken (Real.toNNReal_mono hld)) hz hcover⟩

end A056.Varifold

theorem _root_.«A056».«Varifold».«supportGraphDisk» : _root_.«A056».«Varifold».«SupportGraphDiskSpec».«supportGraphDisk» :=
  @_root_.«A056».«Varifold».«supportGraphDisk_conditional» (@_root_.«A056».«Varifold».«minimizingPlaneControl»)
