import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoidExist
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open InnerProductSpace

private theorem symmRoot (A : V →ₗ[ℝ] V) (h : A.IsPositive) :
    ∃ R : V →ₗ[ℝ] V, R.IsPositive ∧ ∀ x, R (R x) = A x := by
  let e := h.isSymmetric.eigenvectorBasis rfl
  let d := h.isSymmetric.eigenvalues rfl
  let R : V →L[ℝ] V := ∑ i, Real.sqrt (d i) • rankOne ℝ (e i) (e i)
  have hp : R.IsPositive := ContinuousLinearMap.isPositive_sum _ fun i _ =>
    (isPositive_rankOne_self _).smul_of_nonneg (Real.sqrt_nonneg _)
  have he (i) : R (e i) = Real.sqrt (d i) • e i := by
    simp [R, rankOne_apply, orthonormal_iff_ite.mp e.orthonormal]
  refine ⟨R.toLinearMap, hp.toLinearMap, ?_⟩
  suffices R.toLinearMap.comp R.toLinearMap = A from fun x => DFunLike.congr_fun this x
  apply e.toBasis.ext
  intro i
  change R (R (e i)) = A (e i)
  rw [he, map_smul, he, smul_smul, Real.mul_self_sqrt (h.nonneg_eigenvalues rfl i)]
  simp [e]

private theorem polarNorm (T : V ≃ₗ[ℝ] V) :
    ∃ S : V ≃ₗ[ℝ] V, S.toLinearMap.IsSymmetric ∧
      (∀ x, x ≠ 0 → 0 < ⟪S x,x⟫) ∧ ∀ x, ‖S x‖ = ‖T x‖ := by
  obtain ⟨S, hs, hsq⟩ := symmRoot _ (LinearMap.isPositive_adjoint_comp_self T.toLinearMap)
  have hn (x) : ‖S x‖ = ‖T x‖ := by
    have a := hs.isSymmetric (S x) x
    rw [hsq, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at a
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a.symm
  have hi : Function.Injective S := by
    intro x y hxy
    apply T.injective
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← hn, map_sub, hxy, sub_self, norm_zero]
  refine ⟨LinearEquiv.ofBijective S ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩,
    hs.isSymmetric, ?_, hn⟩
  intro x hx
  change 0 < ⟪S x,x⟫
  obtain ⟨R, hr, hr2⟩ := symmRoot S hs
  rw [← hr2, hr.isSymmetric, real_inner_self_eq_norm_sq]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  apply hx
  apply hi
  rw [← hr2 x, he, map_zero, map_zero]

private theorem ell_mem (z : V) (T : V ≃ₗ[ℝ] V) (x : V) :
    x ∈ (fun y => z + T y) '' (unitBody V : Set V) ↔ ‖T.symm (x - z)‖ ≤ 1 := by
  change x ∈ (fun y => z + T y) '' closedBall (0 : V) 1 ↔ _
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [mem_closedBall, dist_zero_right] using hy
  · intro h
    exact ⟨T.symm (x - z), by simpa [mem_closedBall] using h, by simp⟩

theorem positiveParam :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {z : V} {Q : Set V}, IsEllipsoidAt z Q →
    (∃ T : V ≃ₗ[ℝ] V, (∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) ∧
      (∀ x, x ≠ 0 → 0 < ⟪T x, x⟫) ∧ Q = (fun x => z + T x) '' (unitBody V : Set V)) ∧
    (∃ (T : V ≃ₗ[ℝ] V) (b : V), (∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) ∧
      (∀ x, x ≠ 0 → 0 < ⟪T x, x⟫) ∧ Q = {x | ‖T x + b‖ ≤ 1}) := by
  intro V _ _ _ z Q h
  obtain ⟨T,rfl⟩ := h
  obtain ⟨S, hs, hp, hn⟩ := polarNorm T.symm
  constructor
  · refine ⟨S.symm, hs.toLinearMap_symm, ?_, ?_⟩
    · intro x hx
      rw [real_inner_comm]
      simpa using hp (S.symm x) (by simpa using hx)
    · ext x
      rw [ell_mem, ell_mem, LinearEquiv.symm_symm, hn]
  · refine ⟨S, -S z, hs, hp, ?_⟩
    ext x
    rw [ell_mem, mem_ofPred_eq, ← hn, map_sub, sub_eq_add_neg]

private theorem innerBall (K : ConvexBody V) (h : IsFullBody K) :
    ∃ a : V, ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ (K : Set V) := by
  obtain ⟨a,ha⟩ := h.2
  exact ⟨a, nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)⟩

private def feasible (K L : ConvexBody V) : Set (V × (V →L[ℝ] V)) :=
  {p | ∀ x ∈ (K : Set V), p.1 + p.2 x ∈ (L : Set V)}

private theorem compactFeasible (K L : ConvexBody V) (h : IsFullBody K) :
    IsCompact (feasible K L) := by
  obtain ⟨a,r,hr,ha⟩ := innerBall K h
  obtain ⟨M,hM⟩ := L.isCompact.isBounded.exists_norm_le
  obtain ⟨y,hy⟩ := L.nonempty
  have hm := (norm_nonneg y).trans (hM y hy)
  let C := (M + M) / r
  apply isCompact_iff_isClosed_bounded.mpr
  constructor
  · unfold feasible
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      L.isCompact.isClosed.preimage (show Continuous
        (fun p : V × (V →L[ℝ] V) => p.1 + p.2 x) by fun_prop)
  · apply (isBounded_closedBall (x := (0 : V × (V →L[ℝ] V))) (r := max (M + C * ‖a‖) C)).subset
    intro p hp
    have h0 := hM _ (hp a (ha (mem_closedBall_self hr.le)))
    have hb : ‖p.2‖ ≤ C := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg (add_nonneg hm hm) hr.le)
      intro x hx
      have hx' : a + r • x ∈ closedBall a r := by
        simp [mem_closedBall, dist_eq_norm, norm_smul, hx, abs_of_pos hr]
      have h1 := hM _ (hp _ (ha hx'))
      have h2 := (norm_sub_le (p.1 + p.2 (a + r • x)) (p.1 + p.2 a)).trans (add_le_add h1 h0)
      rw [map_add, map_smul, add_sub_add_left_eq_sub, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h2
      exact (le_div_iff₀ hr).mpr (by rw [mul_comm]; exact h2)
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le_max ?_ hb
    have h3 := (norm_sub_le (p.1 + p.2 a) (p.2 a)).trans
      (add_le_add h0 ((p.2.le_opNorm a).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))))
    simpa using h3

theorem maximalAffineDet (K L : ConvexBody V) (hK : IsFullBody K) (hL : IsFullBody L) :
    ∃ (z : V) (T : V ≃ₗ[ℝ] V), (∀ x ∈ (K : Set V), z + T x ∈ (L : Set V)) ∧
      ∀ (w : V) (U : V ≃ₗ[ℝ] V), (∀ x ∈ (K : Set V), w + U x ∈ (L : Set V)) →
        |LinearMap.det U.toLinearMap| ≤ |LinearMap.det T.toLinearMap| := by
  obtain ⟨a,r,hr,ha⟩ := innerBall L hL
  obtain ⟨M,hM⟩ := K.isCompact.isBounded.exists_norm_le
  obtain ⟨y,hy⟩ := K.nonempty
  have hm := (norm_nonneg y).trans (hM y hy)
  have hm' := add_pos_of_nonneg_of_pos hm one_pos
  let c := r / (M + 1)
  have hc := div_pos hr hm'
  let q : V × (V →L[ℝ] V) := (a,c • ContinuousLinearMap.id ℝ V)
  have hq : q ∈ feasible K L := by
    intro x hx
    apply ha
    change a + c • x ∈ closedBall a r
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_add_of_nonneg_right zero_le_one))
      hc.le).trans (div_mul_cancel₀ r hm'.ne').le
  let f := fun p : V × (V →L[ℝ] V) => |p.2.det|
  have hf : Continuous f := (ContinuousLinearMap.continuous_det.comp continuous_snd).abs
  obtain ⟨p,hp,hmax⟩ := (compactFeasible K L hK).exists_isMaxOn ⟨q,hq⟩ hf.continuousOn
  have hp' : 0 < f p := by
    refine lt_of_lt_of_le ?_ (hmax hq)
    change 0 < |LinearMap.det (c • (LinearMap.id : V →ₗ[ℝ] V))|
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact abs_pos.mpr (pow_ne_zero _ hc.ne')
  have hd : LinearMap.det p.2.toLinearMap ≠ 0 := abs_pos.mp hp'
  refine ⟨p.1,p.2.toLinearMap.equivOfDetNeZero hd,hp,?_⟩
  intro w U hU
  exact hmax (a := (w,U.toLinearMap.toContinuousLinearMap)) hU

variable [MeasurableSpace V] [BorelSpace V]

theorem volume_affine_image (z : V) (T : V ≃ₗ[ℝ] V) (Q : Set V) :
    volume ((fun x => z + T x) '' Q) =
      ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume Q := by
  rw [← measure_preimage_add volume z]
  have h : (fun y => z + y) ⁻¹' ((fun x => z + T x) '' Q) = T.toLinearMap '' Q := by
    ext y
    simp
  rw [h, Measure.addHaar_image_linearMap]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem fullUnit (h : 1 ≤ Module.finrank ℝ V) : IsFullBody (unitBody V) := by
  refine ⟨h,0,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact closedBall_mem_nhds _ one_pos

theorem exists_extremal :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V), IsFullBody K →
    (∃ Q, IsJohnEllipsoid K Q) ∧ (∃ Q, IsLoewnerEllipsoid K Q) := by
  intro W _ _ _ _ _ K hK
  constructor
  · obtain ⟨z,T,hT,hm⟩ := maximalAffineDet (unitBody W) K (fullUnit hK.1) hK
    refine ⟨_,hK,⟨z,T,rfl⟩,image_subset_iff.mpr hT,?_⟩
    rintro _ ⟨w,U,rfl⟩ hU
    rw [volume_affine_image, volume_affine_image]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hm w U (image_subset_iff.mp hU))) bot_le
  · obtain ⟨z,T,hT,hm⟩ := maximalAffineDet K (unitBody W) hK (fullUnit hK.1)
    refine ⟨_,hK,⟨-T.symm z,T.symm,rfl⟩,?_,?_⟩
    · intro x hx
      exact ⟨_,hT x hx, by simp⟩
    · rintro _ ⟨w,U,rfl⟩ hU
      have hu : ∀ x ∈ (K : Set W), -U.symm w + U.symm x ∈ (unitBody W : Set W) := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := hU hx
        simpa using hy
      have hh := hm _ _ hu
      rw [LinearEquiv.det_coe_symm, abs_inv] at hh
      rw [volume_affine_image, volume_affine_image, LinearEquiv.det_coe_symm, abs_inv]
      have hn : LinearMap.det U.toLinearMap ≠ 0 := by
        rw [← LinearEquiv.coe_det]
        exact Units.ne_zero _
      have hi := one_div_le_one_div_of_le (inv_pos.mpr (abs_pos.mpr hn)) hh
      simp only [one_div,inv_inv] at hi
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hi) bot_le

omit [MeasurableSpace V] [BorelSpace V] in
theorem IsEllipsoid.affine_image {Q : Set V} (h : IsEllipsoid Q) (z : V) (T : V ≃ₗ[ℝ] V) :
    IsEllipsoid ((fun x => z + T x) '' Q) := by
  obtain ⟨w,U,rfl⟩ := h
  refine ⟨z + T w,U.trans T,?_⟩
  rw [image_image]
  simp [add_assoc]

private theorem transportForward (K L : ConvexBody V) (z : V) (T : V ≃ₗ[ℝ] V)
    (Q : Set V) (h : (L : Set V) = (fun x => z + T x) '' (K : Set V)) :
    (IsJohnEllipsoid K Q → IsJohnEllipsoid L ((fun x => z + T x) '' Q)) ∧
    (IsLoewnerEllipsoid K Q → IsLoewnerEllipsoid L ((fun x => z + T x) '' Q)) := by
  let f := fun x => z + T x
  let g := fun x => -T.symm z + T.symm x
  have hfg (S : Set V) : f '' (g '' S) = S := by
    rw [image_image]
    simp [f,g]
  have hg : g '' (L : Set V) = (K : Set V) := by
    rw [h,image_image]
    simp [g]
  have full (hK : IsFullBody K) : IsFullBody L := by
    let e := T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft z)
    refine ⟨hK.1,?_⟩
    rw [h]
    change (interior (e '' (K : Set V))).Nonempty
    rw [← e.image_interior]
    exact hK.2.image _
  have hv {S R : Set V} (hSR : volume S ≤ volume R) :
      volume (f '' S) ≤ volume (f '' R) := by
    unfold f
    rw [volume_affine_image,volume_affine_image]
    exact mul_le_mul_of_nonneg_left hSR bot_le
  constructor
  · rintro ⟨hk,hq,hsub,hm⟩
    refine ⟨full hk,hq.affine_image z T,by rw [h]; exact image_mono hsub,?_⟩
    intro F hF hs
    have hb : g '' F ⊆ (K : Set V) := (image_mono hs).trans hg.subset
    have hv' := hv (hm _ (hF.affine_image (-T.symm z) T.symm) hb)
    change volume (f '' (g '' F)) ≤ _ at hv'
    rwa [hfg] at hv'
  · rintro ⟨hk,hq,hsub,hm⟩
    refine ⟨full hk,hq.affine_image z T,by rw [h]; exact image_mono hsub,?_⟩
    intro F hF hs
    have hb : (K : Set V) ⊆ g '' F := hg.symm.subset.trans (image_mono hs)
    have hv' := hv (hm _ (hF.affine_image (-T.symm z) T.symm) hb)
    change _ ≤ volume (f '' (g '' F)) at hv'
    rwa [hfg] at hv'

theorem affine_transport :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K L : ConvexBody V) (z : V) (T : V ≃ₗ[ℝ] V)
    (Q : Set V), (L : Set V) = (fun x => z + T x) '' (K : Set V) →
    (IsJohnEllipsoid K Q ↔ IsJohnEllipsoid L ((fun x => z + T x) '' Q)) ∧
    (IsLoewnerEllipsoid K Q ↔ IsLoewnerEllipsoid L ((fun x => z + T x) '' Q)) := by
  intro W _ _ _ _ _ K L z T Q h
  have hf := transportForward K L z T Q h
  have hg (S : Set W) :
      (fun x => -T.symm z + T.symm x) '' ((fun x => z + T x) '' S) = S := by
    rw [image_image]
    simp
  have hb := transportForward L K (-T.symm z) T.symm ((fun x => z + T x) '' Q)
    (by rw [h,hg])
  rw [hg] at hb
  exact ⟨⟨hf.1,hb.1⟩,⟨hf.2,hb.2⟩⟩

end A056.Geometry
