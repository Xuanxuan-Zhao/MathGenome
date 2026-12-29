import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GEllipsoidExist
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_02
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Metric Set InnerProductSpace
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem strictDet (T : V →ₗ[ℝ] V) (hs : T.IsSymmetric)
    (hp : ∀ x, x ≠ 0 → 0 < ⟪T x,x⟫)
    (ht : LinearMap.trace ℝ V T ≤ Module.finrank ℝ V)
    (hne : T ≠ LinearMap.id) : |T.det| < 1 := by
  let d := hs.eigenvalues rfl
  let e := hs.eigenvectorBasis rfl
  have he (i) : T (e i) = d i • e i := by simp [e,d]
  have hd (i) : 0 < d i := by
    have h := hp (e i) (e.orthonormal.ne_zero i)
    simpa [he, real_inner_smul_left, real_inner_self_eq_norm_sq, e.norm_eq_one] using h
  have hn : ∃ i, d i ≠ 1 := by
    by_contra! h
    apply hne
    apply e.toBasis.ext
    intro i
    change T (e i) = e i
    rw [he,h,one_smul]
  obtain ⟨i,hi⟩ := hn
  rw [hs.det_eq_prod_eigenvalues rfl]
  change |∏ j, d j| < 1
  have hpos := Finset.prod_pos (s := Finset.univ) (fun j _ => hd j)
  rw [abs_of_pos hpos, ← Real.log_neg_iff hpos, Real.log_prod (fun j _ => (hd j).ne')]
  refine lt_of_lt_of_le (b := ∑ j, (d j - 1))
    (Finset.sum_lt_sum (fun j _ => Real.log_le_sub_one_of_pos (hd j))
      ⟨i,Finset.mem_univ _,Real.log_lt_sub_one_of_pos (hd i) hi⟩) ?_
  rw [hs.trace_eq_sum_eigenvalues rfl] at ht
  simpa [Finset.sum_sub_distrib, sub_nonpos,d] using ht

private theorem momentTrace {m : ℕ} (u : Fin m → V) (c : Fin m → ℝ)
    (h : ∀ x : V, (∑ i, (c i * ⟪u i,x⟫) • u i) = x) (T : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V T = ∑ i, c i * ⟪u i,T (u i)⟫ := by
  have H : T = ∑ i, c i • (innerₛₗ ℝ (u i)).smulRight (T (u i)) := by
    ext x
    simpa [LinearMap.sum_apply,smul_smul] using (congrArg T (h x)).symm
  conv_lhs => rw [H]
  simp [LinearMap.trace_smulRight]

private theorem contactDet {K : ConvexBody V} (hc : HasContactDecomposition K)
    (T : V ≃ₗ[ℝ] V) (b : V) (hs : T.toLinearMap.IsSymmetric)
    (hp : ∀ x, x ≠ 0 → 0 < ⟪T x,x⟫)
    (hf : ∀ x, IsContact K x → ⟪x,b + T x⟫ ≤ 1) :
    ((∀ x, T x = x) ∧ b = 0) ∨ |T.toLinearMap.det| < 1 := by
  obtain ⟨m,u,c,hu,hz,hm⟩ := hc
  have hn (i) : ‖u i‖ = 1 := (hu i).1.1
  have hsum : ∑ i, c i * ⟪u i,b⟫ = 0 := by
    simpa [sum_inner,real_inner_smul_left] using congrArg (fun x => ⟪x,b⟫) hz
  by_cases h : T.toLinearMap = LinearMap.id
  · have he (x) : T x = x := DFunLike.congr_fun h x
    left
    refine ⟨he,?_⟩
    have hn' (i) : c i * ⟪u i,b⟫ ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (hu i).2.le
      simpa [inner_add_right,he,real_inner_self_eq_norm_sq,hn] using hf _ (hu i).1
    have ha := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn' i)).mp hsum
    exact (hm b).symm.trans (Finset.sum_eq_zero fun i hi => by rw [ha i hi,zero_smul])
  right
  apply strictDet _ hs hp _ h
  have hw := momentTrace u c hm LinearMap.id
  simp [hn,LinearMap.trace_id] at hw
  rw [momentTrace u c hm, hw, ← zero_add (∑ i, c i * ⟪u i,T.toLinearMap (u i)⟫), ← hsum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add, ← inner_add_right]
  exact mul_le_of_le_one_right (hu i).2.le (hf _ (hu i).1)

theorem IsContact.support_of_unit_subset {K : ConvexBody V} (hk : IsFullBody K)
    (hb : (unitBody V : Set V) ⊆ (K : Set V)) {x : V} (hx : IsContact K x) :
    ∀ y ∈ (K : Set V), ⟪x,y⟫ ≤ 1 := by
  have htop := K.convex.interior_nonempty_iff_affineSpan_eq_top.mp hk.2
  have hr : x ∉ intrinsicInterior ℝ (K : Set V) := by
    rintro ⟨p,hp,rfl⟩
    obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    apply hx.2.2
    apply mem_interior_iff_mem_nhds.mpr
    apply Metric.mem_nhds_iff.mpr
    refine ⟨r,hr,?_⟩
    intro y hy
    exact hb' (a := ⟨y,by rw [htop]; trivial⟩) hy
  obtain ⟨v,_,hv,hs,_⟩ := relativeBoundary_unit_support K.nonempty K.convex x ⟨hx.2.1,hr⟩
  have h := hs v (hb (show v ∈ closedBall (0 : V) 1 by simp [mem_closedBall,hv]))
  rw [inner_sub_right,real_inner_self_eq_norm_sq,hv] at h
  have he : v = x := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hh := norm_sub_sq_real v x
    rw [hv,hx.1] at hh
    nlinarith
  subst v
  intro y hy
  have hm := hs y hy
  rw [inner_sub_right,real_inner_self_eq_norm_sq,hx.1] at hm
  linarith

variable [MeasurableSpace V] [BorelSpace V]

private theorem shrinkVolume (T : V ≃ₗ[ℝ] V) (b : V) (h : |T.toLinearMap.det| < 1)
    {F : Set V} (hf : volume F ≤ volume (unitBody V : Set V)) :
    volume ((fun x => b + T x) '' F) < volume (unitBody V : Set V) := by
  rw [volume_affine_image]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf bot_le) ?_
  have hp : 0 < volume (unitBody V : Set V) := measure_closedBall_pos volume _ one_pos
  have ht := (unitBody V).isCompact.measure_lt_top (μ := volume)
  have hl : ENNReal.ofReal |T.toLinearMap.det| < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr h
  simpa using ENNReal.mul_lt_mul_left hp.ne' ht.ne hl

theorem contact_sufficient :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V), IsFullBody K →
    HasContactDecomposition K →
    ((unitBody V : Set V) ⊆ (K : Set V) →
      IsJohnEllipsoid K (unitBody V) ∧ ∀ F, IsJohnEllipsoid K F → F = (unitBody V : Set V)) ∧
    ((K : Set V) ⊆ (unitBody V : Set V) →
      IsLoewnerEllipsoid K (unitBody V) ∧ ∀ F, IsLoewnerEllipsoid K F → F = (unitBody V : Set V)) := by
  intro W _ _ _ _ _ K hk hc
  have hball : IsEllipsoid (unitBody W : Set W) := by
    refine ⟨0,LinearEquiv.refl ℝ W,?_⟩
    simp
  constructor
  · intro hb
    have unique (F : Set W) (hF : IsEllipsoid F) (hsub : F ⊆ (K : Set W))
        (hv : volume (unitBody W : Set W) ≤ volume F) : F = (unitBody W : Set W) := by
      obtain ⟨b,hb'⟩ := hF
      obtain ⟨T,hs,hp,rfl⟩ := (positiveParam hb').1
      have hf (x : W) (hx : IsContact K x) : ⟪x,b + T x⟫ ≤ 1 := by
        apply hx.support_of_unit_subset hk hb
        exact hsub ⟨x,show x ∈ closedBall (0 : W) 1 by simp [mem_closedBall,hx.1],rfl⟩
      rcases contactDet hc T b hs hp hf with ⟨he,rfl⟩ | hd
      · simp [he]
      · exact False.elim ((shrinkVolume T b hd le_rfl).not_ge hv)
    refine ⟨⟨hk,hball,hb,?_⟩,fun F h => unique F h.2.1 h.2.2.1 (h.2.2.2 _ hball hb)⟩
    intro F hF hs
    rcases le_total (volume (unitBody W : Set W)) (volume F) with hv | hv
    · rw [unique F hF hs hv]
    · exact hv
  · intro hb
    have unique (F : Set W) (hF : IsEllipsoid F) (hsub : (K : Set W) ⊆ F)
        (hv : volume F ≤ volume (unitBody W : Set W)) : F = (unitBody W : Set W) := by
      obtain ⟨z,hz⟩ := hF
      obtain ⟨T,b,hs,hp,hq⟩ := (positiveParam hz).2
      have hf (x : W) (hx : IsContact K x) : ⟪x,b + T x⟫ ≤ 1 := by
        have hxK : x ∈ (K : Set W) := K.isCompact.isClosed.closure_eq ▸ hx.2.1
        have hxF := hsub hxK
        rw [hq] at hxF
        refine (real_inner_le_norm _ _).trans ?_
        rw [hx.1,one_mul,add_comm]
        exact hxF
      rcases contactDet hc T b hs hp hf with ⟨he,rfl⟩ | hd
      · rw [hq]
        change _ = closedBall (0 : W) 1
        ext x
        simp [he,mem_closedBall]
      · have hi : (unitBody W : Set W) ⊆ (fun x => b + T x) '' F := by
          intro y hy
          change y ∈ closedBall (0 : W) 1 at hy
          refine ⟨T.symm (y - b),?_,by simp⟩
          rw [hq]
          simpa [mem_closedBall] using hy
        exact False.elim ((shrinkVolume T b hd hv).not_ge (measure_mono hi))
    refine ⟨⟨hk,hball,hb,?_⟩,fun F h => unique F h.2.1 h.2.2.1 (h.2.2.2 _ hball hb)⟩
    intro F hF hs
    rcases le_total (volume F) (volume (unitBody W : Set W)) with hv | hv
    · rw [unique F hF hs hv]
    · exact hv

end A056.Geometry
