import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D02_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D02_03
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Metric
open scoped Pointwise RealInnerProductSpace
universe u
namespace A056.Geometry
open private momentTrace from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GContactSufficient
open private contact_of_bound from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GContactNecessary
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : ConvexBody V} {Q : Set V}

private theorem extremal_center {a z : V}
    (h : IsJohnEllipsoid K Q ∨ IsLoewnerEllipsoid K Q)
    (hz : IsEllipsoidAt z Q) (ha : ∀ x ∈ K, a + a - x ∈ K) : z = a := by
  let f := fun x : V => a + a - x
  have hf : (K : Set V) = f '' (K : Set V) := by
    refine Subset.antisymm (fun x hx => ⟨f x, ha x hx, ?_⟩) (image_subset_iff.mpr ha)
    simp [f]
  have ht := affine_transport K K (a+a) (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) Q
    (by simpa [f,sub_eq_add_neg] using hf)
  have he : f '' Q = Q := by
    rcases h with h|h
    · simpa [f,sub_eq_add_neg] using (john_loewner K h.1).1.unique (ht.1.mp h) h
    · simpa [f,sub_eq_add_neg] using (john_loewner K h.1).2.1.unique (ht.2.mp h) h
  obtain ⟨T,rfl⟩ := hz
  let g := fun x : V => z + T x
  let d := a + a - (z + z)
  have hc : Continuous g := continuous_const.add T.continuous_of_finiteDimensional
  obtain ⟨x,⟨y,hy,rfl⟩,hm⟩ := ((unitBody V).isCompact.image hc).exists_isMaxOn
    ((unitBody V).nonempty.image g) (continuous_const.inner continuous_id |>.continuousOn :
      ContinuousOn (fun x => ⟪d,x⟫) _)
  have hn : -y ∈ unitBody V := by
    change y ∈ closedBall (0 : V) 1 at hy
    change -y ∈ closedBall (0 : V) 1
    simpa [mem_closedBall] using hy
  have hw : d + g y ∈ g '' (unitBody V : Set V) := by
    change f '' (g '' (unitBody V : Set V)) = _ at he
    rw [← he]
    refine ⟨g (-y), ⟨_,hn,rfl⟩, ?_⟩
    simp only [f,g,d,map_neg]
    abel
  have hh : ⟪d,d + g y⟫ ≤ ⟪d,g y⟫ := hm hw
  rw [inner_add_right,real_inner_self_eq_norm_sq] at hh
  have hd : d = 0 := norm_eq_zero.mp (by nlinarith)
  have h2 : (2 : ℝ) • z = (2 : ℝ) • a := by
    rw [two_smul,two_smul]
    exact (sub_eq_zero.mp hd).symm
  exact smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0) h2

private theorem contact_bound (h : IsJohnEllipsoid K (unitBody V)) {x : V} (hx : x ∈ K)
    (b : ℝ) (hb : ∀ u, IsContact K u → -b ≤ ⟪u,x⟫) :
    ‖x‖ ^ 2 ≤ (Module.finrank ℝ V : ℝ) * b := by
  obtain ⟨m,u,c,hu,hz,hm⟩ := contactNecessary K (.inl h)
  have hn (i) : ‖u i‖ = 1 := (hu i).1.1
  have hw := momentTrace u c hm LinearMap.id
  simp [hn,LinearMap.trace_id] at hw
  have hs : ∑ i, c i * ⟪u i,x⟫ = 0 := by
    simpa [sum_inner,real_inner_smul_left] using congrArg (fun y => ⟪y,x⟫) hz
  have ht := congrArg (fun y => ⟪y,x⟫) (hm x)
  simp only [sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq] at ht
  rw [← ht,hw,← add_zero ((∑ i, c i) * b),← mul_zero (1-b),← hs,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hl := hb _ (hu i).1
  have hr := IsContact.support_of_unit_subset h.1 h.2.2.1 (hu i).1 x hx
  nlinarith only [mul_nonneg (hu i).2.le
    (mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ b + ⟪u i,x⟫ by linarith))]

private theorem ratio_bound (h : IsJohnEllipsoid K Q) (z : V) {r : ℝ} (hr : 0 < r)
    (hs : (fun x => x - z) '' (K : Set V) ⊆ r • ((fun x => x - z) '' Q)) :
    let n : ℝ := Module.finrank ℝ V
    let v := ((volume (K : Set V)).toReal / (volume Q).toReal) ^ n⁻¹
    1 ≤ v ∧ v ≤ r := by
  have htr (S : Set V) : volume ((fun x => x - z) '' S) = volume S := by
    rw [← measure_preimage_add volume (-z)]
    congr 1
    ext x
    simp [sub_eq_iff_eq_add,add_comm,add_assoc]
  have hq : volume Q ≠ 0 := by
    obtain ⟨w,T,rfl⟩ := h.2.1
    rw [volume_affine_image]
    have hn : LinearMap.det T.toLinearMap ≠ 0 := by
      rw [← LinearEquiv.coe_det]
      exact Units.ne_zero _
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (abs_pos.mpr hn)).ne'
      (measure_closedBall_pos volume (0 : V) one_pos).ne'
  have hk := K.isCompact.measure_lt_top (μ := volume)
  have hf := (measure_mono h.2.2.1).trans_lt hk
  have hp := ENNReal.toReal_pos hq hf.ne
  have hl := ENNReal.toReal_mono hk.ne (measure_mono h.2.2.1)
  have hu := measure_mono (μ := volume) hs
  rw [htr,Measure.addHaar_smul,htr,abs_of_pos (pow_pos hr _)] at hu
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos hr _).le] at hv
  dsimp only
  refine ⟨Real.one_le_rpow ((one_le_div hp).mpr hl) (by positivity), ?_⟩
  exact (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hp).mpr hv)
    (by positivity : 0 ≤ (Module.finrank ℝ V : ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast hr.le (Nat.ne_of_gt h.1.1))

theorem john_position : 
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (Q : Set V) (z : V),
    IsJohnEllipsoid K Q → IsEllipsoidAt z Q →
    let n : ℝ := Module.finrank ℝ V
    let E := (fun x => x - z) '' Q
    let S := (fun x => x - z) '' (K : Set V)
    let r := ((volume (K : Set V)).toReal / (volume Q).toReal) ^ n⁻¹
    E ⊆ S ∧ S ⊆ n • E ∧ 1 ≤ r ∧ r ≤ n ∧
    ∀ a : V, (∀ x ∈ K, a + a - x ∈ K) →
      z = a ∧ S ⊆ Real.sqrt n • E ∧ r ≤ Real.sqrt n := by
  intro W _ _ _ _ _ A F z h hz n E S r
  obtain ⟨T,hT⟩ := hz
  let f := fun x : W => -T.symm z + T.symm x
  have hc : Convex ℝ (f '' (A : Set W)) := by
    have hh := (A.convex.linear_image T.symm.toLinearMap).translate (-T.symm z)
    rw [image_image] at hh
    exact hh
  have hf : Continuous f := continuous_const.add T.symm.continuous_of_finiteDimensional
  let L : ConvexBody W := ⟨_, hc, A.isCompact.image hf, A.nonempty.image f⟩
  have hj : IsJohnEllipsoid L (unitBody W) := by
    have hh := (affine_transport A L (-T.symm z) T.symm F rfl).1.mp h
    rw [hT,image_image] at hh
    simpa using hh
  have hn : 0 < n := by unfold n; exact_mod_cast (show 0 < Module.finrank ℝ W from h.1.1)
  have pull (b : ℝ) (hb : 0 < b) (hb' : ∀ x ∈ L, ‖x‖ ≤ b) : S ⊆ b • E := by
    rintro _ ⟨x,hx,rfl⟩
    have hl := hb' (f x) ⟨x,hx,rfl⟩
    let y := b⁻¹ • f x
    have hy : y ∈ unitBody W := by
      change b⁻¹ • f x ∈ closedBall (0 : W) 1
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb)]
      exact (inv_mul_le_iff₀ hb).mpr (by simpa using hl)
    refine ⟨_,⟨z + T y, hT.symm ▸ (show z + T y ∈ (fun t => z + T t) '' (unitBody W : Set W)
      from ⟨_,hy,rfl⟩), rfl⟩, ?_⟩
    dsimp only
    rw [add_sub_cancel_left,← map_smul,show b • y = f x from smul_inv_smul₀ hb.ne' _]
    simp [f,sub_eq_add_neg,add_comm]
  have hg : S ⊆ n • E := by
    apply pull n hn
    intro x hx
    have hh := contact_bound hj hx ‖x‖ fun u hu => by
      have hh := real_inner_le_norm u (-x)
      rw [inner_neg_right,hu.1,norm_neg,one_mul] at hh
      linarith
    change ‖x‖ ^ 2 ≤ n * ‖x‖ at hh
    nlinarith [norm_nonneg x]
  have hv := ratio_bound h z hn hg
  refine ⟨image_mono h.2.2.1,hg,hv.1,hv.2,?_⟩
  intro a ha
  have he := extremal_center (.inl h) ⟨T,hT⟩ ha
  subst a
  have hs : S ⊆ Real.sqrt n • E := by
    apply pull _ (Real.sqrt_pos.mpr hn)
    intro x hx
    have hm : -x ∈ L := by
      obtain ⟨y,hy,rfl⟩ := (show x ∈ f '' (A : Set W) from hx)
      refine ⟨_,ha y hy,?_⟩
      simp only [f,map_sub,map_add]
      abel
    apply Real.le_sqrt_of_sq_le
    have hh := contact_bound hj hx 1 fun u hu => by
      have hw := IsContact.support_of_unit_subset hj.1 hj.2.2.1 hu _ hm
      rw [inner_neg_right] at hw
      linarith
    rwa [mul_one] at hh
  exact ⟨rfl,hs,(ratio_bound h z (Real.sqrt_pos.mpr hn) hs).2⟩

private theorem polar_ball (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] :
    diamondPolar (unitBody W : Set W) = (unitBody W : Set W) := by
  obtain ⟨h1,h2⟩ := diamondPolar_bounds (V := W) one_pos le_rfl
    (Subset.refl _) (Subset.refl _)
  rw [inv_one] at h1 h2
  exact Subset.antisymm h2 h1

private theorem polar_contact {L : ConvexBody V} (hp : (L : Set V) = diamondPolar (K : Set V))
    (h : IsJohnEllipsoid K (unitBody V) ∨ IsLoewnerEllipsoid K (unitBody V)) :
    HasContactDecomposition L := by
  obtain ⟨m,u,c,hu,hz,hm⟩ := contactNecessary K h
  refine ⟨m,u,c,fun i => ⟨?_,(hu i).2⟩,hz,hm⟩
  have hi : IsContact K (u i) := (hu i).1
  have hk : u i ∈ K := K.isClosed.closure_subset hi.2.1
  apply contact_of_bound hi.1
  · change u i ∈ (L : Set V)
    rw [hp]
    rcases h with h | h
    · exact IsContact.support_of_unit_subset h.1 h.2.2.1 hi
    · apply diamondPolar_antitone h.2.2.1
      rw [polar_ball]
      exact h.2.2.1 hk
  · intro x hx
    exact (show x ∈ diamondPolar (K : Set V) from hp ▸ (show x ∈ (L : Set V) from hx)) _ hk

omit [MeasurableSpace V] [BorelSpace V] in
private theorem dual_equiv (T : V ≃ₗ[ℝ] V) :
    ∃ U : V ≃ₗ[ℝ] V, ∀ S : Set V, diamondPolar (T '' S) = U '' diamondPolar S := by
  let U : V ≃ₗ[ℝ] V :=
    { LinearMap.adjoint T.symm.toLinearMap with
      invFun := LinearMap.adjoint T.toLinearMap
      left_inv := by
        intro x
        apply ext_inner_right ℝ
        intro y
        simp [LinearMap.adjoint_inner_left]
      right_inv := by
        intro x
        apply ext_inner_right ℝ
        intro y
        simp [LinearMap.adjoint_inner_left] }
  exact ⟨U, diamondPolar_image T⟩

private def mappedBody (T : V ≃ₗ[ℝ] V) (A : ConvexBody V) : ConvexBody V :=
  ⟨T '' (A : Set V), A.convex.linear_image T.toLinearMap,
    A.isCompact.image T.continuous_of_finiteDimensional, A.nonempty.image T⟩

private theorem map_extrema (T : V ≃ₗ[ℝ] V) (A : ConvexBody V) (F : Set V) :
    (IsJohnEllipsoid A F ↔ IsJohnEllipsoid (mappedBody T A) (T '' F)) ∧
    (IsLoewnerEllipsoid A F ↔ IsLoewnerEllipsoid (mappedBody T A) (T '' F)) := by
  simpa using affine_transport A (mappedBody T A) 0 T F
    (by simp [mappedBody])

private theorem exchange_aux {L : ConvexBody V} (hl : IsFullBody L)
    (hp : (L : Set V) = diamondPolar (K : Set V))
    (hs : ∀ x ∈ K, -x ∈ K)
    (h : IsJohnEllipsoid K Q ∨ IsLoewnerEllipsoid K Q) :
    (IsJohnEllipsoid K Q → IsLoewnerEllipsoid L (diamondPolar Q)) ∧
    (IsLoewnerEllipsoid K Q → IsJohnEllipsoid L (diamondPolar Q)) := by
  obtain ⟨z,hz⟩ := (show IsEllipsoid Q from h.elim (·.2.1) (·.2.1))
  have he := extremal_center (a := 0) h hz (by simpa using hs)
  subst z
  obtain ⟨T,ht⟩ := hz
  have hb : T.symm '' Q = (unitBody V : Set V) := by
    rw [ht,image_image]
    simp
  obtain ⟨U,hu⟩ := dual_equiv T.symm
  have hq := hu Q
  rw [hb,polar_ball] at hq
  let A := mappedBody T.symm K
  let B := mappedBody U L
  have hd : (B : Set V) = diamondPolar (A : Set V) := by
    change U '' (L : Set V) = diamondPolar (T.symm '' (K : Set V))
    rw [hp,hu]
  have hf : IsFullBody B := by
    refine ⟨hl.1,?_⟩
    let e := U.toContinuousLinearEquiv.toHomeomorph
    change (interior (e '' (L : Set V))).Nonempty
    rw [← e.image_interior]
    exact hl.2.image _
  have hk := map_extrema T.symm K Q
  have hj := map_extrema U L (diamondPolar Q)
  rw [hb] at hk
  rw [← hq] at hj
  constructor
  · intro hx
    have hy : IsJohnEllipsoid A (unitBody V) := hk.1.mp hx
    have hsub : (B : Set V) ⊆ (unitBody V : Set V) := by
      rw [hd]
      exact (diamondPolar_antitone hy.2.2.1).trans (polar_ball V).subset
    exact hj.2.mpr (((john_loewner B hf).2.2.2 hsub).mpr (polar_contact hd (.inl hy)))
  · intro hx
    have hy : IsLoewnerEllipsoid A (unitBody V) := hk.2.mp hx
    have hsub : (unitBody V : Set V) ⊆ (B : Set V) := by
      rw [hd]
      exact (polar_ball V).symm.subset.trans (diamondPolar_antitone hy.2.2.1)
    exact hj.1.mpr (((john_loewner B hf).2.2.1 hsub).mpr (polar_contact hd (.inr hy)))

theorem polar_exchange :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V), IsFullBody K →
    (∀ x ∈ K, -x ∈ K) →
    ∃ L : ConvexBody V, (L : Set V) = diamondPolar (K : Set V) ∧
      ∀ Q : Set V, (IsJohnEllipsoid K Q → IsLoewnerEllipsoid L (diamondPolar Q)) ∧
        (IsLoewnerEllipsoid K Q → IsJohnEllipsoid L (diamondPolar Q)) := by
  intro W _ _ _ _ _ A ha hs
  obtain ⟨x,hx⟩ := ha.2
  have h0 : (0 : W) ∈ interior (A : Set W) := by
    simpa using A.convex.combo_interior_self_mem_interior hx (hs x (interior_subset hx))
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨_,_,hc,hk,hi,_⟩ := diamondPolar_body A.isCompact A.convex h0
  let L : ConvexBody W := ⟨_,hc,hk,0,interior_subset hi⟩
  have hl : IsFullBody L := ⟨ha.1,0,hi⟩
  refine ⟨L,rfl,fun F => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact (exchange_aux hl rfl hs (.inl h)).1 h
  · exact (exchange_aux hl rfl hs (.inr h)).2 h

end A056.Geometry
