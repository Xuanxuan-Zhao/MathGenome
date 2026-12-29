import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C06_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GEvenSimple
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSimpleParity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_06

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry.C06_02
open GCylinders GSteiner
variable {n : ℕ}

private theorem rankE (n : ℕ) : Module.finrank ℝ (E n) = n := by simp

private theorem transport {m : ℕ} (e : E n →ₗᵢ[ℝ] E m) (b : E m)
    {K : Set (E n)} (hk : IsCompact K) (hc : Convex ℝ K) (j : ℕ) :
    intrinsicVolumeSet j ((fun x => e x + b) '' K) = intrinsicVolumeSet j K := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · simp [intrinsicVolumeSet_empty]
  let A : ConvexBody (E n) := ⟨K,hc,hk,h⟩
  let B : ConvexBody (E m) :=
    ⟨(fun x => e x + b) '' K, by
      simpa only [image_image, add_comm b] using! (hc.linear_image e.toLinearMap).translate b,
      hk.image (e.continuous.add continuous_const), h.image _⟩
  exact (intrinsicVolumeSet_coe j B).trans
    ((C04_06.intrinsicVolume_embedding e b A B rfl j).trans (intrinsicVolumeSet_coe j A).symm)

private theorem lower (K : Set (E n)) (hk : IsCompact K) (hc : Convex ℝ K) (j : ℕ) :
    intrinsicVolumeSet j (slab 0 K) = intrinsicVolumeSet j K := by
  let e : E n →ₗᵢ[ℝ] E (n+1) :=
    { toLinearMap := (splitE n).symm.toLinearMap.comp (LinearMap.inr ℝ ℝ (E n))
      norm_map' := by
        intro x
        change ‖(splitE n).symm (0,x)‖ = ‖x‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), split_norm]
        simp }
  have he : slab 0 K = (fun x => e x + 0) '' K := by
    rw [slab_eq, Icc_self]
    simp only [add_zero]
    ext y
    constructor
    · rintro ⟨⟨r,x⟩,⟨hr,hx⟩,rfl⟩
      change r = 0 at hr
      subst r
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(0,x),⟨rfl,hx⟩,rfl⟩
  rw [he, transport e 0 hk hc]

private theorem restrictVal {φ : Set (E (n+1)) → ℝ} (hv : IsContinuousInvariantValuation φ) :
    IsContinuousInvariantValuation (fun K : Set (E n) => φ (slab 0 K)) := by
  refine ⟨slab_val hv.1 0, hv.2.1.comp (body_cont le_rfl), ?_, fun K hk hc g =>
    slab_orth hv hk hc 0 g.val⟩
  intro K hk hc a
  let b := (splitE n).symm (0,a)
  have e : slab 0 ((fun x => a + x) '' K) = (fun x => b + x) '' slab 0 K := by
    ext x
    obtain ⟨y,rfl⟩ := (Equiv.addLeft b).surjective x
    change b + y ∈ _ ↔ b + y ∈ _
    rw [(add_right_injective b).mem_set_image, mem_slab, mem_slab]
    simp [b]
  exact (congrArg φ e).trans (hv.2.2.1 _ (sc hk 0) (sv hc 0) b)

private theorem simple {φ : Set (E (n+1)) → ℝ} (hv : IsContinuousInvariantValuation φ)
    (hz : ∀ K : Set (E n), IsCompact K → Convex ℝ K → φ (slab 0 K) = 0) :
    IsSimpleValuation φ := by
  refine ⟨hv.1,?_⟩
  intro K hk hc hd
  rcases K.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact hv.1.1
  let U := (affineSpan ℝ K).direction
  have hu : U ≠ ⊤ := by
    intro h
    change Module.finrank ℝ U < n+1 at hd
    rw [h, finrank_top, rankE] at hd
    exact lt_irrefl _ hd
  obtain ⟨v,hv',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Uᗮ ≠ ⊥ from mt Submodule.orthogonal_eq_bot_iff.mp hu)
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by simp [e,norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hp (x) (hx : x ∈ K) : ⟪e,x⟫ = ⟪e,a⟫ := by
    have hs : x - a ∈ U := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K ha)
    have ho := (U.mem_orthogonal e).mp (Uᗮ.smul_mem ‖v‖⁻¹ hv') _ hs
    rw [real_inner_comm,inner_sub_right] at ho
    exact sub_eq_zero.mp ho
  obtain ⟨g,B,hb,cb,eq⟩ := cylinder_coordinates he (le_refl (0 : ℝ)) hk hc hp
  simp only [zero_smul, segment_same, Set.singleton_zero, add_zero] at eq
  rw [eq, frame hv hb cb, hz B hb cb]

private theorem remainder {φ : Set (E (n+1)) → ℝ} (hv : IsContinuousInvariantValuation φ)
    (a : Fin (n+1) → ℝ) :
    IsContinuousInvariantValuation (fun K => φ K - ∑ i, a i * intrinsicVolumeSet i.val K) := by
  refine ⟨⟨by simp [hv.1.1,intrinsicVolumeSet_empty],?_⟩,?_,?_,?_⟩
  · intro K L hk ck hl cl hu
    dsimp only
    rw [sub_add_sub_comm, sub_add_sub_comm, hv.1.2 K L hk ck hl cl hu,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← mul_add, GValuationLaw.intrinsicVolumeSet_valuation
      (show i.val ≤ Module.finrank ℝ (E (n+1)) by rw [rankE]; exact i.isLt.le) K L hk ck hl cl hu]
  · unfold IsHausdorffContinuous
    simp only [intrinsicVolumeSet_coe]
    exact Continuous.sub hv.2.1 (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_intrinsicVolume (rankE _) i.isLt.le))
  · intro K hk hc b
    dsimp only
    rw [hv.2.2.1 K hk hc b]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ?_
    simp only [add_comm b]
    exact transport (LinearIsometryEquiv.refl ℝ _).toLinearIsometry b hk hc i.val
  · intro K hk hc g
    dsimp only
    rw [hv.2.2.2 K hk hc g]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ?_
    simpa only [add_zero, LinearIsometryEquiv.coe_toLinearIsometry] using
      transport g.val.toLinearIsometry 0 hk hc i.val

private theorem topVol {K : Set (E n)} (hk : IsCompact K) (hc : Convex ℝ K) :
    intrinsicVolumeSet n K = (volume K).toReal := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · simp [intrinsicVolumeSet_empty]
  let A : ConvexBody (E n) := ⟨K,hc,hk,h⟩
  exact (intrinsicVolumeSet_coe n A).trans (intrinsicVolume_top (rankE n) A)

private theorem above {K : Set (E n)} (hk : IsCompact K) (hc : Convex ℝ K) :
    intrinsicVolumeSet (n+1) K = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · exact intrinsicVolumeSet_empty _
  let A : ConvexBody (E n) := ⟨K,hc,hk,h⟩
  refine (intrinsicVolumeSet_coe _ A).trans (C04_06.intrinsicVolume_above_dim A _ ?_)
  exact Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq (rankE n))

private theorem splitSum (a : Fin (n+1+1) → ℝ) {K : Set (E (n+1))}
    (hk : IsCompact K) (hc : Convex ℝ K) :
    ∑ i, a i * intrinsicVolumeSet i.val K =
      (∑ i : Fin (n+1), a i.castSucc * intrinsicVolumeSet i.val K) +
        a (Fin.last _) * (volume K).toReal := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, topVol hk hc]

private theorem atSlab (a : Fin (n+1+1) → ℝ) {K : Set (E n)}
    (hk : IsCompact K) (hc : Convex ℝ K) :
    ∑ i, a i * intrinsicVolumeSet i.val (slab 0 K) =
      ∑ i : Fin (n+1), a i.castSucc * intrinsicVolumeSet i.val K := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lower K hk hc, above hk hc, mul_zero, add_zero]

theorem hadwiger : C06_02Spec.hadwiger := by
  intro n
  induction n with
  | zero =>
    intro φ hv
    have h (K : Set (E 0)) (hk : IsCompact K) (hc : Convex ℝ K) :
        φ K = ∑ i : Fin 1, φ univ * intrinsicVolumeSet i.val K := by
      rcases K.eq_empty_or_nonempty with rfl | hn
      · simp [hv.1.1,intrinsicVolumeSet_empty]
      let A : ConvexBody (E 0) := ⟨K,hc,hk,hn⟩
      have h0 : intrinsicVolumeSet 0 K = 1 :=
        (intrinsicVolumeSet_coe _ A).trans (intrinsicVolume_zero A)
      have he : K = univ := eq_univ_of_forall fun x =>
        hn.choose_spec |> fun hx => (Subsingleton.elim hn.choose x) ▸ hx
      simp [h0]
      all_goals rw [he]
    refine ⟨fun _ => φ univ,h,?_⟩
    intro b hb
    have eq := hb (cube 0) (box_compact _) (box_convex _)
    rw [h (cube 0) (box_compact _) (box_convex _)] at eq
    funext i
    fin_cases i
    simpa [topVol (show IsCompact (cube 0) from box_compact _) (box_convex _),cube_volume]
      using eq.symm
  | succ n ih =>
    intro φ hv
    obtain ⟨a,ha,ua⟩ := ih (restrictVal hv)
    let ψ := fun K : Set (E (n+1)) => φ K - ∑ i, a i * intrinsicVolumeSet i.val K
    have hv' : IsContinuousInvariantValuation ψ := remainder hv a
    have hs : IsSimpleValuation ψ := by
      apply simple hv'
      intro K hk hc
      simp only [ψ,lower K hk hc,sub_eq_zero]
      exact ha K hk hc
    obtain ⟨c,hc⟩ := GEvenSimple.classify (n+1) (by omega) ψ hv' hs
      (GSimpleParity.even (by omega) hv' hs)
    let d : Fin (n+1+1) → ℝ := Fin.snoc a c
    have hd (K : Set (E (n+1))) (hk : IsCompact K) (ck : Convex ℝ K) :
        φ K = ∑ i, d i * intrinsicVolumeSet i.val K := by
      rw [splitSum d hk ck]
      simp only [d,Fin.snoc_castSucc,Fin.snoc_last]
      exact (sub_eq_iff_eq_add'.mp (hc K hk ck))
    refine ⟨d,hd,?_⟩
    intro b hb
    have ub : (fun i : Fin (n+1) => b i.castSucc) = a := by
      apply ua
      intro K hk ck
      exact (hb _ (sc hk 0) (sv ck 0)).trans (atSlab b hk ck)
    have eq := (hb (cube (n+1)) (box_compact _) (box_convex _)).symm.trans
      (hd _ (box_compact _) (box_convex _))
    rw [splitSum (K := cube (n+1)) b (box_compact _) (box_convex _),splitSum (K := cube (n+1)) d (box_compact _) (box_convex _),
      cube_volume] at eq
    simp only [d,Fin.snoc_castSucc,Fin.snoc_last,← ub,ENNReal.toReal_one,mul_one,
      add_right_inj] at eq
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [d] using eq
    · simp [d,← ub]

private theorem dilate {K : Set (E n)} (hk : IsCompact K) (hc : Convex ℝ K)
    (i : Fin (n+1)) :
    intrinsicVolumeSet i.val ((2 : ℝ) • K) =
      2 ^ i.val * intrinsicVolumeSet i.val K := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · simp [intrinsicVolumeSet_empty]
  let A : ConvexBody (E n) := ⟨K,hc,hk,h⟩
  change intrinsicVolumeSet i.val (((2 : ℝ) • A : ConvexBody (E n)) : Set (E n)) =
    _ * intrinsicVolumeSet i.val (A : Set (E n))
  rw [intrinsicVolumeSet_coe, intrinsicVolumeSet_coe,
    intrinsicVolume_smul (rankE n) (Nat.le_of_lt_succ i.isLt) A 2 (by norm_num)]

theorem homogeneous : C06_02Spec.homogeneous := by
  intro n φ hv j hj hh
  obtain ⟨a,ha,ua⟩ := hadwiger hv
  have eq : (fun i : Fin (n+1) => a i * 2 ^ i.val / 2 ^ j) = a := by
    apply ua
    intro K hk hc
    have ht := ha ((2 : ℝ) • K) (hk.smul 2) (hc.smul 2)
    rw [hh K hk hc 2 (by norm_num)] at ht
    apply mul_left_cancel₀ (show (2 : ℝ)^j ≠ 0 by positivity)
    rw [ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dilate hk hc i]
    field_simp
  let k : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  refine ⟨a k,?_⟩
  intro K hk hc
  rw [ha K hk hc, Finset.sum_eq_single k]
  · intro i _ hi
    have he := congrFun eq i
    have hx := (div_eq_iff (show (2 : ℝ)^j ≠ 0 by positivity)).mp he
    have hz : a i = 0 := by
      by_contra h
      exact hi (Fin.ext (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
        (by norm_num) (mul_left_cancel₀ h hx)))
    rw [hz,zero_mul]
  · simp

end A056.Geometry.C06_02
