import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTProfile
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTProfileConcavity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace A056.Transport.Profile
open SineModel

variable {K N : ℝ} (hK : 0 < K) (hN : 1 < N)
local notation "L" => SineModel.length K N
local notation "c" => Real.sqrt (K / (N-1))
local notation "Z" => (∫ y in Icc 0 L, h K N y ^ (N-1))

include hK hN
private theorem norm_pos : 0 < Z := by
  obtain ⟨hl,hc,hn,hp,_⟩ := model K N hK hN
  have hi : ContinuousOn (fun x => h K N x ^ (N-1)) (Icc 0 L) :=
    hc.rpow_const fun _ _ => Or.inr (sub_nonneg.mpr hN.le)
  have hn' : 0 ≤ᵐ[volume.restrict (Icc 0 L)] (fun x => h K N x ^ (N-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact Real.rpow_nonneg (hn x hx) _
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn' hi.integrableOn_Icc).2
  have hv : 0 < volume (Ioo 0 L) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_zero]
    exact hl
  exact hv.trans_le (measure_mono fun x hx =>
    ⟨(Real.rpow_pos_of_pos (hp x hx) (N-1)).ne', Ioo_subset_Icc_self hx⟩)

omit hK in
theorem w_continuous : Continuous (w K N) := by
  have hc : Continuous (h K N) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact (hc.rpow_const (p := N-1) fun _ => Or.inr (sub_nonneg.mpr hN.le)).div_const Z

theorem w_positive {x : ℝ} (hx : x ∈ Ioo 0 L) : 0 < w K N x :=
  div_pos (Real.rpow_pos_of_pos ((model K N hK hN).2.2.2.1 x hx) _) (norm_pos hK hN)

theorem F_integral {x : ℝ} (hx : x ∈ Icc 0 L) :
    F K N x = ∫ t in (0 : ℝ)..x, w K N t := by
  have hs : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
  have hi : IntegrableOn (w K N) (Icc 0 x) volume := (w_continuous hN).continuousOn.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 x)] w K N := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact div_nonneg (Real.rpow_nonneg ((model K N hK hN).2.2.1 t (hs ht)) _) (norm_pos hK hN).le
  change (((volume.restrict (Icc 0 L)).withDensity
    (fun t => ENNReal.ofReal (w K N t))) (Icc 0 x)).toReal = _
  rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left hs, ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), intervalIntegral.integral_of_le hx.1,
    integral_Icc_eq_integral_Ioc]

omit hK in
private theorem primitive_deriv (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, w K N t) (w K N x) x := by
  have hw := w_continuous (K := K) hN
  exact intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
    hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt

theorem F_deriv {x : ℝ} (hx : x ∈ Ioo 0 L) : HasDerivAt (F K N) (w K N x) x := by
  apply (primitive_deriv hN x).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  exact F_integral hK hN hy

theorem F_ends : F K N 0 = 0 ∧ F K N L = 1 := by
  have hl := (model K N hK hN).1.le
  rw [F_integral hK hN (left_mem_Icc.mpr hl), intervalIntegral.integral_same,
    F_integral hK hN (right_mem_Icc.mpr hl), intervalIntegral.integral_of_le hl,
    ← integral_Icc_eq_integral_Ioc]
  change 0 = (0 : ℝ) ∧ (∫ t in Icc 0 L, h K N t ^ (N-1) / Z) = 1
  rw [integral_div, div_self (norm_pos hK hN).ne']
  exact ⟨rfl,rfl⟩

theorem F_bijection :
    ContinuousOn (F K N) (Icc 0 (SineModel.length K N)) ∧
    StrictMonoOn (F K N) (Icc 0 (SineModel.length K N)) ∧
    BijOn (F K N) (Icc 0 (SineModel.length K N)) (Icc 0 1) ∧
    MapsTo (invF K N) (Icc 0 1) (Icc 0 (SineModel.length K N)) ∧
    InvOn (invF K N) (F K N) (Icc 0 (SineModel.length K N)) (Icc 0 1) := by
  obtain ⟨hz,ho⟩ := F_ends hK hN
  have hl := (model K N hK hN).1.le
  have h0 := left_mem_Icc.mpr hl
  have h1 := right_mem_Icc.mpr hl
  have hc : ContinuousOn (F K N) (Icc 0 L) :=
    (continuous_iff_continuousAt.mpr (fun x => (primitive_deriv (K := K) hN x).continuousAt)).continuousOn.congr
      fun _ hx => F_integral hK hN hx
  have hm : StrictMonoOn (F K N) (Icc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    intro x hx
    rw [(F_deriv hK hN hx).deriv]
    exact w_positive hK hN hx
  have hs : SurjOn (F K N) (Icc 0 L) (Icc 0 1) := by
    have hi := intermediate_value_Icc hl hc
    rw [hz,ho] at hi
    exact hi
  have hi : LeftInvOn (invF K N) (F K N) (Icc 0 L) := by
    intro x hx
    by_cases hz' : F K N x = 0
    · rw [hz', invF_zero]
      exact hm.injOn h0 hx (hz.trans hz'.symm)
    by_cases ho' : F K N x = 1
    · rw [ho', invF_one]
      exact hm.injOn h1 hx (ho.trans ho'.symm)
    change (if F K N x = 0 then 0 else if F K N x = 1 then L else
      sInf {y ∈ Icc 0 L | F K N x ≤ F K N y}) = x
    rw [ite_eq_right hz', ite_eq_right ho']
    apply IsLeast.csInf_eq
    exact ⟨⟨hx, le_rfl⟩, fun y hy => (hm.le_iff_le hx hy.1).mp hy.2⟩
  refine ⟨hc, hm, ⟨?_,hm.injOn,hs⟩, ?_, hi, ?_⟩
  · intro x hx
    exact ⟨hz.symm.trans_le (hm.monotoneOn h0 hx hx.1),
      (hm.monotoneOn hx h1 hx.2).trans_eq ho⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hs hy
    rwa [hi hx]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hs hy
    rw [hi hx]

theorem invF_continuous : ContinuousOn (invF K N) (Icc 0 1) := by
  obtain ⟨hc,_,_,hm,hl,hr⟩ := F_bijection hK hN
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨F K N '' (Icc 0 L ∩ t),
    ((isCompact_Icc.inter_right ht).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy,hy'⟩
    exact ⟨⟨_, ⟨hm hy',hy⟩, hr hy'⟩,hy'⟩
  · rintro ⟨⟨x,⟨hx,hxt⟩,rfl⟩,hy⟩
    exact ⟨show invF K N (F K N x) ∈ t by rwa [hl hx],hy⟩

theorem invF_strict : StrictMonoOn (invF K N) (Icc 0 1) := by
  obtain ⟨_,hm,_,hg,_,hr⟩ := F_bijection hK hN
  intro a ha b hb hab
  apply (hm.lt_iff_lt (hg ha) (hg hb)).mp
  rwa [hr ha, hr hb]

theorem invF_interior {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : invF K N v ∈ Ioo 0 L := by
  have hs := invF_strict hK hN
  have hv' := Ioo_subset_Icc_self hv
  exact ⟨(invF_zero K N).symm.trans_lt (hs (left_mem_Icc.mpr zero_le_one) hv' hv.1),
    (hs hv' (right_mem_Icc.mpr zero_le_one) hv.2).trans_eq (invF_one K N)⟩

private theorem scale_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hK (sub_pos.mpr hN))

private theorem w_reflect (x : ℝ) : w K N (L-x) = w K N x := by
  have he : c * L = Real.pi := mul_div_cancel₀ _ (scale_pos hK hN).ne'
  change Real.sin (c*(L-x)) ^ (N-1) / Z = Real.sin (c*x) ^ (N-1) / Z
  rw [mul_sub, he, Real.sin_pi_sub]

theorem F_reflect {x : ℝ} (hx : x ∈ Icc 0 L) : F K N (L-x) = 1 - F K N x := by
  have hw := w_continuous (K := K) hN
  have ht : L-x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := x) (w K N) L
  simp only [w_reflect hK hN, sub_zero] at he
  apply eq_sub_iff_add_eq.mpr
  rw [F_integral hK hN ht, F_integral hK hN hx, he,
    intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _),
    ← F_integral hK hN (right_mem_Icc.mpr (model K N hK hN).1.le)]
  exact (F_ends hK hN).2

private theorem w_deriv {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (w K N) ((N-1)*c*(Real.cos (c*x) / Real.sin (c*x)) * w K N x) x := by
  have hp : 0 < Real.sin (c*x) := (model K N hK hN).2.2.2.1 x hx
  have hd : HasDerivAt (fun y : ℝ => c*y) c x := by
    simpa using (hasDerivAt_id' x).const_mul c
  have hd' := (hd.sin.rpow_const (p := N-1) (Or.inl hp.ne')).div_const Z
  change HasDerivAt _ (_ * (Real.sin (c*x) ^ (N-1) / Z)) _
  convert hd' using 1
  · rfl
  rw [Real.rpow_sub_one hp.ne' (N-1)]
  ring

theorem J_regular :
    ContinuousOn (J K N) (Icc 0 1) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, J K N (1-v) = J K N v) ∧
    (∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (J K N) ((N-1)*c*(Real.cos (c*invF K N v) / Real.sin (c*invF K N v))) v) := by
  obtain ⟨_,_,_,hg,hl,hr⟩ := F_bijection hK hN
  have hi := invF_continuous hK hN
  refine ⟨(w_continuous hN).comp_continuousOn hi, ?_, ?_⟩
  · intro v hv
    have hx := hg hv
    have ht : L-invF K N v ∈ Icc 0 L :=
      ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    have he := hl ht
    rw [F_reflect hK hN hx, hr hv] at he
    change w K N (invF K N (1-v)) = w K N (invF K N v)
    rw [he, w_reflect hK hN]
  · intro v hv
    have hx := invF_interior hK hN hv
    have hn := (w_positive hK hN hx).ne'
    have hm := Icc_mem_nhds hv.1 hv.2
    have hd := HasDerivAt.of_local_left_inverse
      (hi.continuousAt hm) (F_deriv hK hN hx) hn (eventually_of_mem hm fun _ hy => hr hy)
    have hj := (w_deriv hK hN hx).comp v hd
    rw [mul_assoc, mul_inv_cancel₀ hn, mul_one] at hj
    exact hj

private theorem cot_decreasing {x y : ℝ} (hx : x ∈ Ioo 0 L) (hy : y ∈ Ioo 0 L)
    (hxy : x ≤ y) : Real.cos (c*y) / Real.sin (c*y) ≤ Real.cos (c*x) / Real.sin (c*x) := by
  have hp := (model K N hK hN).2.2.2.1
  apply (div_le_div_iff₀ (show 0 < Real.sin (c*y) from hp y hy)
    (show 0 < Real.sin (c*x) from hp x hx)).mpr
  have ht : y-x ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr hxy, (sub_le_self _ hx.1.le).trans hy.2.le⟩
  have hn : 0 ≤ Real.sin (c*(y-x)) := (model K N hK hN).2.2.1 _ ht
  rw [mul_sub, Real.sin_sub, sub_nonneg, mul_comm (Real.sin (c*y))] at hn
  exact hn

theorem J_concave :
    ConcaveOn ℝ (Icc 0 1) (J K N) ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 → J K N (a+b) ≤ J K N a + J K N b := by
  obtain ⟨hc,_,hd⟩ := J_regular hK hN
  have hj : ConcaveOn ℝ (Icc 0 1) (J K N) := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro a ha b hb hab
      rw [(hd a ha).deriv, (hd b hb).deriv]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hN.le) (scale_pos hK hN).le)
      exact cot_decreasing hK hN (invF_interior hK hN ha) (invF_interior hK hN hb)
        ((invF_strict hK hN).monotoneOn (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab)
  refine ⟨hj, ?_⟩
  intro a b ha hb hab
  have hz := (J_endpoints K N hK hN).1
  have hs := add_nonneg ha hb
  rcases hs.eq_or_lt with he | hp
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb', hz]
  have ht : a+b ∈ Icc (0 : ℝ) 1 := ⟨hs,hab⟩
  have hu := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hl := div_nonneg ha hs
  have hr := div_nonneg hb hs
  have hw : a/(a+b) + b/(a+b) = 1 := by rw [← add_div, div_self hp.ne']
  have h₁ := hj.2 ht hu hl hr hw
  have h₂ := hj.2 hu ht hl hr hw
  simp only [smul_eq_mul, hz, mul_zero, add_zero, zero_add, div_mul_cancel₀ _ hp.ne'] at h₁ h₂
  have hsum := add_le_add h₁ h₂
  rwa [← add_mul, hw, one_mul] at hsum

end A056.Transport.Profile
