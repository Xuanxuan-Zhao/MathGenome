import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BallFlux
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ReducedBorel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VOLUME_PERIMETER
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BallFlux
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_SPHERICAL_FLUX
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace A056
namespace DensityEstimate

lemma growth {n : ℕ} (hn : 0 < n) {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    {g : ℝ → ℝ} (hm : Monotone g) (hac : AbsolutelyContinuousOnInterval g (r/2) r)
    (hp : 0 < g (r/2))
    (hd : ∀ᵐ t : ℝ, t ∈ Icc (r/2) r →
      g t ^ (((n : ℝ) - 1) / n) ≤ K * deriv g t) :
    (1 / (2 * K * n)) ^ n * r ^ n ≤ g r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : r/2 ≤ r := by linarith
  let f : ℝ → ℝ := fun y => y ^ (1 / (n : ℝ))
  have hc : ContDiffOn ℝ 1 f (Icc (g (r/2)) (g r)) :=
    contDiffOn_id.rpow_const_of_ne fun _ hy => (hp.trans_le hy.1).ne'
  obtain ⟨L,hL⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have h := hL.comp_absolutelyContinuousOnInterval (g := g) (a := r/2) (b := r)
    (by rw [uIcc_of_le hle]; exact fun t ht => ⟨hm ht.1, hm ht.2⟩) hac
  have hl : (fun _ : ℝ => 1 / (K * n)) ≤ᵐ[volume.restrict (Icc (r/2) r)] deriv (f ∘ g) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hd,
      ae_restrict_of_ae hac.ae_differentiableAt] with t ht ht' hdiff
    have hgt := hp.trans_le (hm ht.1)
    have he : deriv (f ∘ g) t =
        deriv g t * (1 / (n : ℝ)) * g t ^ (1 / (n : ℝ) - 1) :=
      ((hdiff (by rwa [uIcc_of_le hle])).hasDerivAt.rpow_const (Or.inl hgt.ne')).deriv
    rw [he, show 1 / (n : ℝ) - 1 = -(((n : ℝ) - 1) / n) by field_simp; ring,
      Real.rpow_neg hgt.le]
    have hpow := Real.rpow_pos_of_pos hgt (((n : ℝ) - 1) / n)
    field_simp
    nlinarith [ht' ht]
  have hi := intervalIntegral.integral_mono_ae_restrict hle intervalIntegrable_const
    h.intervalIntegrable_deriv hl
  rw [intervalIntegral.integral_const, smul_eq_mul, h.integral_deriv_eq_sub] at hi
  have hb : 1 / (2 * K * n) * r ≤ f (g r) := by
    rw [show 1 / (2 * K * n) * r = (r-r/2) * (1 / (K*n)) by field_simp; ring]
    exact hi.trans (sub_le_self _ (Real.rpow_nonneg hp.le _))
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hb n).trans_eq ?_
  unfold f
  rw [← Real.rpow_mul_natCast (hp.trans_le (hm hle)).le, one_div,
    inv_mul_cancel₀ hn'.ne', Real.rpow_one]

open BallFlux
variable {n : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n} {x v : E n} {r : ℝ}

lemma finite (h : 1/2 < ⟪v, polarAverage μ ν x r⟫) :
    0 < (μ (Subtype.val ⁻¹' ball x r)).toReal := by
  apply lt_of_le_of_ne ENNReal.toReal_nonneg
  intro he
  simp [polarAverage, ← he] at h
  norm_num at h

lemma slice (ho : IsOpen Ω) (hp : IsOutwardPolar s μ ν) (hv : ‖v‖ = 1)
    (hr : r ∈ radii Ω x) (h : 1/2 < ⟪v, polarAverage μ ν x r⟫)
    (ha : area s x r < ∞) (hall : ∀ X, IsBVTest Ω X → flux s μ ν x r X) :
    (μ (Subtype.val ⁻¹' ball x r)).toReal / 2 ≤ (area s x r).toReal := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open ho hr.2
  rw [cthickening_closedBall hδ.le hr.1.le] at hsub
  let b : ContDiffBump x := ⟨r,δ+r,hr.1,lt_add_of_pos_left _ hδ⟩
  let X : E n → E n := (b : E n → ℝ) • (fun _ => v)
  have hX : IsBVTest Ω X := by
    refine ⟨b.contDiff.smul contDiff_const, b.hasCompactSupport.smul_right,
      (tsupport_smul_subset_left (b : E n → ℝ) (fun _ => v)).trans ?_⟩
    rw [b.tsupport_eq]
    exact hsub
  have hb := finite h
  let B : Set Ω := Subtype.val ⁻¹' ball x r
  have : IsFiniteMeasure (μ.restrict B) :=
    isFiniteMeasure_restrict.mpr (ENNReal.toReal_pos_iff.mp hb).2.ne
  have hi : Integrable ν (μ.restrict B) :=
    (integrable_const (1 : ℝ)).mono' hp.1.restrict.aestronglyMeasurable
      ((ae_restrict_of_ae hp.2.1).mono fun _ hy => hy.le)
  have he : (∫ y in B, ⟪X y.val,ν y⟫ ∂μ) = ⟪v, ∫ y in B, ν y ∂μ⟫ := by
    rw [← integral_inner hi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet B from
      measurableSet_ball.preimage measurable_subtype_coe)] with y hy
    change ⟪b y.val • v,ν y⟫ = _
    rw [b.one_of_mem_closedBall (ball_subset_closedBall (show y.val ∈ ball x r from hy)), one_smul]
  have hz : (∫ y in s ∩ ball x r, divergence X y ∂euclideanVolume n) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mono (Measure.restrict_mono (inter_subset_right (s := s))
      (le_refl (euclideanVolume n))) (ae_restrict_mem (measurableSet_ball (x := x) (ε := r)))] with y hy
    have hh : X =ᶠ[𝓝 y] fun _ => v := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball hy] with z hz
      change b z • v = v
      rw [hz, Pi.one_apply, one_smul]
    simp [divergence, hh.fderiv_eq]
  have hsph := norm_setIntegral_le_of_norm_le_const (C := 1)
    (f := fun y => ⟪X y,r⁻¹ • (y-x)⟫) (μ := H (↑(n-1) : ℝ)) (s := s ∩ sphere x r) ha
    (by
      intro y hy
      refine (norm_inner_le_norm _ _).trans ?_
      change ‖b y • v‖ * _ ≤ _
      rw [b.one_of_mem_closedBall (sphere_subset_closedBall hy.2), one_smul, hv,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr.1), ← dist_eq_norm,
        mem_sphere.mp hy.2, inv_mul_cancel₀ hr.1.ne', one_mul])
  have hf := hall X hX
  unfold flux at hf
  rw [he, hz, zero_sub] at hf
  unfold polarAverage at h
  simp only [real_inner_smul_right, inv_mul_eq_div] at h
  have ht := (lt_div_iff₀ hb).mp h
  rw [hf] at ht
  rw [one_mul] at hsph
  exact (show (μ B).toReal / 2 ≤ _ by
    rw [div_eq_inv_mul, ← one_div]; exact ht.le).trans ((neg_le_abs _).trans hsph)

lemma mass_mono (s : Set (E n)) (x : E n) : Monotone (mass s x) := by
  intro a b hab
  exact measureReal_mono (inter_subset_inter_right s (ball_subset_ball hab))
    (measure_mono (inter_subset_right (s := s)) |>.trans_lt measure_ball_lt_top).ne

def upper (n : ℕ) : ℝ := 2 * 2 ^ n * (euclideanVolume n).real (ball 0 1)

lemma upper_bound (hr : 0 < r)
    (hb : 0 < (μ (Subtype.val ⁻¹' ball x r)).toReal)
    (hi : IntervalIntegrable (fun t => (area s x t).toReal) volume r (2*r))
    (he : mass s x (2*r) - mass s x r = ∫ t in r..2*r, (area s x t).toReal)
    (ha : ∀ᵐ t : ℝ, t ∈ Icc r (2*r) → μ (Subtype.val ⁻¹' ball x t) < ∞ ∧
      (μ (Subtype.val ⁻¹' ball x t)).toReal / 2 ≤ (area s x t).toReal)
    (hn : 0 < n) :
    μ (Subtype.val ⁻¹' ball x r) ≤ ENNReal.ofReal (upper n * r ^ (n-1)) := by
  let m := (μ (Subtype.val ⁻¹' ball x r)).toReal
  have hl : (fun _ : ℝ => m/2) ≤ᵐ[volume.restrict (Icc r (2*r))]
      fun t => (area s x t).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae ha] with t ht hh
    exact (div_le_div_of_nonneg_right (ENNReal.toReal_mono (hh ht).1.ne
      (measure_mono (preimage_mono (ball_subset_ball ht.1)))) (by norm_num)).trans (hh ht).2
  have h := intervalIntegral.integral_mono_ae_restrict (by linarith : r ≤ 2*r)
    intervalIntegrable_const hi hl
  rw [intervalIntegral.integral_const, smul_eq_mul, ← he] at h
  have hvol : mass s x (2*r) ≤ (2*r)^n * (euclideanVolume n).real (ball 0 1) := by
    refine (measureReal_mono (μ := euclideanVolume n) inter_subset_right
      measure_ball_lt_top.ne).trans_eq ?_
    rw [Measure.real, Measure.addHaar_ball_of_pos _ x (by positivity : 0 < 2*r),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  apply (ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp hb).2.ne) ▸
    ENNReal.ofReal_le_ofReal (show m ≤ upper n * r ^ (n-1) from ?_)
  apply le_of_mul_le_mul_right _ hr
  have h0 : 0 ≤ mass s x r := measureReal_nonneg
  rw [mul_assoc (upper n), ← pow_succ, Nat.sub_add_cancel hn]
  unfold upper
  rw [mul_pow] at hvol
  linarith

def Isoperimetric (n : ℕ) (C : ℝ≥0) : Prop :=
  ∀ s : Set (E n), Bornology.IsBounded s → NullMeasurableSet s (euclideanVolume n) →
    perimeter s univ < ∞ →
    euclideanVolume n s ^ (((n : ℝ) - 1) / n) ≤ C * perimeter s univ

lemma differential {C : ℝ≥0} (hC : Isoperimetric n C)
    (hs : HasLocallyFinitePerimeter Ω s)
    (hb : μ (Subtype.val ⁻¹' ball x r) < ∞)
    (ha : area s x r < ∞)
    (hd : HasDerivAt (mass s x) (area s x r).toReal r)
    (hp : perimeter (s ∩ ball x r) univ ≤ μ (Subtype.val ⁻¹' ball x r) + area s x r)
    (hl : (μ (Subtype.val ⁻¹' ball x r)).toReal / 2 ≤ (area s x r).toReal) :
    mass s x r ^ (((n : ℝ) - 1) / n) ≤ (3 * (C : ℝ) + 1) * deriv (mass s x) r := by
  have hf := ENNReal.add_lt_top.mpr ⟨hb,ha⟩
  have he := hC _ (isBounded_ball.subset inter_subset_right)
    (hs.2.1.inter measurableSet_ball.nullMeasurableSet) (hp.trans_lt hf)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.ne)
    (he.trans (mul_le_mul_right hp _))
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, show (C : ℝ≥0∞).toReal = (C : ℝ) by rfl,
    ENNReal.toReal_add hb.ne ha.ne] at h
  rw [hd.deriv]
  refine h.trans ?_
  have h0 := ENNReal.toReal_nonneg (a := area s x r)
  nlinarith [mul_le_mul_of_nonneg_left hl C.coe_nonneg]

def lower (n : ℕ) (C : ℝ≥0) : ℝ := (1 / (2 * (3 * (C : ℝ) + 1) * n)) ^ n

lemma phase (hn : 1 ≤ n) {C : ℝ≥0} (hC : Isoperimetric n C)
    (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) (hx : x ∈ reducedBoundary μ ν) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (lower n C * r ^ n) ≤ euclideanVolume n (s ∩ ball x r) ∧
      μ (Subtype.val ⁻¹' ball x r) ≤ ENNReal.ofReal (upper n * r ^ (n - 1)) := by
  obtain ⟨⟨hx,hxμ⟩,v,ht,hv⟩ := hx
  obtain ⟨d,hd,hdΩ⟩ := Metric.isOpen_iff.mp ho x hx
  have ht' : Tendsto (fun t => ⟪v,polarAverage μ ν x t⟫) (𝓝[>] 0) (𝓝 ⟪v,v⟫) :=
    tendsto_const_nhds.inner ht
  obtain ⟨b,hb,havg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht'.eventually (lt_mem_nhds (show 1/2 < ⟪v,v⟫ by rw [real_inner_self_eq_norm_sq,hv]; norm_num)))
  have hall := (ballFlux hn ho hs hp x hx).2
  have hmass := (mass_calculus hn hs.2.1 x).1
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min b d / 2, half_pos (lt_min hb hd), ?_⟩
  intro r hr
  have hr0 := hr.1
  have hrb := lt_min_iff.mp ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hr.2)
  have hradii (t : ℝ) (ht : t ∈ Icc (r/2) (2*r)) : t ∈ radii Ω x :=
    ⟨(half_pos hr0).trans_le ht.1, (closedBall_subset_ball
      (show t < d by linarith [ht.2,hrb.2])).trans hdΩ⟩
  have hav (t : ℝ) (ht : t ∈ Icc (r/2) (2*r)) : 1/2 < ⟪v,polarAverage μ ν x t⟫ :=
    havg ⟨(hradii t ht).1, by linarith [ht.2,hrb.1]⟩
  constructor
  · have hpos : 0 < mass s x (r/2) := by
      have hr' := hradii (r/2) ⟨le_rfl,by linarith⟩
      exact ENNReal.toReal_pos (Reduced.phase ho hp ⟨x,hx⟩ hxμ _ hr'.1
        (ball_subset_closedBall.trans hr'.2)).ne'
        ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    refine (ENNReal.ofReal_le_iff_le_toReal
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne).mpr ?_
    apply growth hn (K := 3 * (C : ℝ) + 1) (by positivity) hr0
      (mass_mono s x) (hmass _ _).1 hpos
    filter_upwards [hall] with t ht htr
    have hI : t ∈ Icc (r/2) (2*r) := ⟨htr.1,by linarith [htr.2]⟩
    obtain ⟨ha,hd',_,hp',hf⟩ := ht (hradii _ hI)
    exact differential hC hs (ENNReal.toReal_pos_iff.mp (finite (hav _ hI))).2 ha hd' hp'
      (slice ho hp hv (hradii _ hI) (hav _ hI) ha hf)
  · apply upper_bound hr0 (finite (hav r ⟨by linarith, by linarith⟩))
      (hmass r (2*r)).2.1 (hmass r (2*r)).2.2 _ hn
    filter_upwards [hall] with t ht htr
    have hI : t ∈ Icc (r/2) (2*r) := ⟨by linarith [htr.1],htr.2⟩
    obtain ⟨ha,_,_,_,hf⟩ := ht (hradii _ hI)
    exact ⟨(ENNReal.toReal_pos_iff.mp (finite (hav _ hI))).2,
      slice ho hp hv (hradii _ hI) (hav _ hI) ha hf⟩

end DensityEstimate

open DensityEstimate

theorem sphericalFlux : sphericalFluxSpec := by
  intro n hn
  have hn' : 0 < n := by omega
  obtain ⟨C,_,hC⟩ := volumePerimeter n hn
  refine ⟨lower n C, upper n, by unfold lower; positivity, ?_, ?_⟩
  · have h : 0 < (euclideanVolume n).real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    unfold upper
    positivity
  intro Ω s ho hs μ ν hp x hx
  obtain ⟨_,_,_,hc,hpc,_⟩ := reducedBorel ho hs hp
  have hxc : x ∈ reducedBoundary μ (-ν) := by
    obtain ⟨hsupp,v,ht,hv⟩ := hx
    refine ⟨hsupp,-v,?_,by rwa [norm_neg]⟩
    have he : polarAverage μ (-ν) x = fun t => -(polarAverage μ ν x t) := by
      funext t
      simp [polarAverage, integral_neg]
    rw [he]
    exact ht.neg
  filter_upwards [phase hn' hC ho hs hp hx, phase hn' hC ho hc hpc hxc] with r h h'
  exact ⟨h.1,h'.1.trans (measure_mono fun y hy => ⟨hy.2,hy.1.2⟩),h.2⟩

end A056
