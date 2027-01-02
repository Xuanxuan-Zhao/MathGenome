import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CutoffEntropy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DefectTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A06

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace IndexGeometry.GEO12.CutoffEntropy
open PointedKernel _root_.IndexGeometry.GEO12.Geometry RicciFlow DefectTransport ChartEntropy Gaussian
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} [ConnectedSpace M] {s : Slice M} {φ : ℝ → ℝ} {B : ℝ}
set_option maxHeartbeats 1000000

lemma weight_cont (hp : DistanceCutoff.Profile φ B) (g : RiemannianMetric M) (q : M) (L : ℝ) :
    Continuous (weight g q φ L) := by
  have cd : Continuous (distReal g q) := continuous_iff_continuousAt.mpr fun _ =>
    (ENNReal.continuousAt_toReal (fin g q _)).comp (LengthBridge.continuous g q).continuousAt
  exact hp.smooth.continuous.comp (cd.div_const L)

lemma weight_int (hp : DistanceCutoff.Profile φ B) (h : Normalized s.V s.u) (L : ℝ) :
    Integrable (fun x => weight s.g s.q φ L x * s.u x) s.V.measure.μ := by
  have hi : Integrable s.u s.V.measure.μ := .of_integral_ne_zero (by rw [h.2.2]; norm_num)
  apply hi.bdd_mul (weight_cont hp s.g s.q L).aestronglyMeasurable (c := 1)
  exact Eventually.of_forall fun x => by
    unfold weight
    rw [Real.norm_of_nonneg (hp.range _).1]
    exact (hp.range _).2

lemma mass_bounds (hp : DistanceCutoff.Profile φ B) (hs : s.Data φ B) :
    0 < s.mass φ (1/10) ∧ s.mass φ (1/10) ≤ 1 := by
  have hu := hs.1
  have hi : Integrable s.u s.V.measure.μ := .of_integral_ne_zero (by rw [hu.2.2]; norm_num)
  refine ⟨(Real.exp_pos _).trans_le (hs.2.2.2.2.2.2.2.2.2.2.2 _ (.inl rfl)), ?_⟩
  exact (integral_mono (weight_int hp hu _) hi fun x =>
    mul_le_of_le_one_left (hu.2.1 x).le (hp.range _).2).trans_eq hu.2.2

lemma entropy_error (hp : DistanceCutoff.Profile φ B) (hs : s.Data φ B) :
    let h := weight s.g s.q φ (1/10)
    let E := ∫ x, h x * s.u x * Real.log (h x) ∂s.V.measure.μ;
    -(4*B/(1/10)^2*s.H) ≤ E ∧ E ≤ 0 := by
  intro h E
  let k := weight s.g s.q φ (1/20)
  have hu := hs.1
  have hi : Integrable s.u s.V.measure.μ := .of_integral_ne_zero (by rw [hu.2.2]; norm_num)
  have hn (x : M) : h x * s.u x * Real.log (h x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp.range _).1 (hu.2.1 x).le)
      (Real.log_nonpos (hp.range _).1 (hp.range _).2)
  refine ⟨neg_le.mp ?_, integral_nonpos hn⟩
  unfold E
  rw [← integral_neg]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => neg_nonneg.mpr (hn x))
    (hi.sub (weight_int hp hu (1/20))) (Eventually.of_forall ?_)).trans ?_
  · intro x
    change -(h x * s.u x * Real.log (h x)) ≤ s.u x - k x * s.u x
    have hk : k x ≤ h x := hp.decreasing (by
      have hh := ENNReal.toReal_nonneg (a := distance s.g s.q x)
      unfold distReal
      linarith)
    have hl : k x - 1 ≤ h x * Real.log (h x) := by
      rcases (show 0 ≤ h x from (hp.range _).1).eq_or_lt with he|he
      · rw [← he,zero_mul]; linarith
      have t := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos he) he.le
      rw [mul_sub,mul_one,mul_inv_cancel₀ he.ne'] at t
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hl (hu.2.1 x).le]
  · simp only [Pi.sub_apply]
    rw [integral_sub hi (weight_int hp hu (1/20)),hu.2.2]
    have hl := hs.2.2.2.2.2.2.2.2.2.2.2 (1/20) (.inr rfl)
    have t := (Real.add_one_le_exp _).trans hl
    unfold Slice.mass at t
    norm_num [div_eq_mul_inv] at t ⊢
    nlinarith [mul_le_mul_of_nonneg_left hs.2.2.1 hp.pos.le]

open PointedKernel.RampCalculus TensorCalculus Transport.Native
open DistanceCutoff hiding Space

lemma slope_bound (hc : Closed M) (hp : Profile φ B) (g : RiemannianMetric M)
    (q x : M) {L : ℝ} (hL : 0 < L)
    (hd : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (weight g q φ L) x)
    (v : Tangent M x) :
    d (weight g q φ L) x v ≤
      deriv (scaled φ L) (distReal g q x) * (-Real.sqrt (g.g x v v)) := by
  let f := weight g q φ L
  let r := distReal g q x
  obtain ⟨c,h0,hc'⟩ := straight hc.2 x v
  have hcm := hc'.self_of_nhds.1.mdifferentiableAt one_ne_zero
  have hfm : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f (c 0) := by rw [h0]; exact hd
  have hdf : HasDerivAt (f ∘ c) (d f x v) 0 := by
    have t := mfderiv_comp_apply 0 hfm hcm (1:ℝ)
    rw [hc'.self_of_nhds.2, mfderiv_eq_fderiv] at t
    change deriv (f ∘ c) 0 = d f (c 0) (extend x v (c 0)) at t
    rw [h0,extend_self] at t
    rw [← t]
    exact (mdifferentiableAt_iff_differentiableAt.mp (hfm.comp _ hcm)).hasDerivAt
  apply ge_of_tendsto (f := fun D : ℝ => deriv (scaled φ L) r * (-D))
    (continuousAt_const.mul continuousAt_id.neg |>.continuousWithinAt (s := Ioi (Real.sqrt (g.g x v v))))
  filter_upwards [self_mem_nhdsWithin] with D hD
  change Real.sqrt (g.g x v v) < D at hD
  have hz : HasDerivAt (fun t => r - D*t) (-D) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul D).const_sub r
  have hF := ((hp.scaled_smooth L).differentiable (by simp) (r - D*0)).hasDerivAt.comp 0 hz
  simp only [mul_zero,sub_zero] at hF
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hdf).2
    (hasDerivAt_iff_tendsto_slope_left_right.mp hF).2
  filter_upwards [straight_bound g v h0 hc' hD,self_mem_nhdsWithin] with t ht ht0
  change 0 < t at ht0
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (mul_nonneg ((Real.sqrt_nonneg _).trans hD.le) ht0.le)] at H
  have tr := (complete hc g).triangle q (c t) x
  rw [(complete hc g).comm (c t) x] at tr
  have hle : r - D*t ≤ distReal g q (c t) := by
    change distReal g x (c t) ≤ D*t at H
    unfold r
    linarith
  simp only [slope_def_field,Function.comp_apply,h0,sub_zero,mul_zero]
  exact div_le_div_of_nonneg_right (sub_le_sub
    (hp.decreasing (div_le_div_of_nonneg_right hle hL.le)) le_rfl) ht0.le


lemma gradient_bound (hc : Closed M) (hp : Profile φ B) (g : RiemannianMetric M)
    (q x : M) {L : ℝ} (hL : 0 < L) :
    gradSq g (weight g q φ L) x ≤ B/L^2 * weight g q φ L x := by
  let h := weight g q φ L
  let a := gradSq g h x
  let b := deriv (scaled φ L) (distReal g q x)
  have ha : 0 ≤ a := quadratic_nonneg _ _ _
  suffices a ≤ b^2 from this.trans (hp.scaled_slope L _)
  by_cases hd : MDifferentiableAt M.model 𝓘(ℝ, ℝ) h x
  · have t := slope_bound hc hp g q x hL hd (Geometry.gradient g h x)
    rw [← RampCalculus.pairing g] at t
    change a ≤ b * (-Real.sqrt a) at t
    nlinarith [sq_nonneg (b + Real.sqrt a),Real.sq_sqrt ha]
  · have hz : Geometry.gradient g h x = 0 := by
      simp [Geometry.gradient,sharp,d,mfderiv_zero_of_not_mdifferentiableAt hd]
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      change (_ * (0 : ℝ)) • _ = _
      rw [mul_zero,zero_smul]
    unfold a gradSq
    rw [hz,map_zero]
    exact sq_nonneg _

lemma kinetic_error (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B)
    {L : ℝ} (hL : 0 < L) :
    let h := weight s.g s.q φ L
    let A := s.b * ∫ x in {x | 0 < h x}, gradSq s.g h x / h x * s.u x ∂s.V.measure.μ
    0 ≤ A ∧ A ≤ B/L^2*s.b := by
  intro h A
  have hu := hs.1
  have hi : Integrable s.u s.V.measure.μ := .of_integral_ne_zero (by rw [hu.2.2]; norm_num)
  have hn (x : M) : 0 ≤ gradSq s.g h x / h x * s.u x :=
    mul_nonneg (div_nonneg (quadratic_nonneg _ _ _) (hp.range _).1) (hu.2.1 x).le
  have hb := hs.2.1.le
  have hB := div_nonneg hp.pos.le (sq_nonneg L)
  refine ⟨mul_nonneg hb (integral_nonneg hn), ?_⟩
  unfold A
  rw [mul_comm (B/L^2)]
  apply mul_le_mul_of_nonneg_left _ hb
  refine (integral_mono_of_nonneg (Eventually.of_forall hn)
    (hi.const_mul (B/L^2)).integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
      (weight_cont hp s.g s.q L)).measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mpr
      (gradient_bound hc hp s.g s.q x hL)) (hu.2.1 x).le
  · refine (setIntegral_le_integral (hi.const_mul _) (Eventually.of_forall fun x =>
      mul_nonneg hB (hu.2.1 x).le)).trans ?_
    rw [integral_const_mul,hu.2.2,mul_one]

open scoped ENNReal
local instance euclidENorm {n : ℕ} (x : Space n) : ENorm (TangentSpace 𝓘(ℝ, Space n) x) := inferInstanceAs (ENorm (Space n))
lemma inverse_bound (hs : s.Data φ B) (he : s.η ≤ 1/2) {x : M} (hx : x ∈ s.e.target)
    (v : Tangent M x) :
    ‖mfderiv M.model 𝓘(ℝ, Space M.dim) s.e.symm x v‖ₑ ≤
      2 * ENNReal.ofReal (Real.sqrt (s.g.g x v v)) := by
  obtain ⟨_,_,_,_,_,hsr,hf,hi,_,_,hg,_⟩ := hs
  let y := s.e.symm x
  have hy : y ∈ s.e.source := s.e.map_target hx
  have h1 := (hf.contMDiffAt (s.e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 := (hi.contMDiffAt (s.e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply x h1 h2 v
  have heq : s.e ∘ s.e.symm =ᶠ[𝓝 x] id := by
    filter_upwards [s.e.open_target.mem_nhds hx] with z hz using s.e.right_inv hz
  erw [heq.mfderiv_eq,mfderiv_id] at hc
  let w : Space M.dim := mfderiv M.model 𝓘(ℝ, Space M.dim) s.e.symm x v
  obtain ⟨hg1,hg2,_⟩ := hg y (hsr ▸ hy)
  have eq := hg1 w w
  dsimp only at eq
  change v = mfderiv 𝓘(ℝ, Space M.dim) M.model s.e y w at hc
  rw [← hc, show s.e y = x from s.e.right_inv hx] at eq
  have h := real_inner_le_norm ((ContinuousLinearMap.id ℝ (Space M.dim) - s.G y) w) w
  have h' := (ContinuousLinearMap.id ℝ (Space M.dim) - s.G y).le_opNorm w
  rw [norm_sub_rev] at h'
  have h'' := h.trans (mul_le_mul_of_nonneg_right (h'.trans
    (mul_le_mul_of_nonneg_right (hg2.trans he) (norm_nonneg _))) (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,inner_sub_left,
    real_inner_self_eq_norm_sq,eq] at h''
  change ‖w‖ₑ ≤ _
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (q := 2 * Real.sqrt (s.g.g x v v)) ?_).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat])
  nlinarith [Real.sq_sqrt (quadratic_nonneg s.g x v),Real.sqrt_nonneg (s.g.g x v v),
    norm_nonneg w]


open _root_.Manifold
lemma chart_ball (hs : s.Data φ B) (he : s.η ≤ 1/2) {x : M}
    (hd : distReal s.g (s.e 0) x ≤ 3/10) :
    x ∈ s.e '' Metric.closedBall 0 (3/4) := by
  letI := LengthBridge.fiberNorm s.g
  letI := LengthBridge.fiberSMul s.g
  have hdist : distance s.g (s.e 0) x < ENNReal.ofReal (1/3) := by
    rw [← ENNReal.ofReal_toReal (fin s.g (s.e 0) x)]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
      (hd.trans_lt (by norm_num))
  rw [LengthBridge.distance_eq] at hdist
  obtain ⟨c,h0,h1,hc,hlen,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hdist zero_lt_one
  let K := Metric.closedBall (0 : Space M.dim) (3/4)
  have hK : K ⊆ s.e.source := by
    rw [hs.2.2.2.2.2.1]
    exact Metric.closedBall_subset_ball (by norm_num)
  have h0K : (0 : Space M.dim) ∈ K := Metric.mem_closedBall_self (by norm_num)
  have hclosed := ((isCompact_closedBall _ _).image_of_continuousOn
    (s.e.continuousOn.mono hK)).isClosed
  let A := c ⁻¹' (s.e '' K)
  have hA : IsClosed (A ∩ Icc 0 1) := (hclosed.preimage hc.continuous).inter isClosed_Icc
  have hz : 0 ∈ A := ⟨0,h0K,h0.symm⟩
  suffices Icc 0 1 ⊆ A by
    rw [← h1]
    exact this ⟨zero_le_one,le_rfl⟩
  apply hA.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hz
  rintro t ⟨ht,ht1⟩ htA
  have hct (a) (ha : a ∈ Icc 0 t) : c a ∈ s.e.target := by
    obtain ⟨z,hz,heq⟩ := htA ha
    exact heq ▸ s.e.map_source (hK hz)
  let f := s.e.symm ∘ c
  have hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space M.dim) 1 f (Icc 0 t) :=
    (hs.2.2.2.2.2.2.2.1.of_le (by simp)).comp hc.contMDiffOn hct
  have hb : ‖f t - f 0‖ₑ < ENNReal.ofReal (3/4) := by
    rcases ht.eq_or_lt with rfl|ht'
    · simp
    calc
      _ ≤ ∫⁻ a in Icc 0 t, ‖derivWithin f (Icc 0 t) a‖ₑ :=
        enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
          (contMDiffOn_iff_contDiffOn.mp hf) ht
      _ = ∫⁻ a in Icc 0 t, ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space M.dim) f (Icc 0 t) a 1‖ₑ := by
        simp_rw [← fderivWithin_derivWithin,mfderivWithin_eq_fderivWithin]
        rfl
      _ ≤ ∫⁻ a in Icc 0 t, 2 * ‖mfderivWithin 𝓘(ℝ, ℝ) M.model c (Icc 0 t) a 1‖ₑ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro a ha
        have hdiff := (hs.2.2.2.2.2.2.2.1.contMDiffAt
          (s.e.open_target.mem_nhds (hct a ha))).mdifferentiableAt (by simp)
        have huni : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 t) a :=
          uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc ht' a ha)
        unfold f
        rw [mfderiv_comp_mfderivWithin _ hdiff
          ((hc.mdifferentiable one_ne_zero).mdifferentiableOn a ha) huni]
        exact inverse_bound hs he (hct a ha) _
      _ = 2 * pathELength M.model c 0 t := by
        rw [lintegral_const_mul' _ _ (by norm_num),pathELength_eq_lintegral_mfderivWithin_Icc]
      _ ≤ 2 * ENNReal.ofReal (1/3) :=
        mul_le_mul_of_nonneg_left ((pathELength_mono le_rfl ht1.le).trans hlen.le) (by positivity)
      _ < _ := by
        rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hf0 : f 0 = 0 := by simp only [f,Function.comp_apply,h0,s.e.left_inv (hK h0K)]
  rw [hf0,sub_zero,← ofReal_norm] at hb
  have hmem : f t ∈ Metric.ball 0 (3/4) := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hb
  have ho := s.e.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hK)
  have hh : c t ∈ s.e '' Metric.ball 0 (3/4) :=
    ⟨f t,hmem,s.e.right_inv (hct t (right_mem_Icc.mpr ht))⟩
  exact hc.continuous.continuousWithinAt
    (mem_of_superset (ho.mem_nhds hh) (image_mono Metric.ball_subset_closedBall))

lemma support_bound (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B)
    (he : s.η ≤ 1/2) :
    tsupport (weight s.g s.q φ (1/10)) ⊆ s.e '' Metric.closedBall 0 (3/4) := by
  have cd : Continuous (distReal s.g s.q) := continuous_iff_continuousAt.mpr fun _ =>
    (ENNReal.continuousAt_toReal (fin s.g s.q _)).comp (LengthBridge.continuous s.g s.q).continuousAt
  have hsub : tsupport (weight s.g s.q φ (1/10)) ⊆ {x | distReal s.g s.q x ≤ 1/5} := by
    apply closure_minimal _ (isClosed_le cd continuous_const)
    intro x hx
    change distReal s.g s.q x ≤ 1/5
    by_contra! h
    exact hx (hp.vanishes _ (by linarith))
  intro x hx
  apply chart_ball hs he
  exact ((complete hc s.g).triangle (s.e 0) s.q x).trans
    ((add_le_add hs.2.2.2.2.2.2.2.2.1 (hsub hx)).trans (by norm_num))


open Transport

lemma scalar_cont (g : RiemannianMetric M) : Continuous (scalar g) := by
  obtain ⟨T,ht,_⟩ := representative g _ _ (pairing_eq g) (isLeviCivita g)
  rw [← scalar_eq g _ _ (pairing_eq g) (isLeviCivita g) T ht]
  have hs : ScalarOn M univ (P202.RicciData.scalarCurvature (Transport.metric g) T) :=
    global_smooth ⟨_, P202.Geometry.RicciScalarBianchi.scalar_smooth _ _⟩
  exact continuousOn_univ.mp hs.continuousOn

def localized (s : Slice M) (φ : ℝ → ℝ) : Prop :=
  let h := weight s.g s.q φ (1/10)
  let m := s.mass φ (1/10)
  let K := Metric.closedBall (0 : Space M.dim) (3/4)
  let z := s.e.source.indicator fun y => Real.sqrt (h (s.e y) * s.u (s.e y) / m)
  let p := fderiv ℝ z
  let Wz := chartW K s.G (scalar s.g ∘ s.e) z (metricGrad s.G p) s.b
  let A := s.b * ∫ x in {x | 0 < h x}, gradSq s.g h x / h x * s.u x ∂s.V.measure.μ
  let E := ∫ x, h x * s.u x * Real.log (h x) ∂s.V.measure.μ
  WeakH1 K z p ∧ (∫ y in K, (Real.exp (logRoot (s.G y)) * z y)^2) = 1 ∧
  s.pairing φ = m * Wz - m * Real.log m - A + E

lemma combine {m W A E H b C η B : ℝ} (hm : 0 < m) (hm' : m ≤ 1)
    (hb : b ≤ H) (hc : 0 < C) (he : 0 ≤ η) (hB : 0 < B)
    (hw : -C*η ≤ W) (ha : A ≤ B/(1/10)^2*b) (herr : -(4*B/(1/10)^2*H) ≤ E) :
    -C*η - 5*B/(1/10)^2*H ≤ m*W - m*Real.log m - A + E := by
  have hl := mul_nonpos_of_nonneg_of_nonpos hm.le (Real.log_nonpos hm.le hm')
  have ht := mul_le_mul_of_nonneg_left hw hm.le
  have ht' := mul_le_mul_of_nonpos_right hm' (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) he)
  have hu := mul_le_mul_of_nonneg_left hb hB.le
  norm_num [div_eq_mul_inv] at ha herr ⊢
  linarith

lemma estimate_of_localization
    (hloc : ∀ (M : Manifold) [ConnectedSpace M], Closed M →
      ∀ φ B, Profile φ B → ∀ s : Slice M, s.Data φ B → s.η ≤ 1/2 →
      tsupport (weight s.g s.q φ (1/10)) ⊆ s.e '' Metric.closedBall 0 (3/4) →
      localized s φ) : estimateType := by
  intro M _ hc φ B hp
  obtain ⟨C,ε,hC,hε,hw⟩ := weak_entropy_lower_bound M.dim
  refine ⟨C,min ε (1/2),hC,lt_min hε (by norm_num),?_⟩
  intro s hs he
  obtain ⟨he,hhalf⟩ := le_min_iff.mp he
  have hsupp := support_bound hc hp hs hhalf
  obtain ⟨hm,hm'⟩ := mass_bounds hp hs
  obtain ⟨ha,ha'⟩ := kinetic_error hc hp hs (L := 1/10) (by norm_num)
  obtain ⟨herr,hneg⟩ := entropy_error hp hs
  obtain ⟨hz,hz1,hid⟩ := hloc M hc φ B hp s hs hhalf hsupp
  obtain ⟨_,hb,hbH,hH,hη,hr,_,_,_,hG,hg,_⟩ := hs
  have hcont := (scalar_cont s.g).comp_continuousOn s.e.continuousOn
  rw [hr] at hcont
  have hw' := hw s.η hη he 0 1 _ (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (by norm_num : (3:ℝ)/4 < 1)) s.G _ hG hcont
    (fun y hy => (hg y hy).2) _ _ hz hz1 s.b hb (hbH.trans hH)
  refine ⟨hsupp,hm,hm',hz,hz1,hid,ha,ha',herr,hneg,hw',?_⟩
  rw [hid]
  exact combine hm hm' hbH hC hη hp.pos hw' ha' herr

lemma limit_of_estimate (h : estimateType) : limitType := by
  intro M _ hc φ B hp s hs hη hH δ hδ
  obtain ⟨C,ε,_,hε,he⟩ := h M hc φ B hp
  have ht := (hη.const_mul (-C)).sub (hH.const_mul (5*B/(1/10)^2))
  simp only [mul_zero,sub_zero] at ht
  filter_upwards [hs,hη.eventually (gt_mem_nhds hε),ht.eventually
    (lt_mem_nhds (neg_lt_zero.mpr hδ))] with k hk hkε hkk
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hk'⟩ := he _ hk (le_of_lt hkε)
  exact (le_of_lt hkk).trans hk'

open scoped NNReal
lemma sqrt_profile (hp : Profile φ B) :
    LipschitzWith (Real.toNNReal (Real.sqrt B)) (fun x => Real.sqrt (φ x)) := by
  let C := Real.toNNReal (Real.sqrt B)
  have heps (ε : ℝ) (he : 0 < ε) :
      LipschitzWith C (fun x => Real.sqrt (φ x + ε)) := by
    have hd (x : ℝ) := (((hp.smooth.differentiable (by simp) x).hasDerivAt).add_const ε).sqrt
      (ne_of_gt (add_pos_of_nonneg_of_pos (hp.range x).1 he))
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    change ‖deriv φ x / (2 * Real.sqrt (φ x + ε))‖ ≤ (C : ℝ)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 2 * Real.sqrt (φ x + ε) from
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hp.range x).1 he))),
      div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (hp.range x).1 he)))]
    unfold C
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    have t := Real.sqrt_le_sqrt ((hp.slope x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) hp.pos.le))
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul hp.pos.le] at t
    nlinarith [abs_nonneg (deriv φ x)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have ht (z : ℝ) : Tendsto (fun ε => Real.sqrt (φ z + ε)) (𝓝[>] (0:ℝ))
      (𝓝 (Real.sqrt (φ z))) := by
    have ti : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
    simpa using ((tendsto_const_nhds (x := φ z)).add ti).sqrt
  apply le_of_tendsto ((ht x).dist (ht y))
  filter_upwards [self_mem_nhdsWithin] with ε he using (heps ε he).dist_le_mul x y

lemma chart_dist (hs : s.Data φ B) (he : s.η ≤ 1/2)
    {x y : Space M.dim} (hx : x ∈ s.e.source) (hy : y ∈ s.e.source) :
    distReal s.g (s.e x) (s.e y) ≤ 2 * dist x y := by
  letI := LengthBridge.fiberNorm s.g
  letI := LengthBridge.fiberSMul s.g
  let c := fun t : ℝ => x + t • (y-x)
  have hc : ContDiff ℝ 1 c := by unfold c; fun_prop
  have hm : MapsTo c (Icc 0 1) s.e.source := by
    intro t ht
    have hconv : Convex ℝ s.e.source := hs.2.2.2.2.2.1.symm ▸ convex_ball _ _
    convert hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) using 1
    unfold c
    module
  have hf := hs.2.2.2.2.2.2.1
  have hpath : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 (s.e ∘ c) (Icc 0 1) :=
    (hf.of_le (by simp)).comp (contMDiff_iff_contDiff.mpr hc).contMDiffOn hm
  have hd : distance s.g (s.e x) (s.e y) ≤ ENNReal.ofReal (2 * dist x y) := by
    rw [LengthBridge.distance_eq]
    apply (riemannianEDist_le_pathELength hpath (by simp [c]) (by simp [c]) zero_le_one).trans
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    calc
      _ ≤ ∫⁻ _ in Icc (0:ℝ) 1, ENNReal.ofReal (2 * dist x y) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        have hct : HasDerivAt c (y-x) t := by
          simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
        have hg := (hf.contMDiffAt (s.e.open_source.mem_nhds (hm ht))).mdifferentiableAt (by simp)
        have heq := mfderiv_comp_apply t hg
          (mdifferentiableAt_iff_differentiableAt.mpr hct.differentiableAt) (1:ℝ)
        rw [mfderiv_eq_fderiv] at heq
        change _ = mfderiv 𝓘(ℝ, Space M.dim) M.model s.e (c t) (deriv c t) at heq
        replace heq := heq.trans (congrArg (mfderiv 𝓘(ℝ, Space M.dim) M.model s.e (c t)) hct.deriv)
        erw [heq]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨hg1,hg2,_⟩ := hs.2.2.2.2.2.2.2.2.2.2.1 (c t)
          (hs.2.2.2.2.2.1 ▸ hm ht)
        have eq := hg1 (y-x) (y-x)
        dsimp only at eq
        erw [← eq,dist_comm,dist_eq_norm]
        have h := real_inner_le_norm ((s.G (c t) - ContinuousLinearMap.id ℝ (Space M.dim)) (y-x)) (y-x)
        have h' := (s.G (c t) - ContinuousLinearMap.id ℝ (Space M.dim)).le_opNorm (y-x)
        have h'' := h.trans (mul_le_mul_of_nonneg_right (h'.trans
          (mul_le_mul_of_nonneg_right (hg2.trans he) (norm_nonneg _))) (norm_nonneg _))
        rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,inner_sub_left,
          real_inner_self_eq_norm_sq] at h''
        exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg ‖y-x‖]⟩)
      _ = _ := by simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

lemma weight_lip (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2) :
    ∃ L, LipschitzOnWith L (fun x => Real.sqrt (weight s.g s.q φ (1/10) (s.e x))) s.e.source := by
  refine ⟨Real.toNNReal (Real.sqrt B) * 20,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  apply ((sqrt_profile hp).dist_le_mul _ _).trans
  rw [NNReal.coe_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.dist_eq,abs_le]
  have h1 := (complete hc s.g).triangle s.q (s.e x) (s.e y)
  have h2 := (complete hc s.g).triangle s.q (s.e y) (s.e x)
  rw [(complete hc s.g).comm (s.e y) (s.e x)] at h2
  norm_num
  constructor <;> linarith [chart_dist hs he hx hy]

lemma weak (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2) :
    let h := weight s.g s.q φ (1/10)
    let z := s.e.source.indicator fun y => Real.sqrt (h (s.e y) * s.u (s.e y) / s.mass φ (1/10))
    WeakH1 (Metric.closedBall 0 (3/4)) z (fderiv ℝ z) := by
  intro h z
  let f := s.e.source.indicator (fun y => Real.sqrt (h (s.e y)))
  let m := s.mass φ (1/10)
  let v := fun y => Real.sqrt (s.u (s.e y) / m)
  have hm : 0 < m := (mass_bounds hp hs).1
  have eq : z = f * v := by
    funext y
    by_cases hy : y ∈ s.e.source
    · simp only [z,f,v,Pi.mul_apply,indicator_of_mem hy,mul_div_assoc]
      exact Real.sqrt_mul (hp.range _).1 _
    · simp [z,f,hy]
  rw [eq]
  apply cutoff_weak M.dim 0 1 _ (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (by norm_num))
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    by_cases hys : y ∈ s.e.source
    · have hne : h (s.e y) ≠ 0 := by
        intro hy0
        exact hy (by simp [f,hys,hy0])
      obtain ⟨a,ha,hae⟩ := support_bound hc hp hs he (subset_tsupport h hne)
      have has : a ∈ s.e.source := by
        rw [hs.2.2.2.2.2.1]
        exact Metric.closedBall_subset_ball (by norm_num : (3:ℝ)/4 < 1) ha
      exact s.e.injOn has hys hae ▸ ha
    · exact (hy (indicator_of_notMem hys _)).elim
  · rw [← hs.2.2.2.2.2.1]
    obtain ⟨L,hl⟩ := weight_lip hc hp hs he
    refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    simp only [f,indicator_of_mem hx,indicator_of_mem hy]
    exact hl.dist_le_mul x hx y hy
  · rw [← hs.2.2.2.2.2.1]
    have hu : ContDiffOn ℝ ∞ (s.u ∘ s.e) s.e.source :=
      contMDiffOn_iff_contDiffOn.mp (hs.1.1.comp hs.2.2.2.2.2.2.1 (mapsTo_univ _ _))
    exact (hu.div_const m).sqrt (fun x _ => (div_pos (hs.1.2.1 _) hm).ne')

open KernelInterior DirichletKernels.AdjointLimit
abbrev boxIso (n : ℕ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

lemma chart_volume (hs : s.Data φ B) {K S : Set (Space M.dim)} (hk : IsCompact K)
    (hK : K ⊆ s.e.source) (hS : MeasurableSet S) (hsub : S ⊆ K) :
    s.V.measure.μ (s.e '' S) =
      ∫⁻ y in S, ENNReal.ofReal (jacN s.g (s.e ∘ boxIso M.dim) ((boxIso M.dim).symm y)) := by
  let P := boxIso M.dim
  let F := s.e ∘ P
  have hi : InjOn F (P ⁻¹' K) :=
    s.e.injOn.comp P.injective.injOn (fun _ hx => hK hx)
  have hd (x) (hx : x ∈ P ⁻¹' K) : MDifferentiableAt 𝓘(ℝ, Model M) M.model F x :=
    ((hs.2.2.2.2.2.2.1.contMDiffAt (s.e.open_source.mem_nhds (hK hx))).mdifferentiableAt
      (by simp)).comp x (mdifferentiableAt_iff_differentiableAt.mpr (P.differentiable x))
  have he : F '' (P ⁻¹' S) = s.e '' S := by
    rw [show F = s.e ∘ P from rfl,image_comp,P.surjective.image_preimage S]
  rw [← he,volume_param s.V rfl (P.toHomeomorph.isCompact_preimage.mpr hk)
    (hS.preimage P.continuous.measurable) (preimage_mono hsub) hi hd]
  have hmp : MeasurePreserving P volume volume := PiLp.volume_preserving_toLp _
  have hem : MeasurableEmbedding P := P.toHomeomorph.measurableEmbedding
  rw [← (hmp.restrict_preimage hS).lintegral_comp_emb hem]
  rfl


open KernelInterior.Coordinates
abbrev axes (M : Manifold) : ChartBasis M (Space M.dim) :=
  (Pi.basisFun ℝ (Fin M.dim)).map (boxIso M.dim).toLinearEquiv

lemma invertible (hs : s.Data φ B) {y : Space M.dim} (hy : y ∈ s.e.source) :
    (mfderiv 𝓘(ℝ, Space M.dim) M.model s.e y).IsInvertible := by
  have hd := (hs.2.2.2.2.2.2.1.contMDiffAt (s.e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hi := (hs.2.2.2.2.2.2.2.1.contMDiffAt
    (s.e.open_target.mem_nhds (s.e.map_source hy))).mdifferentiableAt (by simp)
  have he : s.e.symm ∘ s.e =ᶠ[𝓝 y] id := by
    filter_upwards [s.e.open_source.mem_nhds hy] with z hz using s.e.left_inv hz
  let D : Space M.dim →ₗ[ℝ] Tangent M (s.e y) :=
    (mfderiv 𝓘(ℝ, Space M.dim) M.model s.e y).toLinearMap
  have hin : Function.Injective D := by
    have hl (v : Space M.dim) :
        mfderiv M.model 𝓘(ℝ, Space M.dim) s.e.symm (s.e y) (D v) = v := by
      have h := mfderiv_comp_apply y hi hd v
      erw [he.mfderiv_eq,mfderiv_id] at h
      exact h.symm
    intro v w h
    exact (hl v).symm.trans ((congrArg _ h).trans (hl w))
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Module.finrank_eq_card_basis (axes M)).trans (Module.finrank_eq_card_basis
      (basis (s.e y))).symm) (f := D)).mp hin
  exact ⟨(LinearEquiv.ofBijective D ⟨hin,hsur⟩).toContinuousLinearEquiv,rfl⟩

def rho (s : Slice M) (y : Space M.dim) := Real.exp (logRoot (s.G y)) ^ 2

lemma rho_eq (hs : s.Data φ B) {y : Space M.dim} (hy : y ∈ s.e.source) :
    rho s y = Real.sqrt (localGram s.g s.e (axes M) y).det := by
  obtain ⟨L,hL⟩ := invertible hs hy
  have hpos : 0 < (localGram s.g s.e (axes M) y).det := by
    unfold localGram
    rw [← hL]
    exact (gramPositive s.g (s.e y) ((axes M).map L.toLinearEquiv)).det_pos
  have he : (Matrix.of fun i j : Fin M.dim =>
      ⟪EuclideanSpace.single i (1:ℝ),s.G y (EuclideanSpace.single j 1)⟫_ℝ) =
      localGram s.g s.e (axes M) y := by
    ext i j
    rw [Matrix.of_apply,real_inner_comm,
      (hs.2.2.2.2.2.2.2.2.2.2.1 y (hs.2.2.2.2.2.1 ▸ hy)).1]
    refine (s.g.symm _ _ _).trans ?_
    simp only [localGram,Matrix.of_apply,axes,Module.Basis.map_apply,Pi.basisFun_apply]
    rfl
  unfold rho logRoot
  rw [he,sq,← Real.exp_add,show ∀ t : ℝ, t/4+t/4=t/2 by intro;ring,
    ← Real.log_sqrt hpos.le,Real.exp_log (Real.sqrt_pos.mpr hpos)]

lemma jac_eq (hs : s.Data φ B) {y : Space M.dim} (hy : y ∈ s.e.source) :
    jacN s.g (s.e ∘ boxIso M.dim) ((boxIso M.dim).symm y) = rho s y := by
  rw [rho_eq hs hy]
  let P := boxIso M.dim
  obtain ⟨z,rfl⟩ := P.surjective y
  change jacN s.g (s.e ∘ P) (P.symm (P z)) = _
  rw [P.symm_apply_apply]
  have hd := (hs.2.2.2.2.2.2.1.contMDiffAt (s.e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h := mfderiv_comp z hd
    (mdifferentiableAt_iff_differentiableAt.mpr (P.differentiable z))
  erw [mfderiv_eq_fderiv,P.hasFDerivAt.fderiv] at h
  unfold jacN localGram
  dsimp only
  erw [h]
  simp only [axes,Module.Basis.map_apply,Pi.basisFun_apply]
  rfl

def weighted (s : Slice M) (K : Set (Space M.dim)) :=
  (volume.restrict K).withDensity fun y => ENNReal.ofReal (rho s y)

lemma chart_map (hs : s.Data φ B) {K : Set (Space M.dim)} (hk : IsCompact K)
    (hK : K ⊆ s.e.source) :
    Measure.map s.e (weighted s K) = s.V.measure.μ.restrict (s.e '' K) := by
  have hm : AEMeasurable s.e (volume.restrict K) := (s.e.continuousOn.mono hK).aemeasurable hk.measurableSet
  ext S hS
  have hw : AEMeasurable s.e (weighted s K) := hm.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [Measure.map_apply_of_aemeasurable hw hS,
    Measure.restrict_apply hS]
  have he : S ∩ s.e '' K = s.e '' (s.e ⁻¹' S ∩ K) := by rw [image_preimage_inter]
  have hme : MeasurableSet (s.e ⁻¹' S ∩ K) := by
    rw [inter_comm,← Subtype.image_preimage_coe]
    exact (MeasurableEmbedding.subtype_coe hk.measurableSet).measurableSet_image'
      ((continuousOn_iff_continuous_restrict.mp (s.e.continuousOn.mono hK)).measurable hS)
  rw [he,chart_volume hs hk hK hme inter_subset_right]
  unfold weighted
  rw [withDensity_apply' _ _,Measure.restrict_restrict₀ (hm.nullMeasurable hS)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hme] with y hy
  rw [jac_eq hs (hK hy.2)]

lemma density_meas (hs : s.Data φ B) {K : Set (Space M.dim)} (hk : IsCompact K)
    (hK : K ⊆ s.e.source) :
    AEMeasurable (fun y => ENNReal.ofReal (rho s y)) (volume.restrict K) := by
  have hg := hs.2.2.2.2.2.2.2.2.2.1.continuousOn
  rw [← hs.2.2.2.2.2.1] at hg
  have hd : Continuous (fun A : MetricOp M.dim => Matrix.det (Matrix.of fun i j : Fin M.dim =>
      ⟪EuclideanSpace.single i (1 : ℝ), A (EuclideanSpace.single j 1)⟫_ℝ)) := by
    simp only [Matrix.det_apply',Matrix.of_apply]
    simp_rw [← innerSL_apply_apply]
    fun_prop
  exact ((((hd.comp_continuousOn (hg.mono hK)).aemeasurable hk.measurableSet).log.div_const
    4).exp.pow_const 2).ennreal_ofReal

lemma chart_integral (hs : s.Data φ B) {K : Set (Space M.dim)} (hk : IsCompact K)
    (hK : K ⊆ s.e.source) {F : M → ℝ} (hF : AEStronglyMeasurable F s.V.measure.μ)
    (hf : ∀ x, x ∉ s.e '' K → F x = 0) :
    (∫ x, F x ∂s.V.measure.μ) = ∫ y in K, rho s y * F (s.e y) := by
  have hm : AEMeasurable s.e (volume.restrict K) := (s.e.continuousOn.mono hK).aemeasurable hk.measurableSet
  have hw : AEMeasurable s.e (weighted s K) := hm.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,← chart_map hs hk hK,
    integral_map hw (f := F)
      (by rw [chart_map hs hk hK]; exact hF.restrict)]
  unfold weighted
  rw [integral_withDensity_eq_integral_toReal_smul₀ (density_meas hs hk hK)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ rho s y from sq_nonneg _),smul_eq_mul]

lemma normalization (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2) :
    let h := weight s.g s.q φ (1/10)
    let z := s.e.source.indicator fun y => Real.sqrt (h (s.e y) * s.u (s.e y) / s.mass φ (1/10))
    (∫ y in Metric.closedBall 0 (3/4), (Real.exp (logRoot (s.G y)) * z y)^2) = 1 := by
  intro h z
  let K := Metric.closedBall (0 : Space M.dim) (3/4)
  have hm := (mass_bounds hp hs).1
  have hK : K ⊆ s.e.source := by
    rw [hs.2.2.2.2.2.1]
    exact Metric.closedBall_subset_ball (by norm_num)
  have eq := chart_integral hs (isCompact_closedBall _ _) hK
    (weight_int hp hs.1 (1/10)).aestronglyMeasurable (fun x hx =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
        (mt (@support_bound M _ s φ B hc hp hs he x) hx)) _)
  refine Eq.trans (b := (∫ y in K, rho s y * (h (s.e y) * s.u (s.e y))) / s.mass φ (1/10)) ?_
    (by rw [← eq]; exact div_self hm.ne')
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
  unfold z
  rw [indicator_of_mem (hK hy),mul_pow,Real.sq_sqrt (div_nonneg
    (mul_nonneg (show 0 ≤ h (s.e y) from (hp.range _).1) (hs.1.2.1 _).le) hm.le),← mul_div_assoc]
  rfl

abbrev core (M : Manifold) := Metric.closedBall (0 : Space M.dim) (3/4)

lemma core_sub (hs : s.Data φ B) : core M ⊆ s.e.source := by
  rw [hs.2.2.2.2.2.1]
  exact Metric.closedBall_subset_ball (by norm_num)

lemma test_extend {f : Space M.dim → ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 1)) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x ∈ core M, ψ =ᶠ[𝓝 x] f := by
  let b : ContDiffBump (0 : Space M.dim) := ⟨4/5,9/10,by norm_num,by norm_num⟩
  refine ⟨fun x => b x * f x,?_,b.hasCompactSupport.mul_right,?_⟩
  · apply contDiff_iff_contDiffAt.mpr; intro x
    by_cases hx : x ∈ Metric.ball (0 : Space M.dim) 1
    · exact b.contDiffAt.mul (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    have hn : x ∉ tsupport b := by
      rw [b.tsupport_eq]
      exact fun h => hx (Metric.closedBall_subset_ball (by norm_num : (9:ℝ)/10 < 1) h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change b y = 0 at hy
    rw [hy,zero_mul]
  · intro x hx
    filter_upwards [b.eventuallyEq_one_of_mem_ball
      (Metric.closedBall_subset_ball (by norm_num : (3:ℝ)/4 < 4/5) hx)] with y hy
    change b y = 1 at hy
    rw [hy,one_mul]

lemma weak_test {w f : Space M.dim → ℝ} (hw : WeakH1 (core M) w (fderiv ℝ w))
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 1)) (v : Space M.dim) :
    (∫ x in core M, fderiv ℝ w x v * f x) =
    -(∫ x in core M, fderiv ℝ f x v * w x) := by
  obtain ⟨ψ,hψ,hc,he⟩ := test_extend (M := M) hf
  have h := hw.2.2.2 ψ hψ hc v
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := core M) ?_,
    ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := core M) (f := fun x => fderiv ℝ ψ x v * w x) ?_] at h
  · refine Eq.trans ?_ (h.trans ?_)
    · apply setIntegral_congr_fun (show MeasurableSet (core M) from Metric.isClosed_closedBall.measurableSet)
      intro x hx
      dsimp only
      rw [(he x hx).self_of_nhds]
    · congr 1
      apply setIntegral_congr_fun (show MeasurableSet (core M) from Metric.isClosed_closedBall.measurableSet)
      intro x hx
      dsimp only
      rw [(he x hx).fderiv_eq]
  · filter_upwards [hw.2.2.1] with x hx
    intro h
    simp [(hx h).1]
  · filter_upwards [hw.2.2.1] with x hx
    intro h
    simp [(hx h).2]


lemma rho_smooth (hs : s.Data φ B) {x : Space M.dim} (hx : x ∈ s.e.source) :
    ContDiffAt ℝ ∞ (rho s) x := by
  let D := fun A : MetricOp M.dim => Matrix.det (Matrix.of fun i j : Fin M.dim =>
    ⟪EuclideanSpace.single i (1 : ℝ), A (EuclideanSpace.single j 1)⟫_ℝ)
  have hd : ContDiff ℝ ∞ D := by
    simp only [D,Matrix.det_apply',Matrix.of_apply]
    simp_rw [← innerSL_apply_apply]
    fun_prop
  have hg := hs.2.2.2.2.2.2.2.2.2.1
  rw [← hs.2.2.2.2.2.1] at hg
  have he : D (s.G x) = (localGram s.g s.e (axes M) x).det := by
    apply congrArg Matrix.det
    ext i j
    rw [Matrix.of_apply,real_inner_comm,
      (hs.2.2.2.2.2.2.2.2.2.2.1 x (hs.2.2.2.2.2.1 ▸ hx)).1]
    refine (s.g.symm _ _ _).trans ?_
    simp only [localGram,Matrix.of_apply,axes,Module.Basis.map_apply,Pi.basisFun_apply]
    rfl
  have hn : D (s.G x) ≠ 0 := by
    rw [he]
    exact (det_local_diff s.g (axes M)
      (hs.2.2.2.2.2.2.1.contMDiffAt (s.e.open_source.mem_nhds hx))
      (s.e.open_source.eventually_mem hx |>.mono fun _ hz => invertible hs hz)).2.ne'
  exact (((hd.contDiffAt.comp x (hg.contDiffAt (s.e.open_source.mem_nhds hx))).log hn).div_const 4).exp.pow 2

def flux (s : Slice M) (Y : TangentField M) (i : Fin M.dim) (x : Space M.dim) :=
  rho s x * (axes M).repr (framePB s.e Y x) i

lemma flux_smooth (hs : s.Data φ B) {Y : TangentField M} (hY : VectorFieldOn M univ Y)
    (i : Fin M.dim) {x : Space M.dim} (hx : x ∈ s.e.source) :
    ContDiffAt ℝ ∞ (flux s Y i) x := by
  have hv := frame_smooth Y (hs.2.2.2.2.2.2.1.contMDiffAt (s.e.open_source.mem_nhds hx))
    (invertible hs hx) hY
  exact (rho_smooth hs hx).mul (((axes M).coord i).toContinuousLinearMap.contDiff.contDiffAt.comp x hv)

lemma flux_sum (hs : s.Data φ B) {Y : TangentField M} (hY : VectorFieldOn M univ Y)
    {x : Space M.dim} (hx : x ∈ s.e.source) :
    ∑ i, fderiv ℝ (flux s Y i) x (axes M i) = rho s x * divergence s.g Y (s.e x) := by
  let b := axes M
  let V := framePB s.e Y
  have hf := hs.2.2.2.2.2.2.1.contMDiffAt (s.e.open_source.mem_nhds hx)
  have hv := frame_smooth Y hf (invertible hs hx) hY
  have hρ := (rho_smooth hs hx).differentiableAt (by simp)
  have hr : rho s x ≠ 0 := by unfold rho; positivity
  have he : (fun z => Real.log (Real.sqrt (localGram s.g s.e b z).det)) =ᶠ[𝓝 x]
      fun z => Real.log (rho s z) := by
    filter_upwards [s.e.open_source.mem_nhds hx] with z hz
    rw [rho_eq hs hz]
  have hcoord (i : Fin M.dim) :
      fderiv ℝ (flux s Y i) x (b i) =
      rho s x * b.repr (fderiv ℝ V x (b i)) i + b.repr (V x) i * fderiv ℝ (rho s) x (b i) := by
    have hd : DifferentiableAt ℝ (fun z => b.repr (V z) i) x :=
      (b.coord i).toContinuousLinearMap.differentiableAt.comp x (hv.differentiableAt (by simp))
    unfold flux
    rw [coord_deriv V b hv i]
    erw [fderiv_mul hρ hd]
    simp [b,V,smul_eq_mul]
  rw [divergence_pull s.g b Y hf ((s.e.open_source.eventually_mem hx).mono
    (fun _ hz => invertible hs hz)) hY,he.fderiv_eq,(hρ.hasFDerivAt.log hr).fderiv]
  change (∑ i, fderiv ℝ (flux s Y i) x (b i)) = _
  simp_rw [hcoord,Finset.sum_add_distrib,← Finset.mul_sum]
  have h := congrArg (fderiv ℝ (rho s) x) (b.sum_repr (V x))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [h]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,V]
  field_simp


lemma green (hs : s.Data φ B) {w : Space M.dim → ℝ} (hw : WeakH1 (core M) w (fderiv ℝ w))
    {Y : TangentField M} (hY : VectorFieldOn M univ Y) :
    IntegrableOn (fun x => rho s x * fderiv ℝ w x (framePB s.e Y x)) (core M) ∧
    (∫ x in core M, rho s x * fderiv ℝ w x (framePB s.e Y x)) =
      -(∫ x in core M, rho s x * divergence s.g Y (s.e x) * w x) := by
  let b := axes M
  let F := flux s Y
  let A := fun i x => fderiv ℝ w x (b i) * F i x
  let D := fun i x => fderiv ℝ (F i) x (b i) * w x
  have hk : IsCompact (core M) := isCompact_closedBall _ _
  letI : IsFiniteMeasure (volume.restrict (core M)) :=
    ⟨by simpa using hk.measure_lt_top (μ := volume)⟩
  have hf (i) : ContDiffOn ℝ ∞ (F i) (Metric.ball 0 1) := by
    rw [← hs.2.2.2.2.2.1]
    exact fun _ hx => (flux_smooth hs hY i hx).contDiffWithinAt
  have sub : core M ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball (by norm_num)
  have ha (i) : IntegrableOn (A i) (core M) := by
    have hu : IntegrableOn (fun x => fderiv ℝ w x (b i)) (core M) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp
        ((hw.2.1.restrict (core M)).integrable (by norm_num))
    exact hu.mul_continuousOn ((hf i).continuousOn.mono sub) hk
  have hd (i) : IntegrableOn (D i) (core M) := by
    have hc : ContinuousOn (fun x => fderiv ℝ (F i) x (b i)) (core M) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp_continuousOn
        (((hf i).continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono sub)
    exact IntegrableOn.continuousOn_mul hc ((hw.1.restrict (core M)).integrable (by norm_num)) hk
  have he (x) : rho s x * fderiv ℝ w x (framePB s.e Y x) = ∑ i, A i x := by
    have t := congrArg (fderiv ℝ w x) (b.sum_repr (framePB s.e Y x))
    simp only [map_sum,map_smul,smul_eq_mul] at t
    rw [← t,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold A F flux b
    ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => ha i),?_⟩
  rw [integral_finsetSum _ (fun i _ => ha i)]
  calc
    _ = ∑ i, -(∫ x in core M, D i x) :=
      Finset.sum_congr rfl fun i _ => weak_test hw (hf i) (b i)
    _ = _ := by
      rw [Finset.sum_neg_distrib,← integral_finsetSum _ (fun i _ => hd i)]
      congr 1
      apply setIntegral_congr_fun hk.measurableSet
      intro x hx
      dsimp only
      unfold D F b
      rw [← Finset.sum_mul,flux_sum hs hY (core_sub hs hx)]

def cut (s : Slice M) (φ : ℝ → ℝ) := weight s.g s.q φ (1/10)
def massFn (s : Slice M) (φ : ℝ → ℝ) := s.e.source.indicator
  (fun y => cut s φ (s.e y) * s.u (s.e y))
def rootFn (s : Slice M) (φ : ℝ → ℝ) := s.e.source.indicator
  (fun y => Real.sqrt (cut s φ (s.e y) * s.u (s.e y) / s.mass φ (1/10)))

lemma weak_mass (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2) :
    WeakH1 (core M) (massFn s φ) (fderiv ℝ (massFn s φ)) := by
  let f := s.e.source.indicator (cut s φ ∘ s.e)
  have eq : massFn s φ = f * (s.u ∘ s.e) := by
    funext y
    by_cases hy : y ∈ s.e.source <;> simp [massFn,f,hy]
  rw [eq]
  apply cutoff_weak M.dim 0 1 _ (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (by norm_num))
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    by_cases hys : y ∈ s.e.source
    · have hne : cut s φ (s.e y) ≠ 0 := by
        intro hy0
        exact hy (by simp [f,hys,hy0])
      obtain ⟨a,ha,hae⟩ := support_bound hc hp hs he (subset_tsupport (cut s φ) hne)
      exact s.e.injOn (core_sub hs ha) hys hae ▸ ha
    · exact (hy (indicator_of_notMem hys _)).elim
  · rw [← hs.2.2.2.2.2.1]
    obtain ⟨L,hl⟩ := weight_lip hc hp hs he
    refine ⟨2*L,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    simp only [f,indicator_of_mem hx,indicator_of_mem hy,Function.comp_apply,NNReal.coe_mul,
      NNReal.coe_ofNat,Real.dist_eq]
    have ht := hl.dist_le_mul x hx y hy
    rw [Real.dist_eq] at ht
    have aux (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : Real.sqrt a ≤ 1 :=
      by simpa using Real.sqrt_le_sqrt ha.2
    have bound (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
        |a-b| ≤ 2 * |Real.sqrt a - Real.sqrt b| := by
      rw [show a-b = (Real.sqrt a - Real.sqrt b)*(Real.sqrt a + Real.sqrt b) by
        nlinarith [Real.sq_sqrt ha.1,Real.sq_sqrt hb.1],abs_mul,abs_of_nonneg
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith [aux a ha,aux b hb]) (abs_nonneg _)
    rw [mul_assoc]
    exact (bound _ _ (hp.range _) (hp.range _)).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  · rw [← hs.2.2.2.2.2.1]
    exact contMDiffOn_iff_contDiffOn.mp (hs.1.1.comp hs.2.2.2.2.2.2.1 (mapsTo_univ _ _))

def pot (s : Slice M) := potential s.b s.u

lemma pot_smooth (hs : s.Data φ B) : ScalarOn M univ (pot s) := by
  have hl : ScalarOn M univ (Real.log ∘ s.u) := by
    apply ContMDiffOn.comp (t := {x : ℝ | x ≠ 0}) _ hs.1.1
      (fun x _ => (hs.1.2.1 x).ne')
    exact contMDiffOn_iff_contDiffOn.mpr (contDiffOn_id.log fun x hx => hx)
  exact hl.neg.sub contMDiffOn_const

lemma den (hs : s.Data φ B) : RicciFlow.density s.b (pot s) = s.u := by
  funext x
  unfold RicciFlow.density pot potential
  rw [Real.rpow_def_of_pos (by have := hs.2.1; positivity),← Real.exp_add]
  convert Real.exp_log (hs.1.2.1 x) using 2
  ring

lemma ae_root (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2) :
    ∀ᵐ x ∂volume.restrict (core M), DifferentiableAt ℝ (rootFn s φ) x := by
  obtain ⟨L,hL⟩ := weight_lip hc hp hs he
  obtain ⟨F,hF,heq⟩ := hL.extend_real
  have hm := (mass_bounds hp hs).1
  have hu : ContDiffOn ℝ ∞ (s.u ∘ s.e) s.e.source :=
    contMDiffOn_iff_contDiffOn.mp (hs.1.1.comp hs.2.2.2.2.2.2.1 (mapsTo_univ _ _))
  filter_upwards [ae_restrict_of_ae (hF.ae_differentiableAt_of_real (μ := volume)),
    ae_restrict_mem (show MeasurableSet (core M) from Metric.isClosed_closedBall.measurableSet)] with x hx hxK
  have hpos := div_pos (hs.1.2.1 (s.e x)) hm
  have du : DifferentiableAt ℝ (s.u ∘ s.e) x := (hu.contDiffAt (s.e.open_source.mem_nhds (core_sub hs hxK))).differentiableAt (by simp)
  have dv : DifferentiableAt ℝ (fun y => s.u (s.e y) / s.mass φ (1/10)) x := by simp only [div_eq_mul_inv]; exact du.mul_const _
  have hv := dv.sqrt hpos.ne'
  apply (hx.mul hv).congr_of_eventuallyEq
  filter_upwards [s.e.open_source.mem_nhds (core_sub hs hxK)] with y hy
  unfold rootFn
  dsimp only [Pi.mul_apply]
  rw [indicator_of_mem hy,← heq hy,mul_div_assoc]
  exact Real.sqrt_mul (hp.range _).1 _

lemma mass_root (hp : Profile φ B) (hs : s.Data φ B) (x : Space M.dim) :
    massFn s φ x = s.mass φ (1/10) * (rootFn s φ x)^2 := by
  by_cases hx : x ∈ s.e.source
  · have hm := (mass_bounds hp hs).1
    unfold massFn rootFn
    rw [indicator_of_mem hx,indicator_of_mem hx,Real.sq_sqrt (div_nonneg
      (mul_nonneg (show 0 ≤ cut s φ (s.e x) from (hp.range _).1)
        (hs.1.2.1 _).le) hm.le),mul_div_cancel₀ _ hm.ne']
  · simp [massFn,rootFn,hx]

lemma dmass (hp : Profile φ B) (hs : s.Data φ B) {x : Space M.dim}
    (hd : DifferentiableAt ℝ (rootFn s φ) x) (v : Space M.dim) :
    fderiv ℝ (massFn s φ) x v =
      2 * s.mass φ (1/10) * rootFn s φ x * fderiv ℝ (rootFn s φ) x v := by
  rw [funext (mass_root hp hs)]
  rw [show (fun x => s.mass φ (1/10) * rootFn s φ x ^ 2) =
    (fun x => s.mass φ (1/10) * (rootFn s φ x * rootFn s φ x)) by simp [sq]]
  erw [fderiv_const_mul (hd.mul hd),fderiv_mul hd hd]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,smul_eq_mul]
  ring

def Z (s : Slice M) (φ : ℝ → ℝ) := metricGrad s.G (fderiv ℝ (rootFn s φ))

set_option synthInstance.maxHeartbeats 200000
lemma raise (hs : s.Data φ B) (he : s.η ≤ 1/2) {x : Space M.dim} (hx : x ∈ s.e.source)
    (v : Space M.dim) :
    s.g.g (s.e x) (mfderiv 𝓘(ℝ, Space M.dim) M.model s.e x (Z s φ x))
      (mfderiv 𝓘(ℝ, Space M.dim) M.model s.e x v) = fderiv ℝ (rootFn s φ) x v := by
  obtain ⟨hg,hg',_⟩ := hs.2.2.2.2.2.2.2.2.2.2.1 x (hs.2.2.2.2.2.1 ▸ hx)
  have hu : IsUnit (s.G x) := by
    have e : ‖1 - s.G x‖ < 1 := by rw [norm_sub_rev]; exact (hg'.trans he).trans_lt (by norm_num)
    simpa using isUnit_one_sub_of_norm_lt_one e
  let D := InnerProductSpace.toDual ℝ (Space M.dim)
  let p := fderiv ℝ (rootFn s φ) x
  have h : p = innerSL ℝ (s.G x (Z s φ x)) := by
    change p = innerSL ℝ ((s.G x * Ring.inverse (s.G x)) (D.symm p))
    rw [Ring.mul_inverse_cancel _ hu]
    exact (D.apply_symm_apply p).symm
  exact (hg _ _).symm.trans (DFunLike.congr_fun h.symm v)


lemma dcut (hp : Profile φ B) (hs : s.Data φ B) {x : Space M.dim} (hx : x ∈ s.e.source)
    (hd : DifferentiableAt ℝ (rootFn s φ) x) :
    MDifferentiableAt M.model 𝓘(ℝ, ℝ) (cut s φ) (s.e x) := by
  have hw : DifferentiableAt ℝ (massFn s φ) x := by
    rw [funext (mass_root hp hs)]
    exact (hd.pow 2).const_mul _
  have hi := (hs.2.2.2.2.2.2.2.1.contMDiffAt
    (s.e.open_target.mem_nhds (s.e.map_source hx))).mdifferentiableAt (by simp)
  have hw' : MDifferentiableAt 𝓘(ℝ, Space M.dim) 𝓘(ℝ, ℝ)
      (massFn s φ) (s.e.symm (s.e x)) := by
    rw [s.e.left_inv hx]
    exact mdifferentiableAt_iff_differentiableAt.mpr hw
  have hu := (hs.1.1.contMDiffAt (x := s.e x) univ_mem).mdifferentiableAt (by simp)
  apply ((hw'.comp _ hi).div hu (hs.1.2.1 _).ne').congr_of_eventuallyEq
  filter_upwards [s.e.open_target.mem_nhds (s.e.map_source hx)] with y hy
  simp only [Pi.div_apply,Function.comp_apply,massFn,indicator_of_mem (s.e.map_target hy),
    s.e.right_inv hy,mul_div_cancel_right₀ _ (hs.1.2.1 y).ne']

lemma dmass_geom (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2)
    {x : Space M.dim} (hx : x ∈ s.e.source) (hd : DifferentiableAt ℝ (rootFn s φ) x)
    (v : Tangent M (s.e x)) :
    let X := mfderiv 𝓘(ℝ, Space M.dim) M.model s.e x (Z s φ x)
    let H := Geometry.gradient s.g (cut s φ) (s.e x)
    let F := Geometry.gradient s.g (pot s) (s.e x)
    let g := s.g.g (s.e x)
    s.u (s.e x) * g v H = 2 * s.mass φ (1/10) * rootFn s φ x * g X v +
      massFn s φ x * g v F := by
  intro X H F g
  let L := mfderiv 𝓘(ℝ, Space M.dim) M.model s.e x
  let a : Space M.dim := L.inverse v
  have ha : L a = v := ((invertible hs hx).inverse_apply_eq.mp rfl).symm
  have hc := (hs.2.2.2.2.2.2.1.contMDiffAt (s.e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hh := dcut hp hs hx hd
  have hu := (hs.1.1.contMDiffAt (x := s.e x) univ_mem).mdifferentiableAt (by simp)
  have eq : massFn s φ =ᶠ[𝓝 x] ((fun y => cut s φ y * s.u y) ∘ s.e) := by
    filter_upwards [s.e.open_source.mem_nhds hx] with y hy using indicator_of_mem hy _
  have t := dmass hp hs hd a
  rw [eq.fderiv_eq] at t
  have h := mfderiv_comp_apply x (hh.mul hu) hc a
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ ((fun y => cut s φ y * s.u y) ∘ s.e) x a =
    d (fun y => cut s φ y * s.u y) (s.e x) (L a) at h
  have hdu : d s.u (s.e x) v = -s.u (s.e x) * d (pot s) (s.e x) v := by
    have e := HeatIdentity.dDen (s.e x) (pot_smooth hs) s.b v
    rwa [den hs] at e
  rw [ha,d_mul hh hu,hdu] at h
  have hz : g X v = fderiv ℝ (rootFn s φ) x a := by
    have r := raise hs he hx a
    change g X (L a) = _ at r
    rwa [ha] at r
  rw [hz,eq.self_of_nhds]
  unfold g H F
  rw [RampCalculus.pairing,RampCalculus.pairing]
  simp only [Function.comp_apply]
  linarith

lemma cost_algebra {u m z w h HH XH FH XX XF FF : ℝ}
    (hu : 0 < u) (hh : 0 < h) (hw : w = m * z^2) (hw' : w = h*u)
    (a : u*HH = 2*m*z*XH + w*FH)
    (b : u*XH = 2*m*z*XX + w*XF)
    (c : u*FH = 2*m*z*XF + w*FF) :
    HH/h*u = 4*m*XX + 2*(2*m*z*XF) + w*FF := by
  apply mul_right_cancel₀ (show h*u ≠ 0 from (mul_pos hh hu).ne')
  field_simp
  apply mul_right_cancel₀ hu.ne'
  linear_combination u*a + 2*m*z*b + w*c + (-4*m*XX)*hw +
    (4*m*XX + 4*m*z*XF + w*FF)*hw'

def cost (s : Slice M) (φ : ℝ → ℝ) (y : M) :=
  gradSq s.g (cut s φ) y / cut s φ y * s.u y

def field (s : Slice M) := framePB s.e (Geometry.gradient s.g (pot s))
def kinetic (s : Slice M) (φ : ℝ → ℝ) (x : Space M.dim) :=
  ⟪s.G x (Z s φ x), Z s φ x⟫_ℝ

lemma cost_point (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2)
    {x : Space M.dim} (hx : x ∈ s.e.source) (hd : DifferentiableAt ℝ (rootFn s φ) x) :
    cost s φ (s.e x) = 4 * s.mass φ (1/10) * kinetic s φ x +
      2 * fderiv ℝ (massFn s φ) x (field s x) +
      massFn s φ x * gradSq s.g (pot s) (s.e x) := by
  rw [dmass hp hs hd]
  have hm : massFn s φ x = cut s φ (s.e x) * s.u (s.e x) :=
    indicator_of_mem hx _
  by_cases h : cut s φ (s.e x) = 0
  · have hz : rootFn s φ x = 0 := by simp [rootFn,hx,h]
    have hmin : IsLocalMin (rootFn s φ) x := by
      filter_upwards [s.e.open_source.mem_nhds hx] with y hy
      rw [hz]
      unfold rootFn
      rw [indicator_of_mem hy]
      exact Real.sqrt_nonneg _
    have hZ : Z s φ x = 0 := by simp [Z,metricGrad,hmin.fderiv_eq_zero]
    simp [cost,kinetic,h,hm,hz,hZ]
  let X := mfderiv 𝓘(ℝ, Space M.dim) M.model s.e x (Z s φ x)
  let H := Geometry.gradient s.g (cut s φ) (s.e x)
  let F := Geometry.gradient s.g (pot s) (s.e x)
  have a := dmass_geom hp hs he hx hd H
  have b := dmass_geom hp hs he hx hd X
  have c := dmass_geom hp hs he hx hd F
  dsimp only at a b c
  rw [s.g.symm _ H F] at a
  have ht := raise hs he hx (field s x)
  unfold field at ht
  rw [pb_apply (invertible hs hx)] at ht
  have hk : kinetic s φ x = s.g.g (s.e x) X X :=
    (hs.2.2.2.2.2.2.2.2.2.2.1 x (hs.2.2.2.2.2.1 ▸ hx)).1 _ _
  unfold field
  rw [← ht,hk]
  exact cost_algebra (hs.1.2.1 _) (lt_of_le_of_ne (hp.range _).1 (Ne.symm h))
    (mass_root hp hs x) hm a b c

lemma log_point (hp : Profile φ B) (hs : s.Data φ B)
    {x : Space M.dim} (hx : x ∈ s.e.source) :
    s.mass φ (1/10) * ((rootFn s φ x)^2 * Real.log ((rootFn s φ x)^2)) =
      massFn s φ x * (Real.log (cut s φ (s.e x)) + Real.log (s.u (s.e x)) -
        Real.log (s.mass φ (1/10))) := by
  rw [← mul_assoc,← mass_root hp hs]
  by_cases h : cut s φ (s.e x) = 0
  · simp [massFn,hx,h]
  have hm := (mass_bounds hp hs).1
  have hu := hs.1.2.1 (s.e x)
  unfold rootFn
  rw [indicator_of_mem hx,Real.sq_sqrt (div_nonneg
    (mul_nonneg (show 0 ≤ cut s φ (s.e x) from (hp.range _).1) hu.le) hm.le),
    Real.log_div (mul_ne_zero h hu.ne') hm.ne',Real.log_mul h hu.ne']


lemma pull (hs : s.Data φ B) {F : M → ℝ} (hf : ∀ x, x ∉ s.e '' core M → F x = 0) :
    (∫ x, F x ∂s.V.measure.μ) = ∫ y in core M, rho s y * F (s.e y) := by
  let K := core M
  have hk : IsCompact K := isCompact_closedBall _ _
  letI := isCompact_iff_compactSpace.mp hk
  let ν := weighted s K
  let ι := (Subtype.val : K → Space M.dim)
  have hm : AEMeasurable s.e (volume.restrict K) :=
    (s.e.continuousOn.mono (core_sub hs)).aemeasurable hk.measurableSet
  have hw : AEMeasurable s.e ν := hm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hr : ν.restrict K = ν := Measure.restrict_eq_self_of_ae_mem
    ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hk.measurableSet))
  have emb : IsClosedEmbedding (s.e ∘ ι) :=
    (continuousOn_iff_continuous_restrict.mp
      (s.e.continuousOn.mono (core_sub hs))).isClosedEmbedding
        (fun a b h => Subtype.ext (s.e.injOn (core_sub hs a.property) (core_sub hs b.property) h))
  have hmap : Measure.map ι (ν.comap ι) = ν := (map_comap_subtype_coe hk.measurableSet ν).trans hr
  have he : Measure.map (s.e ∘ ι) (ν.comap ι) = ν.map s.e := by
    rw [← AEMeasurable.map_map_of_aemeasurable (by rw [hmap]; exact hw)
      measurable_subtype_coe.aemeasurable,hmap]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,← chart_map hs hk (core_sub hs),
    ← he,emb.integral_map]
  have he' := integral_subtype_comap (μ := ν) hk.measurableSet (fun y => F (s.e y))
  rw [hr] at he'
  refine he'.trans ?_
  unfold ν weighted
  rw [integral_withDensity_eq_integral_toReal_smul₀ (density_meas hs hk (core_sub hs))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ rho s y from sq_nonneg _),smul_eq_mul]

lemma rho_cont (hs : s.Data φ B) : ContinuousOn (rho s) (core M) :=
  fun _ hx => (rho_smooth hs (core_sub hs hx)).continuousAt.continuousWithinAt

lemma cost_meas (hcl : Closed M) (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2) :
    AEStronglyMeasurable (fun x => rho s x * cost s φ (s.e x)) (volume.restrict (core M)) := by
  have hk : IsCompact (core M) := isCompact_closedBall _ _
  have hg := hs.2.2.2.2.2.2.2.2.2.1.continuousOn
  rw [← hs.2.2.2.2.2.1] at hg
  have hi : ContinuousOn (fun y => Ring.inverse (s.G y)) (core M) := by
    intro y hy
    have hu : IsUnit (s.G y) := by
      have e : ‖1 - s.G y‖ < 1 := by
        rw [norm_sub_rev]
        exact ((hs.2.2.2.2.2.2.2.2.2.2.1 y (hs.2.2.2.2.2.1 ▸ core_sub hs hy)).2.1.trans
          he).trans_lt (by norm_num)
      simpa using isUnit_one_sub_of_norm_lt_one e
    have ht : ContinuousAt Ring.inverse (s.G y) := by
      obtain ⟨u,e⟩ := hu
      rw [← e]
      exact NormedRing.inverse_continuousAt u
    exact ht.comp_continuousWithinAt ((hg.mono (core_sub hs)) y hy)
  let D := InnerProductSpace.toDual ℝ (Space M.dim)
  have cp : Continuous (fun t : MetricOp M.dim × (Space M.dim →L[ℝ] ℝ) => t.1 (D.symm t.2)) := by
    fun_prop
  have hz : AEStronglyMeasurable (Z s φ) (volume.restrict (core M)) :=
    cp.comp_aestronglyMeasurable ((hi.aestronglyMeasurable hk.measurableSet).prodMk
      (measurable_fderiv ℝ (rootFn s φ)).aestronglyMeasurable)
  have ck : Continuous (fun t : MetricOp M.dim × Space M.dim => ⟪t.1 t.2,t.2⟫_ℝ) := by fun_prop
  have hkin : AEStronglyMeasurable (kinetic s φ) (volume.restrict (core M)) :=
    ck.comp_aestronglyMeasurable (((hg.mono (core_sub hs)).aestronglyMeasurable hk.measurableSet).prodMk hz)
  have hc : ContinuousOn (field s) (core M) := fun x hx =>
    (frame_smooth _ (hs.2.2.2.2.2.2.1.contMDiffAt (s.e.open_source.mem_nhds (core_sub hs hx)))
      (invertible hs (core_sub hs hx)) (gradient_smooth _ (pot_smooth hs))).continuousAt.continuousWithinAt
  have hp' := (measurable_fderiv ℝ (massFn s φ)).aestronglyMeasurable
    (μ := volume.restrict (core M))
  have hpair := (show Continuous (fun t : (Space M.dim →L[ℝ] ℝ) × Space M.dim => t.1 t.2)
    by fun_prop).comp_aestronglyMeasurable (hp'.prodMk (hc.aestronglyMeasurable hk.measurableSet))
  have hu := (continuousOn_univ.mp (HeatIdentity.sqSm s.g (pot_smooth hs)).continuousOn).comp_continuousOn
    (s.e.continuousOn.mono (core_sub hs))
  have hw : AEStronglyMeasurable (massFn s φ) (volume.restrict (core M)) :=
    (weak_mass (s := s) (by assumption) hp hs he).1.restrict _ |>.aestronglyMeasurable
  apply ((rho_cont hs).aestronglyMeasurable hk.measurableSet).mul
  apply ((((aestronglyMeasurable_const (b := 4 * s.mass φ (1/10))).mul hkin).add ((aestronglyMeasurable_const (b := (2:ℝ))).mul hpair)).add
    (hw.mul (hu.aestronglyMeasurable hk.measurableSet))).congr
  filter_upwards [ae_root (by assumption) hp hs he,ae_restrict_mem hk.measurableSet] with x hd hx
  exact (cost_point hp hs he (core_sub hs hx) hd).symm

def pullFn (s : Slice M) (F : M → ℝ) (x : Space M.dim) := rho s x * F (s.e x)
def pairFn (s : Slice M) (φ : ℝ → ℝ) (y : M) :=
  cut s φ y * defect s.g s.b (pot s) y
def loss (s : Slice M) (φ : ℝ → ℝ) (y : M) :=
  cut s φ y * s.u y * Real.log (cut s φ y)
def Wfn (s : Slice M) (φ : ℝ → ℝ) (x : Space M.dim) :=
  rho s x * (4*s.b*kinetic s φ x + s.b*scalar s.g (s.e x)*(rootFn s φ x)^2 -
    (rootFn s φ x)^2 * Real.log ((rootFn s φ x)^2))
def corr (s : Slice M) (φ : ℝ → ℝ) (x : Space M.dim) :=
  rho s x * fderiv ℝ (massFn s φ) x (field s x) +
    rho s x * laplacian s.g (pot s) (s.e x) * massFn s φ x
def scaleTerm (s : Slice M) (φ : ℝ → ℝ) :=
  Real.log (s.mass φ (1/10)) + logFactor M.dim s.b + M.dim

lemma formula (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2)
    {x : Space M.dim} (hx : x ∈ s.e.source) (hd : DifferentiableAt ℝ (rootFn s φ) x) :
    s.mass φ (1/10) * Wfn s φ x =
      pullFn s (pairFn s φ) x + s.b * pullFn s (cost s φ) x - pullFn s (loss s φ) x +
      scaleTerm s φ * pullFn s (fun y => cut s φ y * s.u y) x - 2*s.b * corr s φ x := by
  have hlog := log_point hp hs hx
  have hsq := mass_root hp hs x
  have hc := cost_point hp hs he hx hd
  have hw : massFn s φ x = cut s φ (s.e x) * s.u (s.e x) := indicator_of_mem hx _
  unfold Wfn pullFn pairFn loss scaleTerm corr defect logFactor
  rw [den hs,hc]
  rw [hw] at hlog hsq ⊢
  unfold pot potential at *
  linear_combination -rho s x * hlog - rho s x * s.b * scalar s.g (s.e x) * hsq

lemma pull_cont (hs : s.Data φ B) {F : M → ℝ} (hf : Continuous F) :
    ContinuousOn (pullFn s F) (core M) :=
  (rho_cont hs).mul (hf.comp_continuousOn (s.e.continuousOn.mono (core_sub hs)))

lemma cost_int (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2) :
    IntegrableOn (pullFn s (cost s φ)) (core M) := by
  have hu := continuousOn_univ.mp hs.1.1.continuousOn
  have hk : IsCompact (core M) := isCompact_closedBall _ _
  apply ((pull_cont hs (continuous_const.mul hu) (F := fun y => B/(1/10)^2 * s.u y)).integrableOn_compact hk).mono'
    (cost_meas hc hp hs he)
  apply Eventually.of_forall
  intro x
  have hn : 0 ≤ cut s φ (s.e x) := (hp.range _).1
  have hρ : 0 ≤ rho s x := sq_nonneg _
  have ht := (hs.1.2.1 (s.e x)).le
  unfold pullFn cost
  rw [Real.norm_of_nonneg (mul_nonneg hρ (mul_nonneg (div_nonneg (show 0 ≤ gradSq s.g (cut s φ) (s.e x) from quadratic_nonneg _ _ _) hn) ht))]
  apply mul_le_mul_of_nonneg_left _ hρ
  apply mul_le_mul_of_nonneg_right _ ht
  rcases hn.eq_or_lt with hh|hh
  · rw [← hh,div_zero]
    exact div_nonneg hp.pos.le (sq_nonneg _)
  exact (div_le_iff₀ hh).mpr (gradient_bound hc hp _ _ _ (by norm_num : (0:ℝ)<1/10))

lemma corr_zero (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2) :
    IntegrableOn (corr s φ) (core M) ∧ (∫ x in core M, corr s φ x) = 0 := by
  have hw := weak_mass hc hp hs he
  have hk : IsCompact (core M) := isCompact_closedBall _ _
  letI : IsFiniteMeasure (volume.restrict (core M)) :=
    ⟨by simpa using hk.measure_lt_top (μ := volume)⟩
  obtain ⟨hi,heq⟩ := green hs hw (gradient_smooth s.g (pot_smooth hs))
  have hl := IntegrableOn.continuousOn_mul
    (pull_cont hs (continuousOn_univ.mp (HeatIdentity.lapSm s.g (pot_smooth hs)).continuousOn))
    ((hw.1.restrict (core M)).integrable (by norm_num)) hk
  refine ⟨hi.add hl,?_⟩
  unfold corr
  erw [integral_add hi hl,heq]
  exact neg_add_cancel _

lemma localize (hc : Closed M) (hp : Profile φ B) (hs : s.Data φ B) (he : s.η ≤ 1/2) :
    localized s φ := by
  refine ⟨weak hc hp hs he,normalization hc hp hs he,?_⟩
  have hk : IsCompact (core M) := isCompact_closedBall _ _
  have hz (y : M) (hy : y ∉ s.e '' core M) : cut s φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@support_bound M _ s φ B hc hp hs he y) hy)
  let U := fun y => cut s φ y * s.u y
  have hm : (∫ x in core M, pullFn s U x) = s.mass φ (1/10) :=
    (pull hs (F := U) (fun y hy => by simp [U,hz y hy])).symm
  have hP : (∫ x in core M, pullFn s (pairFn s φ) x) = s.pairing φ :=
    (pull hs (F := pairFn s φ) (fun y hy => by simp [pairFn,hz y hy])).symm
  have hE : (∫ x in core M, pullFn s (loss s φ) x) = ∫ y, loss s φ y ∂s.V.measure.μ :=
    (pull hs (F := loss s φ) (fun y hy => by simp [loss,hz y hy])).symm
  have hA : (∫ x in core M, pullFn s (cost s φ) x) =
      ∫ y in {y | 0 < cut s φ y}, cost s φ y ∂s.V.measure.μ := by
    refine (pull hs (F := cost s φ) (fun y hy => by simp [cost,hz y hy])).symm.trans ?_
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have h0 : cut s φ y = 0 := le_antisymm (not_lt.mp hy) (hp.range _).1
    simp [cost,h0]
  have ch : Continuous (cut s φ) := weight_cont hp _ _ _
  have cu := continuousOn_univ.mp hs.1.1.continuousOn
  have cp : Continuous (pairFn s φ) := by
    unfold pairFn defect
    rw [den hs]
    exact ch.mul ((continuousOn_univ.mp (HeatIdentity.smB s.g (pot_smooth hs) s.b).continuousOn).mul cu)
  have cl : Continuous (loss s φ) := by
    have eq : loss s φ = fun y => (cut s φ y * Real.log (cut s φ y)) * s.u y := by
      funext y; unfold loss; ring
    rw [eq]
    exact (Real.continuous_mul_log.comp ch).mul cu
  have im := (pull_cont hs (F := U) (ch.mul cu)).integrableOn_compact (μ := volume) hk
  have ip := (pull_cont hs cp).integrableOn_compact (μ := volume) hk
  have il := (pull_cont hs cl).integrableOn_compact (μ := volume) hk
  have ia := cost_int hc hp hs he
  obtain ⟨ic,hc0⟩ := corr_zero hc hp hs he
  have main : s.mass φ (1/10) * (∫ x in core M, Wfn s φ x) =
      s.pairing φ + s.b * (∫ y in {y | 0 < cut s φ y}, cost s φ y ∂s.V.measure.μ) -
      (∫ y, loss s φ y ∂s.V.measure.μ) + scaleTerm s φ * s.mass φ (1/10) := by
    rw [← integral_const_mul]
    have eq : (fun x => s.mass φ (1/10) * Wfn s φ x) =ᵐ[volume.restrict (core M)]
        fun x => pullFn s (pairFn s φ) x + s.b * pullFn s (cost s φ) x - pullFn s (loss s φ) x +
        scaleTerm s φ * pullFn s U x - 2*s.b * corr s φ x := by
      filter_upwards [ae_root hc hp hs he,ae_restrict_mem hk.measurableSet] with x hd hx
      exact formula hp hs he (core_sub hs hx) hd
    have it := ip.add (ia.const_mul s.b)
    have iu := im.const_mul (scaleTerm s φ)
    rw [integral_congr_ae eq]
    erw [integral_sub ((it.sub il).add iu) (ic.const_mul (2*s.b)),
      integral_add (it.sub il) iu,integral_sub it il,integral_add ip (ia.const_mul s.b)]
    simp only [integral_const_mul,hP,hA,hE,hc0,hm,mul_zero,sub_zero]
  change s.pairing φ = s.mass φ (1/10) * ((∫ x in core M, Wfn s φ x) -
    logFactor M.dim s.b - M.dim) - s.mass φ (1/10) * Real.log (s.mass φ (1/10)) -
    s.b * (∫ y in {y | 0 < cut s φ y}, cost s φ y ∂s.V.measure.μ) +
    (∫ y, loss s φ y ∂s.V.measure.μ)
  unfold scaleTerm at main
  linarith only [main]

theorem estimate : estimateType :=
  estimate_of_localization fun _ _ hc _ _ hp _ hs he _ => localize hc hp hs he

theorem lowerLimit : limitType := limit_of_estimate estimate

end IndexGeometry.GEO12.CutoffEntropy
