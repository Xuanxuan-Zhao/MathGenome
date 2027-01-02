import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeGraphApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeSmoothSobolev
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace IndexGeometry.GEO12.YamabeGraphApproximation
open Sobolev Geometry YamabeRegular YamabeSmoothSobolev YamabeMetricCalculus
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} (g : RiemannianMetric M) {d : PositiveDensity M}
  (ν : DensityMeasure d)
set_option maxHeartbeats 800000

private def err (G : TangentField M) (v : M → ℝ) (x : M) :=
  let Z := G x - gradient g v x
  Real.sqrt (g.g x Z Z)

private lemma triangle (x : M) (a b : Tangent M x) :
    Real.sqrt (g.g x (a-b) (a-b)) ≤ Real.sqrt (g.g x a a) + Real.sqrt (g.g x b b) := by
  have nn (z : Tangent M x) : 0 ≤ g.g x z z := by
    by_cases h : z = 0
    · simp [h]
    exact (g.positive x _ h).le
  have h (t : ℝ) := nn (t • a + b)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    g.symm x b a] at h
  have hh : (g.g x a b)^2 ≤ g.g x a a * g.g x b b := by
    by_cases ha : a = 0
    · simp [ha]
    have hp := g.positive x a ha
    specialize h (-(g.g x a b) / g.g x a a)
    field_simp at h
    nlinarith
  have hr := Real.le_sqrt_of_sq_le (show (-g.g x a b)^2 ≤ _ by simpa using hh)
  rw [Real.sqrt_mul (nn a)] at hr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [map_sub, LinearMap.sub_apply, g.symm x b a]
  nlinarith [Real.sq_sqrt (nn a), Real.sq_sqrt (nn b)]

private lemma integral_sq {f : M → ℝ} (hf : AEStronglyMeasurable f ν.μ) :
    ENNReal.ofReal (∫ x, f x ^ 2 ∂ν.μ) ≤ eLpNorm f 2 ν.μ ^ 2 := by
  have eq := norm_sq hf 1
  simp only [one_mul, Real.norm_eq_abs, sq_abs] at eq
  rw [← eq, eLpNorm_one_eq_lintegral_enorm (show AEStronglyMeasurable (fun x => f x ^ 2) ν.μ from hf.pow 2)]
  refine le_trans ?_ (enorm_integral_le_lintegral_enorm _)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma pair_bound (hM : Closed M) (hc : ConnectedSpace M) (hn : 3 ≤ M.dim)
    (hd : d.value = volumeDensity g) (hf : IsFiniteMeasure ν.μ)
    (u : M → ℝ) (G : TangentField M) (t : ℝ) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ t ∧
    ∀ v w : M → ℝ, ScalarOn M univ v → ScalarOn M univ w →
      eLpNorm (u - v) 2 ν.μ ≤ ENNReal.ofReal δ →
      eLpNorm (u - w) 2 ν.μ ≤ ENNReal.ofReal δ →
      eLpNorm (err g G v) 2 ν.μ ≤ ENNReal.ofReal δ →
      eLpNorm (err g G w) 2 ν.μ ≤ ENNReal.ofReal δ →
      eLpNorm (v - w) (ENNReal.ofReal (critical M.dim)) ν.μ ≤ ENNReal.ofReal t := by
  obtain ⟨A,hA,H⟩ := smoothSobolev M hM hc hn g d hd ν hf
  have hlim : Tendsto (fun z : ℝ => A * ((z+z)^2 + (z+z)^2)) (𝓝[>] 0) (𝓝 0) := by
    have he : Continuous (fun z : ℝ => A * ((z+z)^2 + (z+z)^2)) := by fun_prop
    simpa using he.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hp : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  have ht' : ∀ᶠ z : ℝ in 𝓝[>] 0, z < t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  obtain ⟨δ,hδ,hδt,hsmall⟩ := (hp.and (ht'.and
    (hlim.eventually (gt_mem_nhds (pow_pos ht 2))))).exists
  change 0 < δ at hδ
  refine ⟨δ,hδ,hδt.le,fun v w hv hw a b c e => ?_⟩
  have hs : ScalarOn M univ (v-w) := hv.sub hw
  have hm := (continuousOn_univ.mp hs.continuousOn).aestronglyMeasurable (μ := ν.μ)
  have he : Continuous (energy g (v-w)) :=
    continuousOn_univ.mp (gradientCalculus M hM hc hn g _ _ hs hs).1.continuousOn
  have hr := he.sqrt.aestronglyMeasurable (μ := ν.μ)
  have h1 : eLpNorm (v-w) 2 ν.μ ≤ ENNReal.ofReal (δ+δ) := by
    rw [show v-w = (u-w)-(u-v) by abel, ENNReal.ofReal_add hδ.le hδ.le]
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add b a)
  have h2 : eLpNorm (fun x => Real.sqrt (energy g (v-w) x)) 2 ν.μ ≤ ENNReal.ofReal (δ+δ) := by
    rw [ENNReal.ofReal_add hδ.le hδ.le]
    refine le_trans (b := eLpNorm (err g G w + err g G v) 2 ν.μ)
      (eLpNorm_mono_ae_real hr ?_) ((eLpNorm_add_le (by norm_num)).trans (add_le_add e c))
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    unfold energy
    rw [(gradientCalculus M hM hc hn g v w hv hw).2.1,
      show gradient g v x - gradient g w x =
        (G x - gradient g w x) - (G x - gradient g v x) by abel]
    exact triangle g x _ _
  have hi := integral_sq ν hr
  simp only [Real.sq_sqrt (energy_nn g (v-w) _)] at hi
  have hb := (H _ hs).2.2
  have hq : q M * 2 = ENNReal.ofReal (critical M.dim) := by
    rw [q, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by linarith [critical_ge hn] :
      0 ≤ critical M.dim / 2), div_mul_cancel₀ _ (by norm_num)]
  change eLpNorm (fun x => (v-w) x ^ 2) (q M) ν.μ ≤ _ at hb
  rw [show (fun x => (v-w) x ^ 2) = (fun x => ‖(v-w) x‖ ^ 2) by ext; simp,
    norm_sq hm, hq, ENNReal.ofReal_mul hA.le] at hb
  simp only [Real.norm_eq_abs, sq_abs] at hb
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (pow_pos ht 2)).mpr hsmall
  rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow ht.le] at hlt
  by_contra! h
  exact (not_lt_of_ge (ENNReal.pow_le_pow_left h.le (n := 2))) (lt_of_le_of_lt
    (hb.trans (mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans
      (add_le_add ((integral_sq ν hm).trans (ENNReal.pow_le_pow_left h1))
        (hi.trans (ENNReal.pow_le_pow_left h2)))))) hlt)

private lemma approx (hM : Closed M) (hc : ConnectedSpace M) (hn : 3 ≤ M.dim)
    (hd : d.value = volumeDensity g) (hf : IsFiniteMeasure ν.μ)
    (u : M → ℝ) (G : TangentField M) (hu : HasH1Gradient g ν u G)
    (t : ℝ) (ht : 0 < t) :
    ∃ v : M → ℝ, ScalarOn M univ v ∧ AEStronglyMeasurable (err g G v) ν.μ ∧
      eLpNorm (v-u) (ENNReal.ofReal (critical M.dim)) ν.μ ≤ ENNReal.ofReal t ∧
      eLpNorm (err g G v) 2 ν.μ ≤ ENNReal.ofReal t := by
  obtain ⟨δ,hδ,hdt,H⟩ := pair_bound g ν hM hc hn hd hf u G t ht
  obtain ⟨v,hv,a,m,b⟩ := hu.2.2 δ hδ
  refine ⟨v,hv,m,?_,b.le.trans (ENNReal.ofReal_le_ofReal hdt)⟩
  let r := fun n : ℕ => (1/2 : ℝ)^n
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose w hw ha hm hb using fun n => hu.2.2 (r n) (by unfold r; positivity)
  have hlim : Tendsto (fun n => eLpNorm (w n - u) 2 ν.μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) by
        simpa using ENNReal.tendsto_ofReal hr) (fun _ => bot_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact (ha n).le
  obtain ⟨s,hs,he⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim).exists_seq_tendsto_ae
  have mv := (continuousOn_univ.mp hv.continuousOn).aestronglyMeasurable (μ := ν.μ)
  refine Lp.eLpNorm_le_of_ae_tendsto (f := fun n => v - w (s n)) (u := atTop)
    ?_ (fun n => mv.sub (continuousOn_univ.mp (hw _).continuousOn).aestronglyMeasurable)
    (mv.sub hu.1.aestronglyMeasurable) ?_
  · filter_upwards [(hr.comp hs.tendsto_atTop).eventually (gt_mem_nhds hδ)] with n hn'
    have h := ENNReal.ofReal_le_ofReal (show r (s n) ≤ δ from le_of_lt hn')
    exact H v _ hv (hw _) a.le ((ha _).le.trans h) b.le ((hb _).le.trans h)
  · filter_upwards [he] with x hx
    exact tendsto_const_nhds.sub hx

theorem criticalSobolev : criticalSobolevType := by
  intro M hM hc hn g d hd ν hf u G hu
  obtain ⟨v,hv,_,h,_⟩ := approx g ν hM hc hn hd hf u G hu 1 zero_lt_one
  obtain ⟨_,_,H⟩ := smoothSobolev M hM hc hn g d hd ν hf
  have hm := (H v hv).1
  have hdif : MemLp (v-u) (ENNReal.ofReal (critical M.dim)) ν.μ :=
    h.trans_lt ENNReal.ofReal_lt_top
  simpa using hm.sub hdif

theorem fastApproximation : fastApproximationType := by
  intro M hM hc hn g d hd ν hf u G hu
  let e := fun n : ℕ => (1/2 : ℝ)^n
  have ep (n) : 0 < e n := by unfold e; positivity
  have el (n) : e n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose v hv hm ha hb using fun n =>
    approx g ν hM hc hn hd hf u G hu (e n * e n) (mul_pos (ep n) (ep n))
  refine ⟨v,e,hv,fun n => ⟨ep n,el n⟩,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),?_,hm,?_,?_⟩
  · intro n
    exact ((continuousOn_univ.mp (hv n).continuousOn).aestronglyMeasurable.sub
      hu.1.aestronglyMeasurable).div₀ (aestronglyMeasurable_const (b := e n))
  · apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n => (2⁻¹ : ℝ≥0∞)^n) ?_)
      (by rw [ENNReal.tsum_geometric_two]; norm_num)
    intro n
    have he := ep n
    dsimp only
    rw [show (fun x => (v n x - u x) / e n) = (e n)⁻¹ • (v n - u) by
      ext; simp [div_eq_mul_inv, mul_comm], eLpNorm_const_smul]
    refine (mul_le_mul' le_rfl (ha n)).trans ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity : 0 ≤ (e n)⁻¹),
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ he.ne']
    simp [e, ENNReal.ofReal_pow, inv_pow, ENNReal.inv_pow]
  · apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n => (2⁻¹ : ℝ≥0∞)^n) ?_)
      (by rw [ENNReal.tsum_geometric_two]; norm_num)
    intro n
    refine (hb n).trans ((ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
      (ep n).le (el n))).trans ?_)
    simp [e, ENNReal.ofReal_pow, inv_pow, ENNReal.inv_pow]

end IndexGeometry.GEO12.YamabeGraphApproximation
