import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.HalfChartDensity
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff ENNReal Convolution
namespace FourVolumes.AN05.HalfChart
variable {d : ℕ}
local instance : (volume : Measure (Chart d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

def flipT : Chart d ≃L[ℝ] Chart d :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _)

@[simp] lemma flipT_pair (t : ℝ) (x : Tang d) : flipT (t,x) = (-t,x) := rfl
@[simp] lemma flipT_twice (z : Chart d) : flipT (flipT z) = z := by
  rcases z with ⟨t,x⟩
  simp

lemma flipT_mp : MeasurePreserving (flipT (d := d)) volume volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure (Tang d)))

structure Kernel (d : ℕ) (r : ℝ) where
  k : Chart d → ℝ
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k
  small : Function.support k ⊆ ball 0 r
  even : ∀ z, k (flipT z) = k z
  nonneg : ∀ z, 0 ≤ k z
  mass : ∫ z, k z = 1

def makeKernel {r : ℝ} (hr : 0 < r) : Kernel d r := by
  let a : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let b : ContDiffBump (0 : Tang d) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let k := fun z : Chart d => a.normed volume z.1 * b.normed volume z.2
  have hs : Function.support k ⊆ ball 0 r := by
    intro z hz
    have ha : z.1 ∈ Function.support (a.normed volume) :=
      fun h => hz (by simp [k, show a.normed volume z.1 = 0 from h])
    have hb : z.2 ∈ Function.support (b.normed volume) :=
      fun h => hz (by simp [k, show b.normed volume z.2 = 0 from h])
    rw [a.support_normed_eq] at ha
    rw [b.support_normed_eq] at hb
    change max (dist z.1 0) (dist z.2 0) < r
    exact max_lt (show dist z.1 0 < r from ha) (show dist z.2 0 < r from hb)
  refine ⟨k, (a.contDiff_normed.comp contDiff_fst).mul (b.contDiff_normed.comp contDiff_snd),
    ?_, hs, ?_, fun _ => mul_nonneg (a.nonneg_normed _) (b.nonneg_normed _), ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (hs.trans ball_subset_closedBall)
  · rintro ⟨t,x⟩
    simp [k, ContDiffBump.normed_neg]
  · unfold k
    rw [Measure.volume_eq_prod, integral_prod_mul, a.integral_normed, b.integral_normed, one_mul]

def moll (k : Chart d → ℝ) (f : Chart d → ℂ) (x : Chart d) :=
  ∫ y, k (x-y) • f y

-- The upstream Lᵖ estimate uses Cn. Here the product chart carries product volume,
-- so we use translation continuity and the squared L² estimate directly.
lemma small_shifts {f : Chart d → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun y => eLpNorm (fun x => f (x-y) - f x) 2 volume) (𝓝 0) (𝓝 0) := by
  let A : Chart d → C(Chart d, Chart d) := fun y => ⟨fun x => x-y, by fun_prop⟩
  have hc : Continuous A := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun z : Chart d × Chart d => z.2 - z.1)
    fun_prop)
  let u := hf.toLp f
  let S := fun y => Lp.compMeasurePreserving (A y) (measurePreserving_sub_right volume y) u
  have hs : Continuous S := (continuous_const (y := u)).compMeasurePreservingLp hc
    (fun y => measurePreserving_sub_right volume y) (by norm_num)
  have he (y) : ‖S y - u‖ₑ = eLpNorm (fun x => f (x-y) - f x) 2 volume := by
    rw [Lp.enorm_def]
    refine eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (EventuallyEq.sub ?_ hf.coeFn_toLp))
    exact (Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume y)).trans
      ((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae hf.coeFn_toLp)
  simp_rw [← he]
  have hz : ‖S 0 - u‖ₑ = 0 := by simp [he]
  exact hz ▸ (hs.sub continuous_const).enorm.tendsto 0

private lemma square_integral {μ : Measure (Chart d)} {u : Chart d → ℂ}
    (hu : StronglyMeasurable u) :
    (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) = eLpNorm u 2 μ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable]
  rw [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0)]

private lemma average (ν : Measure (Chart d)) [IsProbabilityMeasure ν]
    (u : Chart d → ℂ) (hu : StronglyMeasurable u)
    {b : ℝ≥0∞} (hb : ∀ᵐ y ∂ν, eLpNorm (fun x => u (x-y) - u x) 2 volume ≤ b) :
    eLpNorm (fun x => ∫ y, u (x-y) - u x ∂ν) 2 volume ≤ b := by
  let G := fun x y => u (x-y) - u x
  have hm : StronglyMeasurable (Function.uncurry G) :=
    (hu.comp_measurable (measurable_fst.sub measurable_snd)).sub (hu.comp_measurable measurable_fst)
  have h2 : (0 : ℝ) < 2 := by norm_num
  apply (ENNReal.rpow_le_rpow_iff h2).mp
  rw [← square_integral (show StronglyMeasurable (fun x => ∫ y, G x y ∂ν) from
    hm.integral_prod_right')]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖G x y‖ₑ ^ (2 : ℝ) ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [square_integral (u := fun y => G x y) (hm.comp_measurable (measurable_const.prodMk measurable_id))]
      exact ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans
        (lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)))) h2.le
    _ = ∫⁻ y, ∫⁻ x, ‖G x y‖ₑ ^ (2 : ℝ) ∂volume ∂ν :=
      lintegral_lintegral_swap (hm.enorm.pow_const _).aemeasurable
    _ ≤ ∫⁻ _y, b ^ (2 : ℝ) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hb] with y hy
      rw [square_integral (u := fun x => G x y) (hm.comp_measurable (measurable_id.prodMk measurable_const))]
      exact ENNReal.rpow_le_rpow hy h2.le
    _ = _ := by simp

variable {r : ℝ}
lemma Kernel.estimate (k : Kernel d r) {u : Chart d → ℂ} (hu : MemLp u 2 volume)
    (hm : StronglyMeasurable u) {b : ℝ≥0∞}
    (hb : ∀ y ∈ ball (0 : Chart d) r, eLpNorm (fun x => u (x-y) - u x) 2 volume ≤ b) :
    eLpNorm (moll k.k u - u) 2 volume ≤ b := by
  let w := fun y => ENNReal.ofReal (k.k y)
  have hw : Measurable w := k.smooth.continuous.measurable.ennreal_ofReal
  have ht : ∀ᵐ y ∂volume, w y < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hk (y) : (w y).toReal = k.k y := ENNReal.toReal_ofReal (k.nonneg _)
  let ν := volume.withDensity w
  have hν : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply w MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (k.smooth.continuous.integrable_of_hasCompactSupport
        k.compact) (Eventually.of_forall k.nonneg), k.mass, ENNReal.ofReal_one]
  have e (x) : (moll k.k u - u) x = ∫ y, u (x-y) - u x ∂ν := by
    have hi : Integrable (fun y => u (x-y)) ν := by
      rw [integrable_withDensity_iff_integrable_smul' hw ht]
      simp_rw [hk]
      exact k.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        k.smooth.continuous (hu.locallyIntegrable (by norm_num)) x
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_withDensity_eq_integral_toReal_smul hw ht]
    simp_rw [hk]
    unfold moll
    rw [Pi.sub_apply, ← integral_sub_left_eq_self (fun y => k.k (x-y) • u y) volume x]
    simp
  rw [funext e]
  apply average ν u hm
  apply (ae_withDensity_iff hw).mpr
  exact Eventually.of_forall fun y hy => hb y (k.small (fun h => hy (by simp [w, h])))

lemma moll_limit {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (k : ∀ j, Kernel d (a j))
    {u : Chart d → ℂ} (hu : MemLp u 2 volume) :
    Tendsto (fun j => eLpNorm (moll (k j).k u - u) 2 volume) atTop (𝓝 0) := by
  let v := hu.aestronglyMeasurable.mk u
  have hv : u =ᵐ[volume] v := hu.aestronglyMeasurable.ae_eq_mk
  have hv' := hu.ae_eq hv
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  obtain ⟨δ,hδ,hs⟩ := nhds_basis_ball.eventually_iff.mp
    (ENNReal.tendsto_nhds_zero.mp (small_shifts hv') b hb)
  filter_upwards [ha.eventually (gt_mem_nhds hδ)] with j hj
  have e : moll (k j).k u = moll (k j).k v := by
    funext x
    exact integral_congr_ae (hv.mono fun y hy => by simp [hy])
  rw [e, eLpNorm_congr_ae (EventuallyEq.sub (EventuallyEq.rfl) hv)]
  exact (k j).estimate hv' hu.aestronglyMeasurable.stronglyMeasurable_mk
    (fun y hy => hs (ball_subset_ball (le_of_lt hj) hy))

local notation "μ₋" => (volume.restrict (inside d))
lemma inside_ms : MeasurableSet (inside d) := measurable_fst (measurableSet_Iio)
def ext (s : ℝ) (u : Chart d → ℂ) (w : Chart d → ℂ) :=
  (inside d).indicator u + s • ((inside d).indicator w ∘ flipT)

lemma ext_lp {u w : Chart d → ℂ} (hu : MemLp u 2 μ₋) (hw : MemLp w 2 μ₋) (s : ℝ) :
    MemLp (ext s u w) 2 volume :=
  ((memLp_indicator_iff_restrict inside_ms.nullMeasurableSet).mpr hu).add
    ((((memLp_indicator_iff_restrict inside_ms.nullMeasurableSet).mpr hw).comp_measurePreserving
      flipT_mp).const_smul s)

lemma ext_in (u w : Chart d → ℂ) (s : ℝ) {z : Chart d} (hz : z ∈ inside d) :
    ext s u w z = u z := by
  have h : flipT z ∉ inside d := not_lt.mpr (neg_nonneg.mpr (le_of_lt (show z.1 < 0 from hz)))
  simp [ext, indicator_of_mem hz, indicator_of_notMem h]

lemma restrict_limit {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (k : ∀ j, Kernel d (a j))
    {u w : Chart d → ℂ} (hu : MemLp u 2 μ₋) (hw : MemLp w 2 μ₋) (s : ℝ) :
    Converges (fun j => moll (k j).k (ext s u w)) u := by
  have he : ext s u w =ᵐ[μ₋] u := (ae_restrict_mem inside_ms).mono fun z hz => ext_in u w s hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (moll_limit ha k (ext_lp hu hw s)) (fun _ => bot_le)
  intro j
  exact (eLpNorm_congr_ae (EventuallyEq.sub EventuallyEq.rfl he.symm)).le.trans
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

lemma int_ext {u w : Chart d → ℂ} (hu : MemLp u 2 μ₋) (hw : MemLp w 2 μ₋) (s : ℝ)
    {φ : Chart d → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ z, φ z • ext s u w z) = (∫ z in inside d, φ z • u z) +
      s • ∫ z in inside d, φ (flipT z) • w z := by
  let U := (inside d).indicator u
  let W := (inside d).indicator w
  have hU : MemLp U 2 volume := (memLp_indicator_iff_restrict inside_ms.nullMeasurableSet).mpr hu
  have hW : MemLp W 2 volume := (memLp_indicator_iff_restrict inside_ms.nullMeasurableSet).mpr hw
  have e (z) : φ z • ext s u w z = φ z • U z + s • φ z • W (flipT z) := by
    simp only [ext, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_add, U, W, smul_comm (φ z) s]
  simp_rw [e]
  rw [integral_add (g := fun z => s • φ z • W (flipT z)) ((hU.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hk)
    ((((hW.comp_measurePreserving flipT_mp).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hk).smul s),
    integral_smul, ← flipT_mp.integral_comp flipT.toHomeomorph.measurableEmbedding
      (fun z => φ z • W (flipT z))]
  simp only [flipT_twice]
  have aux (a : Chart d → ℝ) (b : Chart d → ℂ) :
      (∫ z, a z • (inside d).indicator b z) = ∫ z in inside d, a z • b z := by
    rw [← integral_indicator inside_ms]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ inside d <;> simp [hz]
  rw [aux φ u, aux (fun z => φ (flipT z)) w]

private def B : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ).flip

lemma Kernel.smooth_moll (k : Kernel d r) {u : Chart d → ℂ} (hu : MemLp u 2 volume) :
    ContDiff ℝ ∞ (moll k.k u) :=
  k.compact.contDiff_convolution_right B (hu.locallyIntegrable (by norm_num)) k.smooth

lemma Kernel.diff_moll (k : Kernel d r) {u : Chart d → ℂ} (hu : MemLp u 2 volume)
    (x v : Chart d) :
    fderiv ℝ (moll k.k u) x v = ∫ y, fderiv ℝ k.k (x-y) v • u y := by
  have hi := hu.locallyIntegrable (by norm_num)
  change fderiv ℝ (u ⋆[B, volume] k.k) x v = _
  rw [(k.compact.hasFDerivAt_convolution_right B hi (k.smooth.of_le (by simp)) x).fderiv]
  exact ContinuousLinearMap.integral_apply ((k.compact.fderiv ℝ).convolutionExists_right
    (B.precompR (Chart d)) hi (k.smooth.continuous_fderiv (by simp)) x) v


private def bump : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
private def A (n : ℕ) : ℝ := (n:ℝ)+1
private lemma posA (n : ℕ) : 0 < A n := by unfold A; positivity
private lemma grows : Tendsto A atTop atTop :=
  tendsto_atTop_mono (fun n => show (n:ℝ) ≤ A n by simp [A]) tendsto_natCast_atTop_atTop
private def cut (n : ℕ) (z : Chart d) := 1 - bump (A n * z.1)
private def slope (n : ℕ) (t : ℝ) := A n * deriv bump (A n * t)
private lemma bdiff : ContDiff ℝ ∞ bump := bump.contDiff
private lemma sc (n : ℕ) : Continuous (slope n) :=
  continuous_const.mul ((bdiff.continuous_deriv (by simp)).comp (continuous_const.mul continuous_id))
private lemma cc (n : ℕ) : ContDiff ℝ ∞ (cut (d := d) n) :=
  contDiff_const.sub (bdiff.comp (contDiff_const.mul contDiff_fst))
private lemma outside {n : ℕ} {t : ℝ} (h : 1 < |A n*t|) :
    bump (A n*t) = 0 ∧ slope n t = 0 := by
  have he : (⇑bump) =ᶠ[𝓝 (A n*t)] (fun _ => (0:ℝ)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with x hx
    exact bump.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact le_of_lt hx)
  exact ⟨he.eq_of_nhds, by rw [slope, he.deriv_eq]; simp⟩
private lemma away {z : Chart d} (hz : z ∈ inside d) :
    ∀ᶠ n in atTop, cut n z = 1 ∧ slope n z.1 = 0 := by
  have h : 0 < |z.1| := abs_pos.mpr (ne_of_lt hz)
  filter_upwards [grows.eventually (eventually_gt_atTop (1 / |z.1|))] with n hn
  obtain ⟨h1,h2⟩ := outside (n := n) (t := z.1)
    (by rw [abs_mul, abs_of_pos (posA n)]; exact (div_lt_iff₀ h).mp hn)
  exact ⟨by simp [cut,h1], h2⟩


private lemma interior_test (n : ℕ) {φ : Chart d → ℝ} (h : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ ((inside d).indicator (cut n * φ)) ∧
    HasCompactSupport ((inside d).indicator (cut n * φ)) ∧
    tsupport ((inside d).indicator (cut n * φ)) ⊆ inside d := by
  have ho : IsOpen (inside d) := isOpen_lt continuous_fst continuous_const
  have hz (z : Chart d) (hz : z ∉ inside d) :
      (inside d).indicator (cut n * φ) =ᶠ[𝓝 z] 0 := by
    have ht : -(1/2:ℝ) < A n * z.1 := lt_of_lt_of_le (by norm_num)
      (mul_nonneg (posA n).le (not_lt.mp hz))
    filter_upwards [(continuous_const.mul continuous_fst).continuousAt.eventually
      (lt_mem_nhds ht)] with y hy
    by_cases hey : y ∈ inside d
    · have hn : A n * y.1 < 0 := mul_neg_of_pos_of_neg (posA n) hey
      have he : bump (A n*y.1) = 1 := bump.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_neg hn]
        change -(1/2:ℝ) < A n * y.1 at hy
        change -(A n * y.1) ≤ 1/2
        linarith)
      simp [hey, cut, he]
    · simp [hey]
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hk.isCompact ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro z
    by_cases he : z ∈ inside d
    · exact (((cc n).mul h).contDiffAt).congr_of_eventuallyEq
        (eventuallyEq_of_mem (ho.mem_nhds he) fun _ h' => indicator_of_mem h' _)
    · exact contDiffAt_const.congr_of_eventuallyEq (hz z he)
  · intro z he
    apply subset_closure
    intro e
    exact he (by by_cases h' : z ∈ inside d <;> simp [h', show φ z = 0 from e])
  · intro z he
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hz z hn)) he

private lemma cut_der (n : ℕ) (z v : Chart d) :
    fderiv ℝ (cut n) z v = -(slope n z.1 * v.1) := by
  have he := ((bdiff.differentiable (by simp) (A n * z.1)).hasDerivAt.comp_hasFDerivAt z
    ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul (A n))).const_sub 1
  rw [show fderiv ℝ (cut n) z = _ from he.fderiv]
  change -(deriv bump (A n * z.1) * (A n * v.1)) = _
  unfold slope
  ring

private lemma cut_le (n : ℕ) (z : Chart d) : ‖cut n z‖ ≤ 1 := by
  rw [cut, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr bump.le_one)]
  exact sub_le_self _ bump.nonneg

private lemma cut_lim {u : Chart d → ℂ} (hu : Integrable u μ₋) :
    Tendsto (fun n => ∫ z in inside d, cut n z • u z) atTop (𝓝 (∫ z in inside d, u z)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖u z‖)
    (fun n => (cc n).continuous.aestronglyMeasurable.smul hu.1) hu.norm
  · exact fun n => Eventually.of_forall fun z => by
      change ‖cut n z • u z‖ ≤ _; rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (cut_le n z)
  · filter_upwards [ae_restrict_mem inside_ms] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [away hz] with n hn
    simp [hn.1]


private lemma deriv_test {φ : Chart d → ℝ} (h : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (v : Chart d) :
    Continuous (fun z => fderiv ℝ φ z v) ∧ HasCompactSupport (fun z => fderiv ℝ φ z v) :=
  ⟨(h.continuous_fderiv (by simp)).clm_apply continuous_const,
    (hk.fderiv ℝ).comp_left (g := fun L : Chart d →L[ℝ] ℝ => L v) rfl⟩

private def seam (f : Chart d → ℂ) (φ : Chart d → ℝ) (n : ℕ) :=
  ∫ z in inside d, (slope n z.1 * φ z) • f z

variable {f : Chart d → ℂ} {D : Chart d → Chart d → ℂ} {φ : Chart d → ℝ}
private lemma seam_int (hf : MemLp f 2 μ₋) (h : Continuous φ) (hk : HasCompactSupport φ)
    (n : ℕ) : Integrable (fun z => (slope n z.1 * φ z) • f z) μ₋ :=
  (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (((sc n).comp continuous_fst).mul h) hk.mul_left

-- Differentiate the cutoff in the interior weak identity. Its derivative records
-- the boundary contribution before passing to the limit.
private lemma flux (hf : HOne f D) (h : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (v : Chart d) :
    Tendsto (fun n => v.1 • seam f φ n) atTop
      (𝓝 ((∫ z in inside d, fderiv ℝ φ z v • f z) + ∫ z in inside d, φ z • D v z)) := by
  obtain ⟨hd,hk'⟩ := deriv_test h hk v
  have h1 := (hf.1.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd hk'
  have h2 := ((hf.2 v).1.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    h.continuous hk
  apply ((cut_lim h1).add (cut_lim h2)).congr'
  filter_upwards with n
  obtain ⟨hc,hs,hi⟩ := interior_test n h hk
  have eq := (hf.2 v).2 _ hc hs hi
  have ho : IsOpen (inside d) := isOpen_lt continuous_fst continuous_const
  have ed : (∫ z in inside d, fderiv ℝ ((inside d).indicator (cut n * φ)) z v • f z) =
      (∫ z in inside d, cut n z • fderiv ℝ φ z v • f z) - v.1 • seam f φ n := by
    unfold seam
    rw [← integral_smul, ← integral_sub
      (f := fun z => cut n z • fderiv ℝ φ z v • f z)
      (g := fun z => v.1 • (slope n z.1 * φ z) • f z)
      (h1.bdd_smul 1 (cc n).continuous.aestronglyMeasurable (Eventually.of_forall (cut_le n)))
      ((seam_int hf.1 h.continuous hk n).smul v.1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem inside_ms] with z hz
    have he : (inside d).indicator (cut n * φ) =ᶠ[𝓝 z] (cut n * φ) := by
      filter_upwards [ho.mem_nhds hz] with y hy using indicator_of_mem hy _
    rw [he.fderiv_eq, ((((cc n).differentiable (by simp) z).hasFDerivAt).mul
      ((h.differentiable (by simp) z).hasFDerivAt)).fderiv]
    simp only [add_apply, smul_apply,
      cut_der, smul_eq_mul, ← mul_smul, ← sub_smul]
    congr 1
    ring
  have er : (∫ z in inside d, (inside d).indicator (cut n * φ) z • D v z) =
      ∫ z in inside d, cut n z • φ z • D v z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem inside_ms] with z hz
    simp [hz, mul_smul]
  rw [ed, er] at eq
  rw [sub_eq_iff_eq_add] at eq
  rw [eq]; abel

private lemma deriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖deriv bump x‖ ≤ C := by
  obtain ⟨C,h⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous
    (bdiff.continuous_deriv (by simp))
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x => (h x).trans (le_max_right _ _)⟩

private lemma endpoint {g : ℝ → ℂ} (hg : ContinuousOn g (Iic 0)) (hz : g 0 = 0) :
    Tendsto (fun n => ∫ t in Iio (0:ℝ), slope n t • g t) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := deriv_bound
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hg 0 self_mem_Iic)
    (ε/2/C) (by positivity)
  filter_upwards [grows.inv_tendsto_atTop.eventually (gt_mem_nhds hδ)] with n hn
  have hn' := posA n
  have he : (∫ t in Iio (0:ℝ), slope n t • g t) =
      ∫ t in Ico (-(A n)⁻¹) 0, slope n t • g t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (-(A n)⁻¹)),
      Measure.restrict_restrict measurableSet_Ici]
    · rfl
    · intro t ht
      have ht' : t < -(A n)⁻¹ := lt_of_not_ge ht
      have hlt : A n * t < -1 := by
        rw [← neg_lt_neg_iff, neg_neg, ← mul_neg, ← div_lt_iff₀' hn', one_div]
        linarith
      rw [(outside (lt_of_lt_of_le (neg_lt_neg_iff.mp (by simpa using hlt) : (1:ℝ) < -(A n*t))
        (neg_le_abs _))).2, zero_smul]
  rw [dist_zero_right, he]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const_ae
    (C := A n * C * (ε/2/C)) measure_Ico_lt_top ?_) ?_
  swap
  · rw [Real.volume_real_Ico, sub_neg_eq_add, zero_add, max_eq_left (by positivity)]
    field_simp
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have h := hd (show t ∈ Iic (0:ℝ) from ht.2.le) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_neg ht.2]
      exact lt_of_le_of_lt (neg_le.mp ht.1) hn)
    rw [hz, dist_zero_right] at h
    rw [norm_smul, slope, norm_mul, Real.norm_eq_abs, abs_of_pos hn']
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _) hn'.le) h.le (norm_nonneg _) (by positivity)

-- For a test frozen at t = 0, Fubini reduces the strip integral to the
-- endpoint of exactly the scalar pairing in ZeroTrace.
private lemma frozen (hi : Integrable f μ₋) (h : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (ht : ZeroTrace f ∨ ∀ x, φ (0,x) = 0) :
    Tendsto (seam f (fun z => φ (0,z.2))) atTop (𝓝 0) := by
  rcases ht with ht|ht
  case inr => unfold seam; simp [ht]
  let ψ := fun x => φ (0,x)
  have hp : ContDiff ℝ ∞ ψ := h.comp (contDiff_const.prodMk contDiff_id)
  have hpk : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image continuous_snd)
    exact fun x hx => ⟨(0,x), subset_closure (show (0,x) ∈ Function.support φ from hx), rfl⟩
  obtain ⟨g,hg,hz,he⟩ := ht ψ hp hpk
  apply (endpoint hg hz).congr'
  filter_upwards with n
  have hm : μ₋ = (volume.restrict (Iio (0:ℝ))).prod volume := by
    have ha : inside d = Iio (0:ℝ) ×ˢ (univ : Set (Tang d)) := by
      ext z; simp [inside]
    rw [ha, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  let u := fun z : Chart d => (slope n z.1 * ψ z.2) • f z
  have hu : Integrable u μ₋ := by
    obtain ⟨C,hC,hb⟩ := deriv_bound
    obtain ⟨M,hM⟩ := hpk.exists_bound_of_continuous hp.continuous
    apply hi.bdd_smul (A n * C * M)
      (((sc n).comp continuous_fst).mul (hp.continuous.comp continuous_snd)).aestronglyMeasurable
    filter_upwards with z
    change ‖slope n z.1 * ψ z.2‖ ≤ _
    rw [norm_mul, slope, norm_mul, Real.norm_eq_abs, abs_of_pos (posA n)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (posA n).le) (hM _)
      (norm_nonneg _) (mul_nonneg (posA n).le hC.le)
  change _ = ∫ z, u z ∂μ₋
  rw [hm] at hu ⊢
  rw [integral_prod u hu]
  apply integral_congr_ae
  filter_upwards [he] with t ht
  simp only [u, mul_smul, integral_smul]
  rw [ht]

-- The variation of the test is O(|t|), cancelling the scale of the cutoff
-- derivative on the shrinking strip.
private lemma seam_lim (hf : MemLp f 2 μ₋) (hi : Integrable f μ₋)
    (h : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (ht : ZeroTrace f ∨ ∀ x, φ (0,x) = 0) :
    Tendsto (seam f φ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := deriv_bound
  obtain ⟨M,hM⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (h.continuous_fderiv (by simp))
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let e := fun n (z : Chart d) => (slope n z.1 * (φ z - φ (0,z.2))) • f z
  have hem (n) : AEStronglyMeasurable (e n) μ₋ :=
    (((sc n).comp continuous_fst).mul (h.continuous.sub
      (h.continuous.comp (continuous_const.prodMk continuous_snd)))).aestronglyMeasurable.smul hi.1
  have heb (n) : ∀ᵐ z ∂μ₋, ‖e n z‖ ≤ (C*M)*‖f z‖ := by
    filter_upwards with z
    have ha := posA n
    by_cases hx : 1 < |A n*z.1|
    · simp only [e,(outside hx).2,zero_mul,zero_smul,norm_zero]; positivity
    have hφ : ‖φ z - φ (0,z.2)‖ ≤ M * |z.1| := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using
        (convex_univ (𝕜 := ℝ) (E := Chart d)).norm_image_sub_le_of_norm_fderiv_le
          (fun x _ => h.differentiable (by simp) x) (fun x _ => hM x)
          (mem_univ (0,z.2)) (mem_univ z)
    unfold e
    rw [norm_smul, norm_mul, slope, norm_mul, Real.norm_eq_abs, abs_of_pos ha]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb _) ha.le) hφ
      (norm_nonneg _) (by positivity)).trans ?_
    rw [abs_mul, abs_of_pos ha] at hx
    calc
      _ = C*M*(A n * |z.1|) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (not_lt.mp hx)
  have hi' := hi.norm.const_mul (C*M)
  have he : Tendsto (fun n => ∫ z, e n z ∂μ₋) atTop (𝓝 (∫ _ : Chart d, (0:ℂ) ∂μ₋)) := by
    apply tendsto_integral_of_dominated_convergence _ hem hi' heb
    filter_upwards [ae_restrict_mem inside_ms] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [away hz] with n hn
    simp [e,hn.2]
  rw [integral_zero] at he
  have hh := he.add (frozen hi h hk ht)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  have heq (z : Chart d) : (slope n z.1 * φ (0,z.2)) • f z =
      (slope n z.1 * φ z) • f z - e n z := by simp [e, mul_sub, sub_smul]
  unfold seam
  simp_rw [heq]
  rw [integral_sub (seam_int hf h.continuous hk n) (hi'.mono' (hem n) (heb n))]
  abel

/-- Reflection with sign s has weak derivative given by reflecting the direction
as well. For even reflection the two boundary terms cancel. For odd reflection
the endpoint pairing vanishes by hypothesis. -/
theorem reflected_weak (hf : HOne f D) (hi : Integrable f μ₋) (s : ℝ)
    (ht : ZeroTrace f ∨ s = 1) (h : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (v : Chart d) :
    (∫ z, fderiv ℝ φ z v • ext s f f z) =
      -(∫ z, φ z • ext s (D v) (D (flipT v)) z) := by
  let ψ := φ ∘ (flipT (d := d))
  have hp : ContDiff ℝ ∞ ψ := h.comp flipT.contDiff
  have hp' : HasCompactSupport ψ := hk.comp_homeomorph flipT.toHomeomorph
  have hz : ZeroTrace f ∨ ∀ x, (φ - s • ψ) (0,x) = 0 := by
    rcases ht with ht|ht
    · exact Or.inl ht
    · right; simp [ψ, ht]
  have hs := seam_lim (φ := φ - s • ψ) hf.1 hi (h.sub (contDiff_const.smul hp))
    (hk.sub (hp'.smul_left (f := fun _ => s))) hz
  have hlim := (flux hf h hk v).add ((flux hf hp hp' (flipT v)).const_smul s)
  have hzero : Tendsto (fun n => v.1 • seam f φ n + s • (flipT v).1 • seam f ψ n)
      atTop (𝓝 0) := by
    have h0 := hs.const_smul v.1
    rw [smul_zero] at h0
    apply h0.congr'
    filter_upwards with n
    have eq : seam f (φ - s • ψ) n = seam f φ n - s • seam f ψ n := by
      unfold seam
      rw [← integral_smul, ← integral_sub
        (g := fun z => s • (slope n z.1 * ψ z) • f z)
        (seam_int hf.1 h.continuous hk n) ((seam_int hf.1 hp.continuous hp' n).smul s)]
      apply integral_congr_ae
      filter_upwards with z
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_smul, ← sub_smul]
      congr 1
      ring
    rw [eq, show (flipT v).1 = -v.1 from rfl, neg_smul, smul_neg, smul_sub, smul_comm s v.1,
      sub_eq_add_neg]
  have e := tendsto_nhds_unique hlim hzero
  have ed (z) : fderiv ℝ ψ z (flipT v) = fderiv ℝ φ (flipT z) v := by
    rw [show fderiv ℝ ψ z = _ from (((h.differentiable (by simp) (flipT z)).hasFDerivAt).comp
      z flipT.hasFDerivAt).fderiv]
    change fderiv ℝ φ (flipT z) (flipT (flipT v)) = _
    rw [flipT_twice]
  simp_rw [ed, smul_add] at e
  obtain ⟨hc,hc'⟩ := deriv_test h hk v
  rw [int_ext hf.1 hf.1 s hc hc', int_ext (hf.2 v).1 (hf.2 (flipT v)).1 s h.continuous hk]
  apply eq_neg_of_add_eq_zero_left
  rw [add_add_add_comm]
  exact e

theorem Kernel.weak_moll (k : Kernel d r) (hf : HOne f D) (hi : Integrable f μ₋)
    (s : ℝ) (ht : ZeroTrace f ∨ s = 1) (v x : Chart d) :
    fderiv ℝ (moll k.k (ext s f f)) x v =
      moll k.k (ext s (D v) (D (flipT v))) x := by
  let φ := fun y => k.k (x-y)
  have h : ContDiff ℝ ∞ φ := k.smooth.comp (contDiff_const.sub contDiff_id)
  have hk : HasCompactSupport φ := k.compact.comp_homeomorph (Homeomorph.subLeft x)
  have e := reflected_weak hf hi s ht h hk v
  have ed (y) : fderiv ℝ φ y v = -fderiv ℝ k.k (x-y) v := by
    rw [show fderiv ℝ φ y = _ from
      ((k.smooth.differentiable (by simp) (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)).fderiv]
    change fderiv ℝ k.k (x-y) (-v) = _
    rw [map_neg]
  simp_rw [ed, neg_smul, integral_neg] at e
  rw [k.diff_moll (ext_lp hf.1 hf.1 s)]
  exact neg_injective e

lemma Kernel.split (k : Kernel d r) (hf : MemLp f 2 μ₋) (s : ℝ) (x : Chart d) :
    moll k.k (ext s f f) x = (∫ y in inside d, k.k (x-y) • f y) +
      s • ∫ y in inside d, k.k (x-flipT y) • f y :=
  int_ext hf hf s (φ := fun y => k.k (x-y))
    (k.smooth.continuous.comp (continuous_const.sub continuous_id))
    (k.compact.comp_homeomorph (Homeomorph.subLeft x))

lemma Kernel.boundary (k : Kernel d r) (hf : MemLp f 2 μ₋) (x : Tang d) :
    moll k.k (ext (-1) f f) (0,x) = 0 := by
  have he (y : Chart d) : k.k ((0,x) - flipT y) = k.k ((0,x) - y) := by
    rw [← k.even ((0,x) - y), map_sub, flipT_pair 0 x, neg_zero]
  rw [k.split hf]
  simp [he]

lemma closer {x y : Chart d} (hx : x.1 ≤ 0) (hy : y ∈ inside d) :
    dist x y ≤ dist x (flipT y) := by
  change max (dist x.1 y.1) (dist x.2 y.2) ≤ max (dist x.1 (-y.1)) (dist x.2 y.2)
  apply max_le_max _ le_rfl
  change y.1 < 0 at hy
  rw [Real.dist_eq, Real.dist_eq, sub_neg_eq_add, abs_of_nonpos (by linarith : x.1 + y.1 ≤ 0)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma Kernel.localize (k : Kernel d r) (hf : MemLp f 2 μ₋) (s : ℝ)
    {K : Set (Chart d)} (hs : ∀ᵐ y ∂μ₋, y ∉ K → f y = 0)
    {δ : ℝ} (hr : r ≤ δ) {x : Chart d} (hx : x.1 ≤ 0) (ho : x ∉ cthickening δ K) :
    moll k.k (ext s f f) x = 0 := by
  have hzero (a : Chart d → Chart d) (ha : ∀ y ∈ inside d, dist x y ≤ dist x (a y)) :
      (∫ y in inside d, k.k (x - a y) • f y) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs, ae_restrict_mem inside_ms] with y hy hy'
    by_cases hm : y ∈ K
    · have h : k.k (x - a y) = 0 := by
        by_contra hn
        have he := k.small (show x - a y ∈ Function.support k.k from hn)
        rw [mem_ball, dist_zero_right, ← dist_eq_norm] at he
        exact ho (mem_cthickening_of_dist_le x y δ K hm ((ha y hy').trans (he.le.trans hr)))
      simp [h]
    · simp [hy hm]
  rw [k.split hf, hzero (fun y => y) (fun _ _ => le_rfl), hzero flipT (fun _ => closer hx)]
  simp


/-- The same sequence of radii works for every coefficient and direction. -/
theorem density : Density := by
  classical
  intro d ι _ N f D K U hK hU hKU hf hs ht
  obtain ⟨δ,hδ,hL⟩ := hK.exists_cthickening_subset_open hU hKU
  let a := fun n => δ / A n
  have ha : Tendsto a atTop (𝓝 0) := tendsto_const_nhds.div_atTop grows
  have hr (n) : a n ≤ δ :=
    div_le_self hδ.le (show 1 ≤ A n by simp [A])
  let k : ∀ n, Kernel d (a n) := fun n => makeKernel (div_pos hδ (posA n))
  let s := fun i => if i ∈ N then (-1:ℝ) else 1
  let u := fun n i => moll (k n).k (ext (s i) (f i) (f i))
  refine ⟨cthickening δ K, hK.cthickening, self_subset_cthickening _, hL, u, ?_, ?_, ?_⟩
  · intro n i
    exact ⟨(k n).smooth_moll (ext_lp (hf i).1 (hf i).1 _),
      fun _ hx ho => (k n).localize (hf i).1 _ (hs i) (hr n) hx ho⟩
  · intro n i hi x
    unfold u s
    rw [ite_eq_left hi]
    exact (k n).boundary (hf i).1 x
  · intro i
    refine ⟨restrict_limit ha k (hf i).1 (hf i).1 (s i), ?_⟩
    intro v
    have hi : Integrable (f i) (volume.restrict (inside d)) := by
      have h := ((hf i).1.locallyIntegrable (by norm_num)).integrableOn_isCompact hK
      apply (h.integrable_indicator hK.measurableSet).congr
      filter_upwards [hs i] with z hz
      by_cases he : z ∈ K
      · exact indicator_of_mem he _
      · simp [he,hz he]
    have hz : ZeroTrace (f i) ∨ s i = 1 := by
      by_cases he : i ∈ N
      · exact Or.inl (ht i he)
      · exact Or.inr (ite_eq_right he)
    unfold u
    simp_rw [Kernel.weak_moll _ (hf i) hi (s i) hz]
    exact restrict_limit ha k ((hf i).2 v).1 ((hf i).2 (flipT v)).1 (s i)

end FourVolumes.AN05.HalfChart
