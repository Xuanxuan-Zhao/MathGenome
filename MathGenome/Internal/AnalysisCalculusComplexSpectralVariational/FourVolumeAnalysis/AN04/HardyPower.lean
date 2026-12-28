import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D01_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyPower
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C03_02
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open Filter Metric
open MeasureTheory hiding extend
open scoped Topology
namespace FourVolumeAnalysis.AN04.HardyPower
open HardySpec BlaschkeZerosSpec

open ExpandedFA.PartIV.HardyDisk (radial_point_mem_disk norm_fourier_point)

private lemma coneConvex {A : ℝ} (ha : 1 < A) (t : HardySpec.Circle) :
    Convex ℝ (cone A t) := by
  have hd : Convex ℝ disk := convex_ball _ _
  convert ((convexOn_dist (η t) hd).add
    ((convexOn_norm hd).smul (show 0 ≤ A by linarith))).convex_lt A using 1
  ext z
  simp only [cone, Set.mem_ofPred_eq, Pi.add_apply, smul_eq_mul, dist_eq_norm]
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h, by linarith⟩

private lemma ray {A : ℝ} (ha : 1 < A) (t : HardySpec.Circle) :
    Tendsto (fun r : ℝ => (r : ℂ) * η t) (𝓝[<] 1) (𝓝[cone A t] (η t)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds :
      𝓝[<] (1 : ℝ) ≤ 𝓝 1)).ofReal.mul_const (η t))
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  refine ⟨radial_point_mem_disk hr.1.le hr.2 t, ?_⟩
  have he : ‖η t‖ = 1 := norm_fourier_point 1 t
  rw [← sub_one_mul, norm_mul, norm_mul, he, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2), abs_of_pos hr.1]
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hr.2)]

private lemma liftCone {u : ℂ → ℂ} (hu : ContinuousOn u disk)
    {t : HardySpec.Circle} {w : ℂ} (hw : w ≠ 0) {A : ℝ} (ha : 1 < A)
    (h : Tendsto (fun z => Complex.exp (u z)) (𝓝[cone A t] (η t)) (𝓝 w)) :
    ∃ c, Tendsto u (𝓝[cone A t] (η t)) (𝓝 c) := by
  let q := fun z => Complex.exp (u z) / w
  have hq : Tendsto q (𝓝[cone A t] (η t)) (𝓝 1) := by
    simpa [q, div_self hw] using h.div_const w
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp
    (hq (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
  let S := ball (η t) r ∩ cone A t
  have hm : S ∈ 𝓝[cone A t] (η t) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have := (ray ha t).neBot
  obtain ⟨a,ha'⟩ := Filter.nonempty_of_mem hm
  have hc : ContinuousOn u S := hu.mono (fun _ hz => hz.2.1)
  let d := fun z => u z - Complex.log (q z)
  have hd : ContinuousOn d S := hc.sub ((hc.cexp.div_const w).clog (fun _ hz => hs hz))
  have he (z) (hz : z ∈ S) : Complex.exp (d z) = w := by
    dsimp only [d]
    rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hs hz))]
    simp [q, Complex.exp_ne_zero]
  refine ⟨d a + Complex.log 1, (tendsto_const_nhds.add
    (hq.clog Complex.one_mem_slitPlane)).congr' ?_⟩
  filter_upwards [hm] with z hz
  have e : d a = d z := Complex.isCoveringMap_exp.constOn_of_comp
    ((convex_ball _ _).inter (coneConvex ha t)).isPreconnected hd
    (fun x hx y hy => Subtype.ext ((he x hx).trans (he y hy).symm)) ha' hz
  exact (congrArg (· + Complex.log (q z)) e).trans (sub_add_cancel _ _)

private lemma extVal (g : Disk → ℂ) {z : ℂ} (hz : z ∈ disk) :
    extend g z = g ⟨z,hz⟩ := by
  simp [extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, hz]

private lemma measurableStar {f : Disk → ℂ} (hf : holomorphic f) :
    Measurable (HardySpec.star f) := by
  let F := fun n => radial f (radius n)
  have hm (n) : Measurable (F n) := by
    have h0 : 0 ≤ radius n := sub_nonneg.mpr (div_le_self (by norm_num) (by linarith))
    have h1 : radius n < 1 := sub_lt_self _ (by positivity)
    have hc : Continuous (F n) :=
      (DifferentiableOn.continuousOn hf).comp_continuous
        (continuous_const.mul (show Continuous η from (fourier 1).continuous))
        (radial_point_mem_disk h0 h1)
    exact hc.measurable
  let S := {t | ∃ w, Tendsto (fun n => F n t) atTop (𝓝 w)}
  have hs : MeasurableSet S := measurableSet_exists_tendsto hm
  refine measurable_of_tendsto_metrizable (fun n => (hm n).indicator hs)
    (tendsto_pi_nhds.mpr fun t => ?_)
  by_cases ht : t ∈ S
  · simp only [Set.indicator_of_mem ht]
    unfold HardySpec.star
    rw [dite_eq_left (show ∃ w, Tendsto (fun n => F n t) atTop (𝓝 w) from ht)]
    exact Exists.choose_spec ht
  · simp only [Set.indicator_of_notMem ht]
    unfold HardySpec.star
    rw [dite_eq_right (show ¬ ∃ w, Tendsto (fun n => F n t) atTop (𝓝 w) from ht)]
    exact tendsto_const_nhds

private lemma expPower (p : ℝ) (z : ℂ) :
    ‖Complex.exp ((p : ℂ) / 2 * z)‖ ^ 2 = ‖Complex.exp z‖ ^ p := by
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_mul, sq, ← Real.exp_add]
  congr 1
  simp [Complex.mul_re]
  ring

private lemma powerHp {g H : Disk → ℂ} {p : ℝ} (hg : g ∈ Hp p)
    (hh : holomorphic H) (he : ∀ z ∈ disk, ‖extend H z‖ ^ 2 = ‖extend g z‖ ^ p) :
    H ∈ Hp 2 := by
  obtain ⟨hp,_,C,hC⟩ := hg
  refine ⟨by norm_num,hh,(C ^ p) ^ (1 / (2 : ℝ)),fun r hr => ?_⟩
  have eq : powerMean 2 H r = powerMean p g r := by
    unfold powerMean radial
    congr 1
    funext t
    rw [Real.rpow_two]
    exact he _ (radial_point_mem_disk hr.1.le hr.2 t)
  unfold Mp
  rw [eq]
  have nn : 0 ≤ powerMean p g r :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  apply Real.rpow_le_rpow nn _ (by norm_num)
  have h : Mp p g r ^ p = powerMean p g r := Hardy.Mp_rpow hp g r
  exact h.ge.trans (Real.rpow_le_rpow (Real.rpow_nonneg nn _) (hC r hr) hp.le)

private lemma liftLimit {L : ℂ → ℂ} (hL : ContinuousOn L disk)
    {c : ℂ} (hc : c ≠ 0) {H : Disk → ℂ}
    (he : ∀ z ∈ disk, extend H z = Complex.exp (c * L z))
    {t : HardySpec.Circle} {w : ℂ} (hw : w ≠ 0) (h : NTLimit H t w) :
    ∃ l, w = Complex.exp (c * l) ∧
      ∀ A : ℝ, 1 < A → Tendsto L (𝓝[cone A t] (η t)) (𝓝 l) := by
  have oneCone (A : ℝ) (ha : 1 < A) :
      ∃ l, Tendsto L (𝓝[cone A t] (η t)) (𝓝 l) := by
    obtain ⟨d,hd⟩ := liftCone (hL.const_mul c) hw ha ((h A ha).congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact he z hz.1))
    refine ⟨d / c, (hd.div_const c).congr' (Eventually.of_forall fun z => ?_)⟩
    exact mul_div_cancel_left₀ _ hc
  obtain ⟨l,hl⟩ := oneCone 2 (by norm_num)
  have hr := ray (show (1 : ℝ) < 2 by norm_num) t
  refine ⟨l, ?_, fun A ha => ?_⟩
  · have := hr.neBot
    refine tendsto_nhds_unique (h 2 (by norm_num)) ((hl.const_mul c).cexp.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (he z hz.1).symm
  · obtain ⟨m,hm⟩ := oneCone A ha
    have e := tendsto_nhds_unique (hl.comp hr) (hm.comp (ray ha t))
    rwa [e]

private lemma boundary {p : ℝ} (hp : 0 < p) {f H : Disk → ℂ} {L : ℂ → ℂ}
    (hL : ContinuousOn L disk)
    (hf : ∀ z ∈ disk, extend f z = B f z * Complex.exp (L z))
    (he : ∀ z ∈ disk, extend H z = Complex.exp ((p : ℂ) / 2 * L z))
    {t : HardySpec.Circle} {w b : ℂ} (hw : w ≠ 0) (h : NTLimit H t w)
    (hb : NTLimit (fun z : Disk => B f z) t b) (hu : ‖b‖ = 1) :
    NTLimit f t (HardySpec.star f t) ∧
      ‖HardySpec.star f t‖ ^ p = ‖w‖ ^ 2 ∧ HardySpec.star f t ≠ 0 := by
  have hc : (p : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (by norm_num)
  obtain ⟨l,hl,ht⟩ := liftLimit hL hc he hw h
  have hn : NTLimit f t (b * Complex.exp l) := by
    intro A ha
    refine ((hb A ha).mul (ht A ha).cexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [extVal _ hz.1, hf z hz.1]
  rw [H2Limits.star_eq_of_nt hn]
  refine ⟨hn, ?_, mul_ne_zero (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
    (Complex.exp_ne_zero _)⟩
  rw [hl, expPower, norm_mul, hu, one_mul]

private lemma diskLog {g : Disk → ℂ} (hg : holomorphic g) (hn : ∀ z, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L disk ∧ ∀ z ∈ disk, Complex.exp (L z) = extend g z := by
  have ho : IsOpen disk := isOpen_ball
  have hd : Convex ℝ disk := convex_ball _ _
  have h0 : Set.Nonempty disk := ⟨0, mem_ball_self (by norm_num)⟩
  have hsc : IsSimplyConnected disk := by
    have := hd.contractibleSpace h0
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨L,hL,he⟩ := C03_02.exists_logarithm disk (extend g)
    ⟨h0,ho,hd.isPreconnected⟩ hsc
    ⟨ho,fun z hz => (hg z hz).differentiableAt (ho.mem_nhds hz)⟩
    (fun z hz => by rw [extVal _ hz]; exact hn _)
  exact ⟨L,fun z hz => (hL.2 z hz).differentiableWithinAt,he⟩

theorem powerLimits : HardyPowerSpec.powerLimits := by
  intro p f hf hn
  have hp : 0 < p := hf.1
  obtain ⟨_,_,_,_,_,_,hb,g,hg,hgn,hfg,_⟩ := D01_05.blaschkeDivision hf hn
  obtain ⟨L,hL,hgL⟩ := diskLog hg.2.1 hgn
  have hfL (z) (hz : z ∈ disk) : extend f z = B f z * Complex.exp (L z) := by
    rw [hgL z hz, hfg z hz]
  let H := fun z : Disk => Complex.exp ((p : ℂ) / 2 * L z)
  have he (z) (hz : z ∈ disk) : extend H z = Complex.exp ((p : ℂ) / 2 * L z) :=
    extVal _ hz
  have hh : holomorphic H :=
    ((hL.const_mul ((p : ℂ) / 2)).cexp).congr (fun z hz => he z hz)
  have hs : H ∈ Hp 2 := powerHp hg hh (fun z hz => by
    rw [he z hz, expPower, hgL z hz])
  have hz : ∀ z, H z ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hne : H ≠ 0 := fun eq => hz ⟨0,mem_ball_self (by norm_num)⟩ (by rw [eq]; rfl)
  obtain ⟨_,_,_,ht,hl⟩ := H2Limits.limits H hs
  obtain ⟨hnz,hi⟩ := hl hne
  have ha : ∀ᵐ t ∂dm, NTLimit f t (HardySpec.star f t) ∧
      NTLimit H t (HardySpec.star H t) ∧
      ‖HardySpec.star f t‖ ^ p = ‖HardySpec.star H t‖ ^ 2 ∧ HardySpec.star f t ≠ 0 := by
    filter_upwards [hb,ht,hnz] with t hbt htt hnt
    obtain ⟨b,hb',hu⟩ := hbt
    obtain ⟨hft,hpow⟩ := boundary hp hL.continuousOn hfL he hnt htt.2 hb' hu
    exact ⟨hft,htt.2,hpow⟩
  refine ⟨L,H,hL,hfL,fun _ => rfl,hs,hz,?_,measurableStar hf.2.1,ha,?_⟩
  · intro z h
    rw [hfL z h, he z h, expPower, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  · apply (hi.const_mul (2 / p)).congr
    filter_upwards [ha] with t h
    have e := congrArg Real.log h.2.2.1
    rw [Real.log_rpow (norm_pos_iff.mpr h.2.2.2), Real.log_pow, Nat.cast_ofNat] at e
    change 2 / p * Real.log ‖HardySpec.star H t‖ = Real.log ‖HardySpec.star f t‖
    field_simp
    linarith

end FourVolumeAnalysis.AN04.HardyPower
