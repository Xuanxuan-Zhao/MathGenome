import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyPower
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ZeroFreeFactors
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.FactorUnique
import Mathlib.Analysis.Complex.AbsMax
import Batteries.Tactic.OpenPrivate

open Filter Metric
open MeasureTheory hiding extend
open scoped Topology
namespace FourVolumeAnalysis.AN04.D01_09
open HardySpec HardyFactorsSpec BlaschkeZerosSpec
open private extVal ray expPower from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyPower
open scoped NNReal

private lemma small {z : ℂ} (hz : z ∈ disk) : ‖z‖ < 1 := by
  simpa [ExpandedFA.PartIV.HardyDiskSpec.disk] using hz

private lemma center : (0 : ℂ) ∈ disk := mem_ball_self (by norm_num)

private lemma transfer {p : ℝ} (hp : 0 < p) {o O : Disk → ℂ}
    (ho : holomorphic o) (hO : O ∈ Hp 2)
    (he : ∀ z : Disk, ‖o z‖ ^ p = ‖O z‖ ^ 2) : o ∈ Hp p := by
  obtain ⟨_,_,C,hC⟩ := hO
  refine ⟨hp,ho,(C ^ (2 : ℝ)) ^ (1 / p),fun r hr => ?_⟩
  have eq : powerMean p o r = powerMean 2 O r := by
    unfold powerMean radial
    congr 1
    funext t
    have hz : (r : ℂ) * η t ∈ disk := ExpandedFA.PartIV.HardyDisk.radial_point_mem_disk hr.1.le hr.2 t
    rw [extVal _ hz, extVal _ hz, Real.rpow_two]
    exact he _
  unfold Mp
  rw [eq]
  have nn : 0 ≤ powerMean 2 O r :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  apply Real.rpow_le_rpow nn _ (by positivity)
  have h : Mp 2 O r ^ (2 : ℝ) = powerMean 2 O r := Hardy.Mp_rpow (by norm_num) O r
  exact h.ge.trans (Real.rpow_le_rpow (Real.rpow_nonneg nn _) (hC r hr) (by norm_num))

private lemma boundaryPower {p : ℝ} (hp : 0 < p) {o O : Disk → ℂ}
    (he : ∀ z : Disk, ‖o z‖ ^ p = ‖O z‖ ^ 2)
    {t : HardySpec.Circle} {a b : ℂ} (ha : NTLimit o t a) (hb : NTLimit O t b) :
    ‖a‖ ^ p = ‖b‖ ^ 2 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have := (ray h2 t).neBot
  apply tendsto_nhds_unique ((ha 2 h2).norm.rpow_const (Or.inr hp.le))
  apply ((hb 2 h2).norm.pow 2).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [extVal _ hz.1, extVal _ hz.1]
  exact (he _).symm

private lemma unique {f : Disk → ℂ} (hf : holomorphic f) (hn : f ≠ 0)
    {σ τ : Measure _root_.Circle} {c d : ℂ}
    (hs : SingularMeasure σ) (ht : SingularMeasure τ) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : ∀ z : Disk, f z = c * (B f z * singular σ z) * outerOf f z)
    (k : ∀ z : Disk, f z = d * (B f z * singular τ z) * outerOf f z) :
    σ = τ ∧ c = d := by
  have ho : IsOpen disk := isOpen_ball
  have ha (μ : Measure _root_.Circle) (hm : SingularMeasure μ) (w : ℂ) :
      AnalyticOnNhd ℂ (fun z => w * singular μ z) disk :=
    ((HardyFactors.singular_properties μ hm.1).1.const_mul w).analyticOnNhd ho
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hx' : extend f x ≠ 0 := by rw [extVal _ x.property]; exact hx
  have he : Set.EqOn (fun z => c * singular σ z) (fun z => d * singular τ z) disk := by
    apply (ha σ hs c).eqOn_of_preconnected_of_eventuallyEq (ha τ ht d)
      (convex_ball _ _).isPreconnected x.property
    have hf' : ContinuousAt (extend f) x :=
      (DifferentiableOn.continuousOn hf).continuousAt (ho.mem_nhds x.property)
    filter_upwards [ho.mem_nhds x.property, hf'.eventually_ne hx'] with z hz hnz
    rw [extVal _ hz] at hnz
    have heq := (h ⟨z,hz⟩).symm.trans (k ⟨z,hz⟩)
    rw [h ⟨z,hz⟩] at hnz
    have hb := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hnz).1).2
    have he' := mul_right_cancel₀ (mul_ne_zero_iff.mp hnz).2 heq
    rw [mul_left_comm, mul_left_comm d] at he'
    exact mul_left_cancel₀ (mul_ne_zero_iff.mp hb).1 he'
  apply FactorUnique.unique c d σ τ hc hd hs ht
  intro z hz
  exact he (show z ∈ disk by simpa [ExpandedFA.PartIV.HardyDiskSpec.disk] using hz)

private lemma outerPower {p : ℝ} {f H : Disk → ℂ}
    (hi : Integrable (fun t => Real.log ‖HardySpec.star f t‖) dm)
    (he : ∀ᵐ t ∂dm, ‖HardySpec.star f t‖ ^ p = ‖HardySpec.star H t‖ ^ 2 ∧
      HardySpec.star f t ≠ 0) (z : Disk) :
    ‖outerOf f z‖ ^ p = ‖outerOf H z‖ ^ 2 := by
  let l := fun g t => Real.log ‖HardySpec.star g t‖
  have hl : (fun t => p / 2 * l f t) =ᵐ[dm] l H := by
    filter_upwards [he] with t ht
    have h := congrArg Real.log ht.1
    rw [Real.log_rpow (norm_pos_iff.mpr ht.2), Real.log_pow, Nat.cast_ofNat] at h
    dsimp only [l]
    linarith
  have hH : Integrable (l H) dm := (hi.const_mul (p / 2)).congr hl
  obtain ⟨ha,ea⟩ := (HardyFactors.outer_properties (l f) hi).2.2 z (small z.property)
  obtain ⟨hb,eb⟩ := (HardyFactors.outer_properties (l H) hH).2.2 z (small z.property)
  change ‖HardyFactors.outer (l f) z‖ ^ p = ‖HardyFactors.outer (l H) z‖ ^ 2
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _)
    (pow_pos (norm_pos_iff.mpr hb) _)
  rw [Real.log_rpow (norm_pos_iff.mpr ha), Real.log_pow, Nat.cast_ofNat, ea, eb]
  let P := fun t => CircleMeasure.P z (CircleMeasure.circleEquiv t)
  have e : (∫ t, P t * l H t ∂dm) = p / 2 * ∫ t, P t * l f t ∂dm := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hl] with t ht
    rw [← ht, mul_left_comm]
  change p * (∫ t, P t * l f t ∂dm) = 2 * ∫ t, P t * l H t ∂dm
  rw [e]
  ring

private lemma scale {p : ℝ} (hp : 0 < p) {μ : Measure _root_.Circle}
    (hm : SingularMeasure μ) :
    ∃ σ, SingularMeasure σ ∧ ∀ z : Disk, ‖singular σ z‖ ^ p = ‖singular μ z‖ ^ 2 := by
  let r : ℝ≥0 := ⟨2 / p, by positivity⟩
  have : IsFiniteMeasure μ := hm.1
  have hs : SingularMeasure (r • μ) := ⟨inferInstance,hm.2.smul_nnreal r⟩
  refine ⟨_,hs,fun z => ?_⟩
  obtain ⟨ha,_,ea⟩ := (HardyFactors.singular_properties _ hs.1).2.2 z (small z.property)
  obtain ⟨hb,_,eb⟩ := (HardyFactors.singular_properties _ hm.1).2.2 z (small z.property)
  change ‖HardyFactors.singular (r • μ) z‖ ^ p = ‖HardyFactors.singular μ z‖ ^ 2
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _)
    (pow_pos (norm_pos_iff.mpr hb) _)
  rw [Real.log_rpow (norm_pos_iff.mpr ha), Real.log_pow, Nat.cast_ofNat, ea, eb,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rw [show (r : ℝ) = 2 / p from rfl]
  field_simp

-- The scaled modulus identities make the quotient unimodular on the whole disk.
-- The maximum modulus principle then supplies one phase for all points.
private lemma phase {p : ℝ} (hp : 0 < p) {L s o : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L disk) (hs : DifferentiableOn ℂ s disk)
    (ho : DifferentiableOn ℂ o disk) (hn : ∀ z ∈ disk, s z * o z ≠ 0)
    (he : ∀ z : Disk, ‖Complex.exp (L z)‖ ^ p = ‖s z * o z‖ ^ p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ disk, Complex.exp (L z) = c * (s z * o z) := by
  let q := fun z => Complex.exp (L z) / (s z * o z)
  have hq : DifferentiableOn ℂ q disk := hL.cexp.div (hs.mul ho) hn
  have hu (z) (hz : z ∈ disk) : ‖q z‖ = 1 := by
    unfold q
    rw [norm_div, Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) (he ⟨z,hz⟩),
      div_self (norm_ne_zero_iff.mpr (hn z hz))]
  have hm : IsMaxOn (norm ∘ q) disk 0 := by
    intro z hz
    exact (hu z hz).trans_le (hu 0 center).symm.le
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball _ _).isPreconnected isOpen_ball hq center hm
  exact ⟨q 0, hu 0 center, fun z hz => (div_eq_iff (hn z hz)).mp (hc hz)⟩

private lemma innerLimit {f i o : Disk → ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (hn : ∀ z, o z ≠ 0) (he : ∀ z, f z = c * i z * o z)
    {t : HardySpec.Circle} {a b : ℂ} (ha : NTLimit f t a) (hb : NTLimit o t b)
    (hab : ‖b‖ = ‖a‖) (hz : a ≠ 0) :
    NTLimit i t (HardySpec.star i t) ∧ ‖HardySpec.star i t‖ = 1 := by
  have hcn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  have hbn : b ≠ 0 := norm_ne_zero_iff.mp (hab ▸ norm_ne_zero_iff.mpr hz)
  have hi : NTLimit i t (a / (c * b)) := by
    intro A hA
    apply ((ha A hA).div ((hb A hA).const_mul c) (mul_ne_zero hcn hbn)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hx
    change extend f z / (c * extend o z) = extend i z
    rw [extVal _ hx.1, extVal _ hx.1, extVal _ hx.1, he]
    exact (div_eq_iff (mul_ne_zero hcn (hn _))).mpr (by ring)
  rw [H2Limits.star_eq_of_nt hi]
  refine ⟨hi,?_⟩
  rw [norm_div, norm_mul, hc, one_mul, hab, div_self (norm_ne_zero_iff.mpr hz)]

theorem canonical : D01_09Spec.canonical := by
  intro p f hf hn
  have hp := hf.1
  obtain ⟨L,H,hL,hfL,hH,h2,hfree,_,_,ha,hi⟩ := HardyPower.powerLimits hf hn
  obtain ⟨μ,u,hm,hu,hfac,_,_,hO,_,hOstar⟩ := ZeroFreeFactors.factorization H h2 hfree
  obtain ⟨σ,hs,hsp⟩ := scale hp hm
  have hop : ∀ z : Disk, ‖outerOf f z‖ ^ p = ‖outerOf H z‖ ^ 2 :=
    outerPower hi (ha.mono fun _ ht => ht.2.2)
  have ho : DifferentiableOn ℂ (outerOf f) disk :=
    (HardyFactors.outer_properties _ hi).1
  have hzero (z) (hz : z ∈ disk) : outerOf f z ≠ 0 :=
    ((HardyFactors.outer_properties _ hi).2.2 z (small hz)).1
  have hd : DifferentiableOn ℂ (singular σ) disk :=
    (HardyFactors.singular_properties _ hs.1).1
  obtain ⟨c,hc,hphase⟩ := phase hp hL hd ho (fun z hz =>
    mul_ne_zero ((HardyFactors.singular_properties _ hs.1).2.2 z (small hz)).1
      (hzero z hz)) (by
        intro z
        rw [← expPower, ← hH, hfac, norm_mul, norm_mul, hu, one_mul, mul_pow,
          norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hsp, hop])
  let i := fun z : Disk => B f z * singular σ z
  let o := fun z : Disk => outerOf f z
  have he (z : Disk) : f z = c * i z * o z := by
    have e := hfL z z.property
    rw [extVal _ z.property, hphase z z.property] at e
    exact e.trans (by unfold i o; ring)
  have hon : ∀ z, o z ≠ 0 := fun z => hzero z z.property
  have hpo : o ∈ Hp p :=
    transfer hp (ho.congr fun z hz => extVal o hz) hO hop
  refine ⟨σ,c,hs,hc,he,(HardyFactors.singular_properties _ hs.1).2.1,
    (HardyFactors.outer_properties _ hi).2.1,hpo,hon,?_,?_,
    fun τ d ht hd' hk => unique hf.2.1 hn hs ht hc hd' he hk⟩
  · obtain ⟨_,_,_,hb,_,hbnd,_⟩ := D01_05.blaschkeDivision hf hn
    refine ⟨(hb.mul hd).congr (fun z hz => extVal i hz),1,fun z => ?_⟩
    change ‖B f z * singular σ z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbnd z z.property)).trans
      ((HardyFactors.singular_properties _ hs.1).2.2 z (small z.property)).2.1
  · have hone : o ≠ 0 := fun h => hon ⟨0,center⟩ (by rw [h]; rfl)
    obtain ⟨_,_,_,_,_,_,_,_,_,hoa,_⟩ := HardyPower.powerLimits hpo hone
    obtain ⟨_,_,_,hOa,_⟩ := H2Limits.limits _ hO
    filter_upwards [ha,hoa,hOa,hOstar] with t ht hot hOt hm'
    have eq : ‖HardySpec.star o t‖ = ‖HardySpec.star f t‖ := by
      apply Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _)
      change ‖HardySpec.star o t‖ ^ p = ‖HardySpec.star f t‖ ^ p
      rw [boundaryPower hp hop hot.1 hOt.2, hm', ht.2.2.1]
    exact ⟨(innerLimit hc hon he ht.1 hot.1 eq ht.2.2.2).1,
      (innerLimit hc hon he ht.1 hot.1 eq ht.2.2.2).2, hot.1, eq⟩

end FourVolumeAnalysis.AN04.D01_09
