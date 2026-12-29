import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FilteredExtension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberHilbert
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 JointExpansions.AN19.SobolevCore
open scoped ENNReal
namespace JointExpansions.AN16.FilteredExtension
open private pos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private area_pos area_fin from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberPolar
open FiberPolar
set_option maxHeartbeats 600000
variable {n d k m : ℕ} {B : Type} [MeasurableSpace B]

private def Law (ν : Measure B) (P : B → E n) (k : ℕ) (a : ℝ≥0∞) : Prop :=
  ∀ q : E n → ℝ≥0∞, Measurable q →
    (∫⁻ b, q (P b) ∂ν) = a * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ k)⁻¹ * q x

private def mult (k : ℕ) (s : ℝ) (x : E n) :=
  ‖x‖ ^ ((k : ℝ)/2) / (factor n * rho x ^ s)

private lemma cancel (hm : m+k=n) (s : ℝ) (x : E n) (hx : x ≠ 0) :
    ENNReal.ofReal (‖x‖ ^ k)⁻¹ * (offsetDensity m s ‖x‖ * ‖mult k s x‖ₑ ^ 2) =
      ENNReal.ofReal ((2*Real.pi)^k) := by
  have hr : 0 < rho x := by unfold rho; positivity
  have hf := pos n
  have ht : factor n ^ 2 = ((2 * Real.pi) ^ n)⁻¹ := by
    unfold factor
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hρ : rho x ^ (2*s) = (rho x ^ s)^2 := by
    rw [← Real.rpow_mul_natCast hr.le, Nat.cast_ofNat, mul_comm]
  have hk : (‖x‖ ^ ((k : ℝ)/2))^2 = ‖x‖ ^ k := by
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
  change _ * (ENNReal.ofReal (((2*Real.pi)^m)⁻¹ * rho x ^ (2*s)) * _) = _
  unfold mult
  rw [Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have ht2 : factor n ^ 2 = ((2 * Real.pi) ^ m * (2 * Real.pi) ^ k)⁻¹ := by rw [ht, ← pow_add, hm]
  rw [div_pow, mul_pow (factor n), ht2, hk, hρ]
  have h1 : rho x ^ s ≠ 0 := by positivity
  have h2 : ‖x‖ ^ k ≠ 0 := by positivity
  field_simp

variable {ν : Measure B} {P : B → E n} {a : ℝ≥0∞}

private lemma transfer (hp : Measurable P) (h : Law ν P k a) :
    ν.map P ≪ volume := by
  have eq : ν.map P = volume.withDensity
      (fun x : E n => a * ENNReal.ofReal (‖x‖ ^ k)⁻¹) := by
    refine Measure.ext_of_lintegral _ fun q hq => ?_
    rw [lintegral_map hq hp, h q hq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hq,
      ← lintegral_const_mul _ (by fun_prop)]
    simp only [Pi.mul_apply, mul_assoc]
  rw [eq]
  exact withDensity_absolutelyContinuous _ _

private lemma energy [NeZero n] (hp : Measurable P) (h : Law ν P k a)
    (hm : m+k=n) (s : ℝ) (g : Hilbert n) :
    eLpNorm (fun b => mult k s (P b) • g (P b)) 2
      (ν.withDensity fun b => offsetDensity m s ‖P b‖) ^ 2 =
    (a * ENNReal.ofReal ((2*Real.pi)^k)) * ‖g‖ₑ ^ 2 := by
  have mg := (Lp.stronglyMeasurable g).measurable
  have mt : Measurable (mult (n := n) k s) := by unfold mult rho; fun_prop
  have md : Measurable (fun x : E n => offsetDensity m s ‖x‖) := by unfold offsetDensity; fun_prop
  have mf : Measurable (fun b => mult k s (P b) • g (P b)) := (mt.comp hp).smul (mg.comp hp)
  erw [FiberHilbert.square mf.aestronglyMeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (md.comp hp) (mf.enorm.pow_const 2)]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [
    h (fun x => offsetDensity m s ‖x‖ * ‖mult k s x • g x‖ₑ ^ 2)
      (md.mul ((mt.smul mg).enorm.pow_const 2)),
    Lp.enorm_def, FiberHilbert.square mg.aestronglyMeasurable, mul_assoc,
    ← lintegral_const_mul _ (mg.enorm.pow_const 2)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ x : E n ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  rw [enorm_smul, mul_pow, ← mul_assoc (offsetDensity m s ‖x‖), ← mul_assoc, cancel hm s x hx]

private lemma construct [NeZero n] (hp : Measurable P) (h : Law ν P k a)
    (hm : m+k=n) (s : ℝ) (ha : a ≠ ⊤) :
    let μ := ν.withDensity fun b => offsetDensity m s ‖P b‖
    ∃ T : Hilbert n →L[ℂ] Lp ℂ 2 μ,
      (∀ g, ⇑(T g) =ᵐ[μ] fun b => mult k s (P b) • g (P b)) ∧
      ∀ g, ‖T g‖ ^ 2 = (a.toReal * (2*Real.pi)^k) * ‖g‖ ^ 2 := by
  intro μ
  have ac : μ.map P ≪ volume :=
    ((withDensity_absolutelyContinuous ν _).map hp).trans (transfer hp h)
  let F := fun (g : Hilbert n) b => mult k s (P b) • g (P b)
  have mem (g : Hilbert n) : MemLp (F g) 2 μ := by
    have mg := (Lp.stronglyMeasurable g).measurable
    have mf : Measurable (F g) := by unfold F mult rho; fun_prop
    rw [FiberHilbert.finiteSq mf.aestronglyMeasurable, energy hp h hm]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ha.lt_top ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top enorm_lt_top)
  let T := fun g => (mem g).toLp (F g)
  have ht (g) : ⇑(T g) =ᵐ[μ] F g := (mem g).coeFn_toLp
  let L : Hilbert n →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := T
    map_add' := by
      intro g j
      apply Lp.ext
      refine (ht _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add (T g) (T j)).symm)
      filter_upwards [ae_of_ae_map hp.aemeasurable (ac.ae_eq (Lp.coeFn_add g j)), ht g, ht j]
        with b hb hg hj
      simp only [Pi.add_apply, hg, hj, F, hb, smul_add]
    map_smul' := by
      intro z g
      apply Lp.ext
      refine (ht _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul z (T g)).symm)
      filter_upwards [ae_of_ae_map hp.aemeasurable (ac.ae_eq (Lp.coeFn_smul z g)), ht g]
        with b hb hg
      simp only [Pi.smul_apply, hg, F, hb, smul_comm (mult k s (P b)) z] }
  have norm (g) : ‖L g‖ ^ 2 = (a.toReal * (2*Real.pi)^k) * ‖g‖ ^ 2 := by
    have he := congrArg ENNReal.toReal (energy hp h hm s g)
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow, toReal_enorm] at he
    change ‖T g‖ ^ 2 = _
    rw [Lp.norm_def, eLpNorm_congr_ae (ht g)]
    exact he
  refine ⟨L.mkContinuous (Real.sqrt (a.toReal * (2*Real.pi)^k)) ?_, ht, norm⟩
  intro g
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]

private lemma positive_vector (n : ℕ) : ∃ g : Hilbert n, 0 < ‖g‖ := by
  have hp := Metric.measure_ball_pos (volume : Measure (E n)) 0 (show (0:ℝ) < 1 by norm_num)
  have hf : volume (Metric.ball (0 : E n) 1) < ⊤ := measure_ball_lt_top
  refine ⟨indicatorConstLp 2 measurableSet_ball hf.ne (1 : ℂ), ?_⟩
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real]
  have := ENNReal.toReal_pos hp.ne' hf.ne
  rw [norm_one, one_mul]
  exact Real.rpow_pos_of_pos this _

open private A onto formula from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity

private lemma unique {s : ℝ} {e : Hilbert n ≃ SobolevSpace n s}
    (he : Coordinates s e) {μ : Measure B} (U T : Hilbert n → Lp ℂ 2 μ)
    (hu : Continuous U) (ht : Continuous T)
    (h : ∀ (φ : SchwartzTests n) (u : SobolevSpace n s),
      (∀ ψ : SchwartzTests n, u.val ψ = testPairing φ ψ) →
      U (e.symm u) = T (e.symm u)) : U = T := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (E n))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  apply hd.equalizer hu ht
  funext ψ
  obtain ⟨φ,hφ⟩ := onto s ((factor n)⁻¹ • ψ)
  obtain ⟨v,hv,hf⟩ := SobolevDensity.inclusion n s φ
  let u : SobolevSpace n s := ⟨v,_,hf⟩
  have eq : e.symm u = SchwartzMap.toLpCLM ℝ ℂ 2 volume ψ := by
    apply Lp.ext
    refine (he.2.2.1 u _ hf).trans (Filter.EventuallyEq.trans ?_ (ψ.coeFn_toLp 2 volume).symm)
    rw [← formula, hφ]
    exact Filter.Eventually.of_forall fun x => smul_inv_smul₀ (pos n).ne' (ψ x)
  simp only [Function.comp_apply, ← eq]
  exact h φ u hv

private lemma extend [NeZero n] (hp : Measurable P) (h : Law ν P k a)
    (hm : m+k=n) (s : ℝ) (ha : a ≠ ⊤) (ha0 : a ≠ 0)
    (S : SchwartzTests n → B → ℂ)
    (hs : ∀ φ b, S φ b = OffsetFilter.Expected.weighted ((k : ℝ)/2) (fourier φ) (P b)) :
    Extension s (ν.withDensity fun b => offsetDensity m s ‖P b‖) P k
      (a.toReal * (2*Real.pi)^k) S := by
  let μ := ν.withDensity fun b => offsetDensity m s ‖P b‖
  let c := a.toReal * (2*Real.pi)^k
  have hc : 0 < c := mul_pos (ENNReal.toReal_pos ha0 ha) (by positivity)
  obtain ⟨T,ht,hn⟩ := construct hp h hm s ha
  obtain ⟨E',he'⟩ := SobolevCore.core n
  let e := E' s
  obtain ⟨h1,h2,h3,h4,_⟩ := he' s
  have he : Coordinates s e := ⟨h1,h2,h3,h4⟩
  have ac : μ.map P ≪ volume :=
    ((withDensity_absolutelyContinuous ν _).map hp).trans (transfer hp h)
  have spec (u : SobolevSpace n s) (f) (hf : isSobolevRepresentative s u.val f) :
      ⇑(T (e.symm u)) =ᵐ[μ] (OffsetFilter.Expected.weighted ((k : ℝ)/2) f) ∘ P := by
    refine (ht _).trans ?_
    filter_upwards [ae_of_ae_map hp.aemeasurable (ac.ae_eq (h3 u f hf))] with b hb
    change mult k s (P b) • (e.symm u) (P b) = _
    change (e.symm u) (P b) = factor n • rho (P b) ^ s • f (P b) at hb
    rw [hb, smul_smul (factor n), smul_smul, mult,
      div_mul_cancel₀ _ (mul_pos (pos n) (Real.rpow_pos_of_pos
        (show 0 < rho (P b) by unfold rho; positivity) s)).ne']
    rfl
  have inv (g) : ‖g‖ = (Real.sqrt c)⁻¹ * ‖T g‖ := by
    have eq : ‖T g‖ = Real.sqrt c * ‖g‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (T g)), hn, Real.sqrt_mul hc.le,
        Real.sqrt_sq (norm_nonneg g)]
    rw [eq, inv_mul_cancel_left₀ (Real.sqrt_pos.2 hc).ne']
  have anti := T.antilipschitz_of_bound (K := ⟨(Real.sqrt c)⁻¹, by positivity⟩)
    (fun g => (inv g).le)
  have test (φ : SchwartzTests n) : ∃ u : SobolevSpace n s,
      (∀ ψ : SchwartzTests n, u.val ψ = testPairing φ ψ) ∧
      (⇑(T (e.symm u)) =ᵐ[μ] S φ) := by
    obtain ⟨v,hv,hf⟩ := SobolevDensity.inclusion n s φ
    rw [TemperedTransform.forward_apply] at hf
    let u : SobolevSpace n s := ⟨v,_,hf⟩
    exact ⟨u,hv,(spec u _ hf).trans (Filter.Eventually.of_forall fun b => (hs φ b).symm)⟩
  refine ⟨hc,e,T,he,?_,spec,hn,anti.injective,anti.isClosed_range T.uniformContinuous,inv,?_,?_⟩
  · intro φ
    obtain ⟨u,hu,htest⟩ := test φ
    exact ⟨u,hu,htest,by rw [h4]; exact hn _⟩
  · intro C hC
    obtain ⟨g,hg⟩ := positive_vector n
    have hg' : 0 < ‖T g‖ := norm_pos_iff.mpr (fun heq =>
      (norm_pos_iff.mp hg) (anti.injective (heq.trans T.map_zero.symm)))
    exact le_of_mul_le_mul_right ((inv g).symm.le.trans (hC g)) hg'
  · intro U hu hU
    apply unique he U T hu T.continuous
    intro φ u hu'
    obtain ⟨v,hv,hv'⟩ := test φ
    have eq : u = v := Subtype.ext (ContinuousLinearMap.ext fun ψ =>
      (hu' ψ).trans (hv ψ).symm)
    subst u
    exact Lp.ext ((hU φ v hv).trans hv'.symm)

private lemma frameLaw {A : Type} [MeasurableSpace A] {μ : Measure A}
    {V : A → Submodule ℝ (E n)} (hp : Measurable P)
    (e : ∀ w, E m ≃ₗᵢ[ℝ] V w) (T : (A × E m) ≃ᵐ B)
    (he : ∀ w x, P (T (w,x)) = (e w x).val)
    (ht : MeasurePreserving T (μ.prod volume) ν)
    (hl : onSpaces μ m a V) : Law ν P (n-m) a := by
  intro q hq
  have hq' : Measurable (fun b => q (P b)) := hq.comp hp
  rw [← ht.lintegral_comp hq', lintegral_prod (fun z => q (P (T z))) (hq'.comp ht.measurable).aemeasurable]
  refine Eq.trans ?_ (hl.1 q hq).2
  apply lintegral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  simp_rw [he]
  exact (e w).measurePreserving.lintegral_comp (hq.comp measurable_subtype_coe)

theorem planes : Expected.planes := by
  intro d n hd hn W s
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n-d) := ⟨by omega⟩
  let P : planeBundle d n → E n := fun p => p.val.2
  have hp : Measurable P := measurable_subtype_coe.snd
  obtain ⟨e,T,he,ht⟩ := FiberHilbert.frames.1 hd hn W
  have hl := frameLaw hp e T (by intro w x; rw [he]) ht (FiberPolar.offsets hd hn W)
  rw [show n-(n-d)=d by omega] at hl
  have ha := ENNReal.div_ne_top (area_fin (n-d)) (area_pos n)
  have ha0 := (ENNReal.div_pos (area_pos (n-d)) (area_fin n)).ne'
  have hc : (C05_06.constant d n).re =
      (area (n-d) / area n).toReal * (2*Real.pi)^d := by
    rw [mul_comm]
    unfold C05_06.constant
    have eq : (2 * (Real.pi : ℂ)) ^ d = ↑((2 * Real.pi) ^ d) := by simp
    rw [eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hc]
  refine extend hp hl (show n-d+d=n by omega) s ha ha0 planeSpectrum ?_
  intro φ p
  unfold planeSpectrum OffsetFilter.Expected.weighted
  exact congrArg (fun z : ℂ => (↑(‖P p‖ ^ ((d : ℝ)/2) : ℝ) : ℂ) * z)
    (C05_06.result.2.1 hd hn φ p.val.1 ⟨p.val.2,p.property⟩)

theorem lines : Expected.lines := by
  intro n hn s
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n-1) := ⟨by omega⟩
  let P : lineBundle n → E n := fun p => p.val.2
  have hp : Measurable P := measurable_subtype_coe.snd
  obtain ⟨e,T,he,ht⟩ := FiberHilbert.frames.2.1 n hn
  have hl := frameLaw hp e T (by intro w x; rw [he]) ht (FiberPolar.hyperplanes hn)
  rw [show n-(n-1)=1 by omega] at hl
  rw [show 2 * Real.pi * (area (n-1)).toReal =
    (area (n-1)).toReal * (2 * Real.pi)^1 by ring]
  refine extend hp hl (show n-1+1=n by omega) s (area_fin _) (area_pos _) lineSpectrum ?_
  intro φ p
  unfold lineSpectrum OffsetFilter.Expected.weighted
  dsimp only
  rw [Nat.cast_one]
  exact congrArg (fun z : ℂ => (↑(‖P p‖ ^ (1/2 : ℝ) : ℝ) : ℂ) * z)
    (D04_01.slice hn φ p.val.1 ⟨p.val.2,p.property⟩)

theorem radon : Expected.radon := by
  intro n hn s
  have : NeZero n := ⟨by omega⟩
  let : SFinite offsetVolume := by unfold offsetVolume; infer_instance
  let P : Direction n × ℝ → E n := fun p => p.2 • p.1.val
  have hp : Measurable P := by unfold P; fun_prop
  have hl : Law ((surfaceMeasure n).prod offsetVolume) P (n-1) 2 := by
    intro q hq
    rw [lintegral_prod (fun b => q (P b)) (hq.comp hp).aemeasurable]
    exact ((FiberPolar.lines hn).1 q hq).2
  have he (p : Direction n × ℝ) : ‖P p‖ = ‖p.2‖ := by simp [P,norm_smul]
  have hμ : radonSobolevMeasure n s = ((surfaceMeasure n).prod offsetVolume).withDensity
      (fun p => offsetDensity 1 s ‖P p‖) := by simp only [he,radonSobolevMeasure]
  rw [hμ, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num]
  refine extend hp hl (show 1+(n-1)=n by omega) s (by norm_num) (by norm_num) radonSpectrum ?_
  intro φ p
  unfold radonSpectrum OffsetFilter.Expected.weighted
  rw [he]
  exact congrArg (fun z : ℂ => (↑(‖p.2‖ ^ (((n-1 : ℕ) : ℝ)/2) : ℝ) : ℂ) * z)
    (C05_02.slice hn φ p.1 p.2)

end JointExpansions.AN16.FilteredExtension
