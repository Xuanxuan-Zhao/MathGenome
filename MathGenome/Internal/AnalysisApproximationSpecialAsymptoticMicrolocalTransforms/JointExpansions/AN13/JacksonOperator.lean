import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacksonOperator
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacksonMoment
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.PeriodicError
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.IntegralTriangle

noncomputable section
open MeasureTheory
open scoped ENNReal Real ComplexConjugate
namespace JointExpansions.AN13.Periodic
abbrev jacksonOperator := @Specs.JointExpansions.AN13.Periodic.jacksonOperator
variable {K : Type} [RCLike K]

private lemma mp (x : Circle) {j : ℕ} (hj : j ≠ 0) :
    MeasurePreserving (fun t : Circle => x + j • t) haar haar := by
  have h := Measure.measurePreserving_zsmul haar (Int.natCast_ne_zero.mpr hj)
  simpa [Function.comp_def] using (measurePreserving_add_left haar x).comp h

private lemma sumAE {α : Type} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ℕ} {f g : ℕ → α → K} (h : ∀ j ∈ s, f j =ᵐ[μ] g j) :
    (fun t => ∑ j ∈ s, f j t) =ᵐ[μ] fun t => ∑ j ∈ s, g j t := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr h] with t ht
  exact Finset.sum_congr rfl ht

theorem jacksonCongr (r s m : ℕ) (f g : Circle → K) (h : f =ᵐ[haar] g) :
    jacksonOperator r s m f = jacksonOperator r s m g := by
  funext x
  apply integral_congr_ae
  refine Filter.EventuallyEq.smul Filter.EventuallyEq.rfl ?_
  apply sumAE
  intro j hj
  exact Filter.EventuallyEq.smul Filter.EventuallyEq.rfl
    ((mp x (Finset.mem_erase.mp hj).1).quasiMeasurePreserving.ae_eq_comp h)

private lemma phase (k : ℤ) (t y : Circle) :
    mode k (t+y) = mode k t * mode k y := by
  simp only [mode, P102.Periodic.mode, fourier_apply, smul_add, AddCircle.toCircle_add,
    _root_.Circle.coe_mul]

private def avg (j : ℕ) (f : Circle → ℂ) (a : C(Circle, ℂ)) (x : Circle) :=
  ∫ t, a t * f (x + j • t) ∂haar

private lemma avgMode {j n : ℕ} (hj : j ≠ 0) (f : Circle → ℂ)
    (k : ℤ) (hk : k ∈ Set.Icc (-(n : ℤ)) n) :
    ∃ g ∈ complexTrigDegree n, ⇑g = avg j f (mode k) := by
  have shift (x y : Circle) :
      mode k y * avg j f (mode k) (x + j • y) = avg j f (mode k) x := by
    unfold avg
    rw [← integral_const_mul, ← integral_add_right_eq_self
      (fun t : Circle => mode k t * f (x + j • t)) y]
    apply integral_congr_ae
    filter_upwards with t
    rw [phase, smul_add, add_right_comm x, add_assoc]
    ring
  by_cases hd : (j : ℤ) ∣ k
  · obtain ⟨l,rfl⟩ := hd
    have hl : -l ∈ Set.Icc (-(n : ℤ)) n := by
      rw [Set.mem_Icc] at hk ⊢
      have hj' : (1 : ℤ) ≤ j := by omega
      constructor <;> by_contra! h <;> nlinarith
    refine ⟨avg j f (mode (j*l)) 0 • mode (-l),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hl, rfl⟩), ?_⟩
    funext x
    obtain ⟨y,hy⟩ := DivisibleBy.surjective_smul Circle ℤ (Int.natCast_ne_zero.mpr hj) x
    simp only [natCast_zsmul] at hy
    change avg j f (mode (j*l)) 0 * mode (-l) x = avg j f (mode (j*l)) x
    rw [← hy, ← shift 0 y, zero_add, mul_assoc]
    have e : mode ((j : ℤ)*l) y = mode l (j • y) := by
      simp only [mode, P102.Periodic.mode, fourier_apply, mul_comm (j : ℤ),
        mul_smul, natCast_zsmul]
    rw [e, mul_left_comm]
    simp only [mode, P102.Periodic.mode, ← fourier_add, add_neg_cancel, fourier_zero, mul_one]
  · let y : Circle := ↑((2*π)/(j : ℝ))
    have ho : addOrderOf y = j := AddCircle.addOrderOf_period_div (Nat.pos_of_ne_zero hj)
    have hy : j • y = 0 := ho ▸ addOrderOf_nsmul_eq_zero y
    have hn : mode k y ≠ 1 := by
      intro he
      apply hd
      rw [← ho, addOrderOf_dvd_iff_zsmul_eq_zero]
      apply AddCircle.injective_toCircle (by positivity : 2*π ≠ 0)
      apply Subtype.ext
      rw [AddCircle.toCircle_zero]
      exact he
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    funext x
    have h := shift x y
    rw [hy, add_zero] at h
    symm
    by_contra hne
    exact hn ((mul_eq_right₀ hne).mp h)

private lemma avgInt {j : ℕ} (hj : j ≠ 0) {f : Circle → ℂ} (hf : Integrable f haar)
    (a : C(Circle, ℂ)) (x : Circle) :
    Integrable (fun t => a t * f (x + j • t)) haar :=
  by
    have h : Integrable (fun t => f (x + j • t)) haar := (mp x hj).integrable_comp_of_integrable hf
    simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using h.smul_of_top_right (a.memLp haar ℂ)

private lemma avgPoly {j n : ℕ} (hj : j ≠ 0) {f : Circle → ℂ} (hf : Integrable f haar)
    {a : C(Circle, ℂ)} (ha : a ∈ complexTrigDegree n) :
    ∃ g ∈ complexTrigDegree n, ⇑g = avg j f a := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨k,hk,rfl⟩ := ha
    exact avgMode hj f k hk
  | zero => exact ⟨0, Submodule.zero_mem _, by ext; simp [avg]⟩
  | add a b _ _ ia ib =>
    obtain ⟨g,hg,eg⟩ := ia
    obtain ⟨h,hh,eh⟩ := ib
    refine ⟨g+h, Submodule.add_mem _ hg hh, ?_⟩
    funext x
    simp only [ContinuousMap.coe_add, Pi.add_apply, eg, eh, avg, add_mul]
    exact (integral_add (avgInt hj hf a x) (avgInt hj hf b x)).symm
  | smul c a _ ia =>
    obtain ⟨g,hg,eg⟩ := ia
    refine ⟨c • g, Submodule.smul_mem _ _ hg, ?_⟩
    funext x
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, eg, avg, mul_assoc,
      integral_const_mul]

private lemma realPart {n : ℕ} {a : C(Circle, ℂ)} (ha : a ∈ complexTrigDegree n) :
    ∀ c : ℂ, ∃ b ∈ realTrigDegree n, ∀ x, b x = (c * a x).re := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨k,hk,rfl⟩ := ha
    intro c
    by_cases h : k = 0
    · subst k
      exact ⟨c.re • 1, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)),
        fun x => by simp [mode, P102.Periodic.mode, fourier_zero]⟩
    have hn : k.natAbs ∈ Set.Icc 1 n := by
      rw [Set.mem_Icc] at hk ⊢
      omega
    have hc : cosMode k.natAbs ∈ realTrigDegree n :=
      Submodule.subset_span (Or.inr (Or.inl ⟨_,hn,rfl⟩))
    have hs : sinMode k.natAbs ∈ realTrigDegree n :=
      Submodule.subset_span (Or.inr (Or.inr ⟨_,hn,rfl⟩))
    rcases lt_or_gt_of_ne h with hl|hl
    · refine ⟨_, Submodule.add_mem _ (Submodule.smul_mem _ c.re hc)
        (Submodule.smul_mem _ c.im hs), fun x => ?_⟩
      change c.re * (mode k.natAbs x).re + c.im * (mode k.natAbs x).im = _
      rw [show (k.natAbs : ℤ) = -k by omega]
      simp [mode, P102.Periodic.mode, fourier_neg, Complex.mul_re, sub_eq_add_neg]
    · refine ⟨_, Submodule.sub_mem _ (Submodule.smul_mem _ c.re hc)
        (Submodule.smul_mem _ c.im hs), fun x => ?_⟩
      change c.re * (mode k.natAbs x).re - c.im * (mode k.natAbs x).im = _
      rw [show (k.natAbs : ℤ) = k by omega, Complex.mul_re]
  | zero => exact fun c => ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ia ib =>
    intro c
    obtain ⟨u,hu,eu⟩ := ia c
    obtain ⟨v,hv,ev⟩ := ib c
    exact ⟨_, Submodule.add_mem _ hu hv, fun x => by simp [eu,ev,mul_add]⟩
  | smul d a _ ia =>
    intro c
    simpa [mul_assoc] using ia (c*d)

private def weight (r j : ℕ) := (-1 : ℝ)^j * r.choose j

theorem jacksonPoly : Specs.JointExpansions.AN13.Periodic.jacksonPoly := by
  intro r s m hr hs hm
  obtain ⟨_,_,H⟩ := jacksonMoment r s hr hs
  obtain ⟨_,_,_,⟨a,ha,ea⟩,_⟩ := H m hm
  let S := (Finset.range (r+1)).erase 0
  suffices hp : ∀ f : Circle → ℂ, Integrable f haar →
      ∃ g ∈ complexTrigDegree (s*(m-1)), ⇑g = jacksonOperator r s m f by
    refine ⟨hp, fun f hf => ?_⟩
    obtain ⟨g,hg,eg⟩ := hp (fun x => (f x : ℂ)) hf.ofReal
    obtain ⟨b,hb,eb⟩ := realPart hg 1
    refine ⟨b,hb,?_⟩
    funext x
    rw [eb, one_mul, eg]
    suffices e : jacksonOperator r s m (fun y => (f y : ℂ)) x =
        Complex.ofReal (jacksonOperator r s m f x) by rw [e, Complex.ofReal_re]
    unfold jacksonOperator Specs.JointExpansions.AN13.Periodic.jacksonOperator
    rw [← integral_complex_ofReal]
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
  intro f hf
  have he (j : ℕ) (hj : j ∈ S) := avgPoly (Finset.mem_erase.mp hj).1 hf ha
  choose! g hg eg using he
  refine ⟨_, Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ ((-weight r j : ℝ) : ℂ)
    (hg j hj), ?_⟩
  funext x
  rw [ContinuousMap.sum_apply]
  have hi (j : ℕ) (hj : j ∈ S) :=
    (avgInt (Finset.mem_erase.mp hj).1 hf a x).const_mul ((-weight r j : ℝ) : ℂ)
  trans ∫ t, ∑ j ∈ S, ((-weight r j : ℝ) : ℂ) * (a t * f (x + j • t)) ∂haar
  · rw [integral_finsetSum S hi]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ContinuousMap.smul_apply, eg j hj, smul_eq_mul, integral_const_mul]
    rfl
  · apply integral_congr_ae
    filter_upwards with t
    simp only [ea, Complex.real_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_left_comm _ _ _

private lemma expansion {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
    [NormedSpace ℝ E] (T : Module.End K E) (r : ℕ) (f : E) :
    ((1-T)^r : Module.End K E) f =
      ∑ j ∈ Finset.range (r+1), weight r j • (T^j) f := by
  have h (j : ℕ) (v : E) : ((-T)^j) v = (-1 : ℝ)^j • (T^j) v := by
    induction j generalizing v with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih,
        LinearMap.neg_apply, map_neg, smul_neg, mul_neg_one, neg_smul]
  rw [show 1-T = -T+1 by abel, (Commute.one_right (-T)).add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply, h, map_nsmul,
    weight, mul_smul, Nat.cast_smul_eq_nsmul]

private lemma signNorm {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
    (T : Module.End K E) (r : ℕ) (f : E) :
    ‖((1-T)^r : Module.End K E) f‖ = ‖((T-1)^r : Module.End K E) f‖ := by
  rw [← neg_sub T 1, neg_pow]
  rcases Nat.even_or_odd r with h|h
  · rw [h.neg_one_pow, one_mul]
  · rw [h.neg_one_pow, neg_one_mul, LinearMap.neg_apply, norm_neg]

private def err (r s m : ℕ) (f : Circle → K) (x t : Circle) :=
  jacksonKernel s m t • ∑ j ∈ Finset.range (r+1), weight r j • f (x + j • t)

private lemma contJ (s m : ℕ) : Continuous (jacksonKernel s m) := by
  unfold jacksonKernel Specs.JointExpansions.AN13.Periodic.jacksonKernel
    Specs.JointExpansions.AN13.Periodic.jacksonQ
  exact ((continuous_finsetSum (Finset.range m) fun k _ => (mode k).continuous).norm.pow (2*s)).div_const _

private lemma intSmul {v : Circle → K} (hv : Integrable v haar) (a : C(Circle, ℝ)) :
    Integrable (fun t => a t • v t) haar := by
  have h := hv.smul_of_top_right (a.memLp haar ℝ)
  exact h.congr (Filter.Eventually.of_forall fun t => rfl)

private lemma errorEq {r s m : ℕ} (mass : (∫ t, jacksonKernel s m t ∂haar) = 1)
    {f : Circle → K} (hf : Integrable f haar) (x : Circle) :
    (∫ t, err r s m f x t ∂haar) = f x - jacksonOperator r s m f x := by
  let S := (Finset.range (r+1)).erase 0
  let b (t : Circle) := ∑ j ∈ S, -weight r j • f (x + j • t)
  have hi : Integrable b haar := by
    apply integrable_finsetSum
    intro j hj
    have h : Integrable (fun t => f (x+j • t)) haar := (mp x (Finset.mem_erase.mp hj).1).integrable_comp_of_integrable hf
    exact h.smul (-weight r j)
  let a : C(Circle, ℝ) := ⟨_,contJ s m⟩
  have h1 : Integrable (fun t => a t • f x) haar := intSmul (integrable_const _) a
  have h2 : Integrable (fun t => a t • b t) haar := intSmul hi a
  trans ∫ t, a t • f x - a t • b t ∂haar
  · apply integral_congr_ae
    filter_upwards with t
    unfold err
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ r))]
    simp only [b, neg_smul, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add,
      weight, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_smul,
      add_zero, one_smul, smul_add]
    rfl
  · rw [integral_sub h1 h2, integral_smul_const]
    change (∫ t, jacksonKernel s m t ∂haar) • f x - _ = _
    rw [mass, one_smul]
    rfl

private lemma lift_eq (t : Circle) : ((Quotient.out t : ℝ) : Circle) = t :=
  Quotient.out_eq t

private lemma powSup (t : Circle) (j : ℕ) (f : XSup K) (x : Circle) :
    ((translateSup (Quotient.out t))^j) f x = f (x + j • t) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, translateSup_apply, lift_eq, ih,
      succ_nsmul, add_right_comm, add_assoc]

theorem jacksonSup : Specs.JointExpansions.AN13.Periodic.jacksonSup := by
  intro K _ r s m hr hs hm f g eg
  obtain ⟨_,_,H⟩ := jacksonMoment r s hr hs
  obtain ⟨_,hn,mass,_⟩ := H m hm
  let A : C(Circle × Circle, K) := ⟨fun z => err r s m f z.2 z.1, by
    unfold err
    apply ((contJ s m).comp continuous_fst).smul
    apply continuous_finsetSum
    intro j _
    exact continuous_const.smul (f.continuous.comp (continuous_snd.add (continuous_fst.nsmul j)))⟩
  obtain ⟨_,he,hb⟩ := integralTriangleSup haar A
  have hf : Integrable (⇑f) haar := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have e : f-g = ∫ t, A.curry t ∂haar := by
    ext x
    rw [he, ContinuousMap.sub_apply, eg]
    exact (errorEq mass hf x).symm
  rw [e]
  refine hb.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  let T : Module.End K (XSup K) := translateSup (Quotient.out t)
  have et : A.curry t = jacksonKernel s m t • ((1-T)^r : Module.End K (XSup K)) f := by
    ext x
    rw [expansion, ContinuousMap.smul_apply, ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply, T, powSup]
    rfl
  dsimp only
  rw [et, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn t), signNorm]
  rfl

variable (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] [ht : Fact (p < ∞)]

private lemma powLp (t : Circle) (j : ℕ) (f : XLp K p) :
    ((translateLp p (Quotient.out t))^j) f =ᵐ[haar] fun x => f (x + j • t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine (translateLp_ae _ _ _).trans ?_
    rw [lift_eq]
    filter_upwards [(measurePreserving_add_right haar t).quasiMeasurePreserving.ae_eq_comp ih]
      with x hx
    simp only [Function.comp_apply] at hx
    rw [hx, succ_nsmul, add_right_comm, add_assoc]

private lemma errLp (t : Circle) (r s m : ℕ) (f : XLp K p) :
    (jacksonKernel s m t • ((1-translateLp p (Quotient.out t))^r :
      Module.End K (XLp K p)) f : XLp K p) =ᵐ[haar] fun x => err r s m f x t := by
  rw [expansion]
  refine (Lp.coeFn_smul _ _).trans (Filter.EventuallyEq.smul Filter.EventuallyEq.rfl ?_)
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun x => Finset.sum_apply x _ _)) ?_
  apply sumAE
  intro j _
  exact (Lp.coeFn_smul _ _).trans (Filter.EventuallyEq.smul Filter.EventuallyEq.rfl
    (powLp p t j f))

private lemma boundOp {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
    (T : Module.End K E) (iso : ∀ v, ‖T v‖ = ‖v‖) (r : ℕ) (f : E) :
    ‖((T-1)^r : Module.End K E) f‖ ≤ 2^r * ‖f‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [iso, pow_succ]
    linarith

private lemma triangleReal [MeasurableSpace K] [BorelSpace K]
    (A : Circle × Circle → K) (hA : Measurable A)
    (v : XLp K p) (hv : v =ᵐ[haar] fun x => ∫ t, A (x,t) ∂haar)
    (b : Circle → ℝ) (hb : Integrable b haar)
    (h : ∀ t, eLpNorm (fun x => A (x,t)) p haar ≤ ENNReal.ofReal (b t)) :
    ‖v‖ ≤ ∫ t, (eLpNorm (fun x => A (x,t)) p haar).toReal ∂haar := by
  have ht' := ht.out.ne
  have hp' : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp.out)
  have hfin : (∫⁻ t, eLpNorm (fun x => A (x,t)) p haar ∂haar) < ∞ :=
    (lintegral_mono h).trans_lt hb.lintegral_lt_top
  have he : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal ht'
  have hp1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono ht' hp.out
  have m := integralTriangle haar haar p.toReal hp1 A hA
  rw [he] at m
  have hm : Measurable (fun t => eLpNorm (fun x => A (x,t)) p haar) := by
    have hs (t : Circle) := (hA.comp (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable (μ := haar)
    simp_rw [fun t => eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ht' (show
      AEStronglyMeasurable (fun x => A (x,t)) haar from hs t)]
    exact (hA.enorm.pow_const _).lintegral_prod_left'.pow_const _
  rw [Lp.norm_def, eLpNorm_congr_ae hv,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hm.ennreal_toReal.aestronglyMeasurable]
  have e (t : Circle) := ENNReal.ofReal_toReal (lt_of_le_of_lt (h t) ENNReal.ofReal_lt_top).ne
  simp_rw [e]
  exact ENNReal.toReal_mono hfin.ne (m hfin).2.2

private lemma size (t : Circle) (r s m : ℕ) (f : XLp K p) (hn : 0 ≤ jacksonKernel s m t) :
    eLpNorm (fun x => err r s m f x t) p haar =
      ENNReal.ofReal (jacksonKernel s m t * ‖differenceLp p r (Quotient.out t) f‖) := by
  rw [← eLpNorm_congr_ae (errLp p t r s m f), ← Lp.enorm_def, ← ofReal_norm,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, signNorm]
  rfl

private lemma isoLp (h : ℝ) (v : XLp K p) : ‖translateLp p h v‖ = ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (translateLp_ae p h v)]
  congr 1
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable v)
    (measurePreserving_add_right haar (h : Circle))

theorem jacksonLp : Specs.JointExpansions.AN13.Periodic.jacksonLp := by
  intro K _ p hp ht r s m hr hs hm f g eg
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  obtain ⟨_,_,H⟩ := jacksonMoment r s hr hs
  obtain ⟨_,hn,mass,_⟩ := H m hm
  let A (z : Circle × Circle) := err r s m f z.1 z.2
  have hA : Measurable A := by
    unfold A err
    apply ((contJ s m).measurable.comp measurable_snd).smul
    apply Finset.measurable_fun_sum
    intro j _
    exact measurable_const.smul ((Lp.stronglyMeasurable f).measurable.comp
      (continuous_fst.add (continuous_snd.nsmul j)).measurable)
  have hf : Integrable (⇑f) haar := (Lp.memLp f).integrable hp.out
  have hv : (f - ContinuousMap.toLp p haar K g : XLp K p) =ᵐ[haar]
      fun x => ∫ t, A (x,t) ∂haar := by
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := K) haar g] with x hx
    rw [Pi.sub_apply, hx, eg]
    exact (errorEq mass hf x).symm
  let b (t : Circle) := jacksonKernel s m t * (2^r * ‖f‖)
  have hb : Integrable b haar :=
    ((contJ s m).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (triangleReal p A hA _ hv b hb ?_).trans_eq ?_
  · intro t
    unfold A
    rw [size p t r s m f (hn t)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (boundOp _ (isoLp p (K := K) (Quotient.out t)) r f) (hn t))
  · apply integral_congr_ae
    filter_upwards with t
    unfold A
    rw [size p t r s m f (hn t), ENNReal.toReal_ofReal (mul_nonneg (hn t) (norm_nonneg _))]

end JointExpansions.AN13.Periodic
