import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.LocalWeights
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.VerticalIntegral

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace JointExpansions.AN16

private lemma normLimit {J : ℝ → ℝ → ℂ} {g : ℝ → ℂ} (hg : Integrable g)
    (h : RecoversL1 J g) :
    Tendsto (fun ε => eLpNorm (J ε - g) 1 volume) (𝓝[>] 0) (𝓝 0) := by
  have ht := (ENNReal.tendsto_ofReal h.2)
  rw [ENNReal.ofReal_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi := (h.1 ε hε).sub hg
  change ENNReal.ofReal (∫ u, ‖(J ε - g) u‖) = _
  rw [integral_norm_eq_lintegral_enorm hi.1, ← eLpNorm_one_eq_lintegral_enorm hi.1,
    ENNReal.ofReal_toReal (memLp_one_iff_integrable.mpr hi).ne]

private lemma uniqueFourier {g h : ℝ → ℂ} (hg : Integrable g) (hh : Integrable h)
    (eq : lineFourier g = lineFourier h) : g =ᵐ[volume] h := by
  have e : abelInverse g hg = abelInverse h hh := by
    funext ε u
    simp only [abelInverse, eq]
  have H := normLimit hg (fourierRecovery g hg).1
  rw [e] at H
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero H)
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (normLimit hh (fourierRecovery h hh).1))

private lemma lineEq (g : ℝ → ℂ) : fourier g = lineFourier g := by
  funext ξ
  simp only [fourier, lineFourier, Complex.ofReal_mul, mul_assoc]

private lemma vertical (c : ℝ) (F : ℂ → ℂ) (h : Integrable (onLine c F)) (y : ℝ) :
    Integrable (onLine c (fun s => Complex.exp (s * y) * F s)) ∧
    verticalValue c F y = Real.exp (c*y) • lineInverse (onLine c F) y := by
  let A := fun τ : ℝ => Complex.exp (Complex.I * ↑(y * τ)) * onLine c F τ
  have eq : onLine c (fun s => Complex.exp (s * y) * F s) =
      fun τ => (Real.exp (c*y) : ℂ) * A τ := by
    funext τ
    simp only [onLine, A, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have hi : Integrable A := by
    refine h.norm.mono' (AEStronglyMeasurable.mul
      (show Continuous (fun τ : ℝ => Complex.exp (Complex.I * ↑(y * τ))) by
        fun_prop).aestronglyMeasurable h.1) ?_
    filter_upwards with τ
    simp only [A, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]
  refine ⟨eq.symm ▸ hi.const_mul _, ?_⟩
  change (2 * (Real.pi : ℂ))⁻¹ *
    (∫ τ, onLine c (fun s => Complex.exp (s * y) * F s) τ) = _
  rw [eq, integral_const_mul, Complex.real_smul, lineInverse, mul_left_comm]

private def pull (c : ℝ) (y u : ℝ → ℝ) (J : ℝ → ℂ) (x : ℝ) :=
  Real.exp (c*y x) • J (u x)

private lemma transfer (c : ℝ) (f g : ℝ → ℂ) (F : ℂ → ℂ)
    (r u : ℝ → ℝ) (μ : Measure ℝ) (mem : (ℝ → ℂ) → Prop) (N : (ℝ → ℂ) → ℝ≥0∞)
    (hr : r = id ∨ r = Neg.neg) (hg : Integrable g)
    (hF : onLine c F = lineFourier g ∘ r)
    (hm : ∀ J, Integrable J → mem (pull c (r ∘ u) u J))
    (hn : ∀ J, N (pull c (r ∘ u) u J - f) ≤ eLpNorm (J - g) 1 volume)
    (ha : ∀ J, J =ᵐ[volume] g → pull c (r ∘ u) u J =ᵐ[μ] f)
    (hp : ∀ x ℓ, HasPositiveLebesgueValue f x ℓ →
      HasLebesgueValue g (u x) (Real.exp (-(c * r (u x))) • ℓ)) :
    AbsoluteLineRecovery c f F (r ∘ u) μ mem N := by
  have changeInt (A : ℝ → ℂ) : (∫ t, A (r t)) = ∫ t, A t := by
    rcases hr with rfl | rfl
    · rfl
    · exact integral_neg_eq_self A volume
  have changeMem (A : ℝ → ℂ) (h : Integrable A) : Integrable (A ∘ r) := by
    rcases hr with rfl | rfl
    · exact h
    · exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable h
  have phase (x t : ℝ) : r (u x) * t = u x * r t := by
    rcases hr with rfl | rfl <;> simp
  have cancel (x : ℝ) (ℓ : ℂ) :
      Real.exp (c*r (u x)) • Real.exp (-(c*r (u x))) • ℓ = ℓ := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  obtain ⟨a,b,p,q,_⟩ := fourierRecovery g hg
  constructor
  · intro m h
    let A := fun ε v (t : ℝ) =>
      Complex.exp (Complex.I * ↑(v * t : ℝ)) * (m ε t : ℂ) * lineFourier g t
    let J := fun ε v => (2 * (Real.pi : ℂ))⁻¹ * ∫ t, A ε v t
    have data : RecoversL1 J g ∧
        (∀ ε, 0 < ε → ∀ v, Integrable (A ε v)) ∧
        ∀ v ℓ, HasLebesgueValue g v ℓ → Tendsto (fun ε => J ε v) (𝓝[>] 0) (𝓝 ℓ) := by
      rcases h with rfl | rfl
      · exact ⟨a, fun ε he v => (DampedKernels.abelDamping.2 g hg ε he v).1,
          fun v l hl => (p v l hl).1⟩
      · exact ⟨b, fun ε he v => (DampedKernels.gaussianDamping.2 g hg ε he v).1,
          fun v l hl => (p v l hl).2⟩
    have even (ε t : ℝ) : m ε (r t) = m ε t := by
      rcases hr with rfl | rfl
      · rfl
      · rcases h with rfl | rfl <;> simp
    have integrand (ε x : ℝ) :
        (fun t : ℝ => Complex.exp (Complex.I * ↑((r ∘ u) x * t)) *
          (m ε t : ℂ) * onLine c F t) = A ε (u x) ∘ r := by
      funext t
      simp only [A, Function.comp_apply, phase, even, hF]
    have eq (ε : ℝ) : (fun x => regularizedLine c F m ε ((r ∘ u) x)) =
        pull c (r ∘ u) u (J ε) := by
      funext x
      unfold regularizedLine
      rw [integrand]
      exact congrArg (fun z => Real.exp (c * (r ∘ u) x) • ((2 * (Real.pi : ℂ))⁻¹ * z))
        (changeInt (A ε (u x)))
    dsimp only
    refine ⟨fun ε he => ⟨by rw [eq]; exact hm _ (data.1.1 ε he), fun x _ => ?_⟩,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (normLimit hg data.1)
        (Eventually.of_forall fun _ => zero_le) ?_, ?_⟩
    · rw [integrand]
      exact changeMem _ (data.2.1 ε he _)
    · exact Eventually.of_forall fun ε => by rw [eq]; exact hn _
    · intro x ℓ hl
      have H := (data.2.2 _ _ (hp x ℓ hl)).const_smul (Real.exp (c*r (u x)))
      rw [cancel] at H
      exact H.congr fun ε => (congrFun (eq ε) x).symm
  · intro hi
    have hi' := changeMem _ hi
    rw [hF, Function.comp_assoc, show r ∘ r = id by
      rcases hr with rfl | rfl <;> ext <;> simp, Function.comp_id] at hi'
    have eq : (fun x => verticalValue c F ((r ∘ u) x)) =
        pull c (r ∘ u) u (lineInverse (lineFourier g)) := by
      funext x
      rw [(vertical c F hi _).2, pull, lineInverse, lineInverse, hF]
      simp only [Function.comp_apply, phase]
      rw [changeInt (fun t => Complex.exp (Complex.I * ↑(u x * t)) * lineFourier g t)]
    refine ⟨fun x _ => vertical c F hi _, eq ▸ ?_, ?_⟩
    · exact ha _ (q hi').1
    · intro x ℓ hl
      rw [congrFun eq x, pull, (q hi').2 _ _ (hp x ℓ hl)]
      exact cancel x ℓ

private lemma undoExp (a : ℝ) (z : ℂ) : Real.exp a • Real.exp (-a) • z = z := by
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

private lemma undoExp' (a : ℝ) (z : ℂ) : Real.exp (-a) • Real.exp a • z = z := by
  rw [smul_comm, undoExp]

theorem absoluteLines : Expected.absoluteLines := by
  intro c f
  constructor
  · intro hf
    let W := fun h : ℝ → ℂ => (Ioi (0 : ℝ)).indicator (laplaceWeight c h)
    have int (h) (hh : LaplaceMem c 1 h) : Integrable (W h) :=
      memLp_one_iff_integrable.mp ((zeroExtension c 1 h).trans_lt hh.2.2.2)
    have line (h) (hh : LaplaceMem c 1 h) : onLine c (laplace h) = lineFourier (W h) := by
      funext τ
      exact (laplaceFourierLine c τ h hh).trans (congrFun (lineEq _) τ)
    have inv (h) (J : ℝ → ℂ) (e : J =ᵐ[volume] W h) :
        pull c (id ∘ id) id J =ᵐ[halfLine] h := by
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      filter_upwards [e] with t ht
      intro hpos
      simp only [pull, Function.comp_apply, id_eq, ht, W, indicator_of_mem hpos,
        laplaceWeight, neg_mul, undoExp]
    have wt (J : ℝ → ℂ) : laplaceWeight c (pull c (id ∘ id) id J) = J := by
      funext t
      simp only [laplaceWeight, pull, Function.comp_apply, id_eq, neg_mul, undoExp']
    constructor
    · refine transfer c f (W f) (laplace f) id id halfLine _ _ (.inl rfl) (int f hf)
        (line f hf) ?_ ?_ (inv f) ?_
      · intro J hJ
        refine ⟨le_rfl, ENNReal.one_lt_top, ?_, ?_⟩
        · exact (show Measurable (fun t : ℝ => Real.exp (c*t)) by fun_prop).aestronglyMeasurable.smul
            hJ.1.restrict
        · rw [laplaceNorm, wt]
          exact (eLpNorm_mono_measure J Measure.restrict_le_self).trans_lt
            (memLp_one_iff_integrable.mpr hJ)
      · intro J
        unfold laplaceNorm
        refine le_trans (le_of_eq (eLpNorm_congr_ae (g := J - W f) ?_))
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [W, indicator_of_mem ht, Pi.sub_apply, laplaceWeight, smul_sub, pull,
          Function.comp_apply, id_eq, neg_mul, undoExp']
      · intro x ℓ hl
        simpa only [id_eq, neg_mul] using laplaceLebesgueValue c x f ℓ hf hl
    · intro h hh he
      rw [line f hf, line h hh] at he
      exact (inv f _ (uniqueFourier (int f hf) (int h hh) he).symm).symm.trans
        (inv h _ EventuallyEq.rfl)
  · intro hf
    let W := fun (h : ℝ → ℂ) (u : ℝ) => Real.exp (c*u) • h (Real.exp u)
    have int (h) (hh : MellinMem c 1 h) : Integrable (W h) :=
      memLp_one_iff_integrable.mp ((logSubstitution c 1 h).trans_lt hh.2.2.2)
    have line (h) (hh : MellinMem c 1 h) :
        onLine c (mellinTransform h) = lineFourier (W h) ∘ Neg.neg := by
      funext τ
      exact (mellinFourierLine c τ h hh).trans (congrFun (lineEq _) (-τ))
    let V := pull c (Neg.neg ∘ Real.log) Real.log
    have inv (h) (J : ℝ → ℂ) (e : J =ᵐ[volume] W h) : V J =ᵐ[logMeasure] h := by
      apply (coordinateMeasures.2.2 _).1.mpr
      filter_upwards [e] with u hu
      simp only [V, pull, Function.comp_apply, Real.log_exp, hu, W, mul_neg, undoExp']
    have wt (J : ℝ → ℂ) : W (V J) = J := by
      funext u
      simp only [W, V, pull, Function.comp_apply, Real.log_exp, mul_neg, undoExp]
    constructor
    · refine transfer c f (W f) (mellinTransform f) Neg.neg Real.log logMeasure _ _
        (.inr rfl) (int f hf) (line f hf) ?_ ?_ (inv f) ?_
      · intro J hJ
        refine ⟨le_rfl, ENNReal.one_lt_top, ?_, ?_⟩
        · have mp : MeasurePreserving Real.log logMeasure volume :=
            ⟨Real.measurable_log, coordinateMeasures.2.1⟩
          exact (show Measurable (fun x : ℝ => Real.exp (c * -Real.log x)) by
            fun_prop).aestronglyMeasurable.smul (mp.integrable_comp_of_integrable hJ).1
        · rw [← logSubstitution]
          change eLpNorm (W (V J)) 1 volume < ∞
          rw [wt]
          exact memLp_one_iff_integrable.mpr hJ
      · intro J
        rw [← logSubstitution]
        have e : W (V J - f) = J - W f := by
          funext u
          exact (smul_sub _ _ _).trans (congrArg (· - W f u) (congrFun (wt J) u))
        exact le_of_eq (congrArg (fun h => eLpNorm h 1 volume) e)
      · intro x ℓ hl
        simp only [mul_neg, neg_neg]
        exact mellinLebesgueValue c x f ℓ hf hl
    · intro h hh he
      rw [line f hf, line h hh] at he
      have e : lineFourier (W f) = lineFourier (W h) := by
        funext t
        simpa using congrFun he (-t)
      exact (inv f _ (uniqueFourier (int f hf) (int h hh) e).symm).symm.trans
        (inv h _ EventuallyEq.rfl)

end JointExpansions.AN16
