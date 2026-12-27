import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PhaseDecay
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionConvolution
import MathGenome.Internal.FourierSobolev.P102.U4.RegularDerivatives

/-! Write p = (1/t, η/t, ξ/t) with t = 1 + ‖η‖ + ‖ξ‖. On the compact closure
of these parameters the sum of the first component and the squared normalized
gradient is positive, including at the limiting directions. Multiplication by t
therefore splits into a zeroth order term and coordinate derivatives of the wave.
After transposition, keep derivatives of the test as coordinate words and absorb
the remaining factors into jointly smooth amplitudes. Compactness bounds each
such amplitude uniformly at the end of the induction. -/

noncomputable section
open TopologicalSpace MeasureTheory P102.U4 Filter
open scoped ContDiff RealInnerProductSpace Topology
namespace JointAnalysis.AN11
set_option backward.isDefEq.respectTransparency false
variable {d m : ℕ}
private abbrev Par (d m : ℕ) := ℝ × Space m × Space d
private def wave (F : Space d → Space m) (p : Par d m) (t : ℝ) (x : Space d) :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ↑(⟪F x, p.2.1⟫ - ⟪x, p.2.2⟫ : ℝ))
private def gradC (F : Space d → Space m) (i : Fin d) (p : Par d m) (x : Space d) :=
  ⟪fderiv ℝ F x (coordinateVector d i), p.2.1⟫ - ⟪coordinateVector d i, p.2.2⟫
private def den (F : Space d → Space m) (p : Par d m) (x : Space d) :=
  p.1 + ∑ i, gradC F i p x ^ 2
variable {F : Space d → Space m} {x : Space d} {p : Par d m}
private lemma den_eq (F : Space d → Space m) (p : Par d m) (x : Space d) :
    den F p x = p.1 + ‖(fderiv ℝ F x).adjoint p.2.1 - p.2.2‖ ^ 2 := by
  unfold den
  congr 1
  rw [← real_inner_self_eq_norm_sq, ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (EuclideanSpace.basisFun (Fin d) ℝ i) _, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right, sq]
  rfl

private lemma grad_smooth (h : ContDiffAt ℝ ∞ F x) (i : Fin d) (p : Par d m) :
    ContDiffAt ℝ ∞ (Function.uncurry (gradC F i)) (p,x) := by
  have a : ContDiffAt ℝ ∞ (fun z : Par d m × Space d => fderiv ℝ F z.2) (p,x) :=
    (h.fderiv_right (by simp)).comp _ contDiffAt_snd
  exact ((a.clm_apply contDiffAt_const).inner ℝ contDiffAt_fst.snd.fst).sub
    (contDiffAt_const.inner ℝ contDiffAt_fst.snd.snd)

private lemma wave_deriv (h : ContDiffAt ℝ ∞ F x) (i : Fin d) (p : Par d m) (t : ℝ) :
    fderiv ℝ (wave F p t) x (coordinateVector d i) =
    wave F p t x * (2 * Real.pi * Complex.I * t * gradC F i p x) := by
  have a := ((h.differentiableAt (by simp)).hasFDerivAt.inner ℝ
    (hasFDerivAt_const p.2.1 x)).sub
    ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const p.2.2 x))
  have e := ((Complex.ofRealCLM.hasFDerivAt.comp x a).const_mul
    (2 * Real.pi * Complex.I * (t : ℂ))).cexp
  rw [show fderiv ℝ (wave F p t) x = _ from e.fderiv]
  simp [wave, gradC, fderivInnerCLM_apply]

private lemma wave_smooth (h : ContDiffAt ℝ ∞ F x) (p : Par d m) (t : ℝ) :
    ContDiffAt ℝ ∞ (wave F p t) x := by
  unfold wave
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((h.inner ℝ contDiffAt_const).sub (contDiffAt_id.inner ℝ contDiffAt_const)))).cexp

private abbrev Amp (d m : ℕ) := Par d m → Space d → ℂ
private def diffA (A : Amp d m) (i : Fin d) : Amp d m :=
  fun p x => fderiv ℝ (A p) x (coordinateVector d i)
private def low (F : Space d → Space m) (A : Amp d m) : Amp d m :=
  fun p x => A p x / ↑(den F p x)
private def high (F : Space d → Space m) (A : Amp d m) (i : Fin d) : Amp d m :=
  fun p x => low F A p x * gradC F i p x / (2 * Real.pi * Complex.I)

variable {S : Set (Par d m)} {K : Compacts (Space d)} {A : Amp d m}
private def Good (S : Set (Par d m)) (K : Compacts (Space d)) (A : Amp d m) :=
  ∀ p ∈ S, ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (p,x)
private lemma Good.atX (a : Good S K A) (hp : p ∈ S) (hx : x ∈ K) :
    ContDiffAt ℝ ∞ (A p) x :=
  (a p hp x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
private lemma Good.diff (a : Good S K A) (i : Fin d) : Good S K (diffA A i) := by
  intro p hp x hx
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun z : Par d m × Space d => A z.1))
      ((p,x),x) := (a p hp x hx).comp (f := fun z : (Par d m × Space d) × Space d => (z.1.1,z.2)) ((p,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h.fderiv (g := Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

private lemma good_low (a : Good S K A) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ F x)
    (hn : ∀ p ∈ S, ∀ x ∈ K, den F p x ≠ 0) : Good S K (low F A) := by
  intro p hp x hx
  have hd : ContDiffAt ℝ ∞ (Function.uncurry (den F)) (p,x) := by
    unfold Function.uncurry den
    refine contDiffAt_fst.fst.add (ContDiffAt.sum ?_)
    intro i _
    exact (grad_smooth (hf x hx) i p).pow 2
  unfold Function.uncurry low
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  exact (a p hp x hx).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hd.inv (hn p hp x hx)))

private lemma good_high (a : Good S K (low F A)) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ F x)
    (i : Fin d) : Good S K (high F A i) := by
  intro p hp x hx
  exact ((a p hp x hx).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (grad_smooth (hf x hx) i p))).div_const _

private lemma step_point (hf : ContDiffAt ℝ ∞ F x) (hn : den F p x ≠ 0)
    (ha : ∀ i, ContDiffAt ℝ ∞ (high F A i p) x)
    (t : ℝ) (ht : t * p.1 = 1) (b : ℂ) :
    (t : ℂ) * (b * (A p x * wave F p t x)) =
    b * (low F A p x * wave F p t x) +
    ∑ i, (b * fderiv ℝ (fun y => high F A i p y * wave F p t y) x (coordinateVector d i) -
      b * (diffA (high F A i) i p x * wave F p t x)) := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
      (by exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let z := (t : ℂ) * b * low F A p x * wave F p t x
  have he : low F A p x * (den F p x : ℂ) = A p x :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)
  have hs : (t : ℂ) * p.1 = 1 := by exact_mod_cast ht
  symm
  calc
    _ = z * p.1 + ∑ i, z * (gradC F i p x : ℂ)^2 := by
      congr 1
      · dsimp [z]
        linear_combination -(b * low F A p x * wave F p t x) * hs
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_fun_mul ((ha i).differentiableAt (by simp))
        ((wave_smooth hf p t).differentiableAt (by simp)), add_apply,
        smul_apply, smul_apply, wave_deriv hf]
      simp only [smul_eq_mul, diffA, high, z]
      field_simp
      ring
    _ = z * den F p x := by simp [den, mul_add, Finset.mul_sum]
    _ = _ := by dsimp [z]; linear_combination (t : ℂ) * b * wave F p t x * he

private lemma word_support (b : FixedSupport d ℂ K) (l : List (Fin d)) :
    tsupport (partialWord b l) ⊆ (K : Set (Space d)) := by
  induction l with
  | nil => exact b.tsupport_subset
  | cons i l ih =>
    exact (tsupport_comp_subset (g := fun L : Space d →L[ℝ] ℂ => L (coordinateVector d i))
      rfl (fderiv ℝ (partialWord b l))).trans ((tsupport_fderiv_subset ℝ).trans ih)

private lemma word_int (b : FixedSupport d ℂ K) (l : List (Fin d)) {g : Space d → ℂ}
    (h : ∀ x ∈ K, ContinuousAt g x) :
    Integrable (fun x => partialWord b l x * g x) := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := (K : Set (Space d)))
  · apply ContinuousOn.integrableOn_compact K.isCompact
    exact fun x hx => ((partialWord_contDiff b.contDiff l).continuous.continuousAt.mul
      (h x hx)).continuousWithinAt
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (word_support b l h)), zero_mul]

private def osc (F : Space d → Space m) (A : Amp d m) (l : List (Fin d))
    (b : FixedSupport d ℂ K) (p : Par d m) (t : ℝ) :=
  ∫ x, partialWord b l x * (A p x * wave F p t x)

private lemma step (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ F x)
    (hn : ∀ p ∈ S, ∀ x ∈ K, den F p x ≠ 0) (a : Good S K A)
    (l : List (Fin d)) (b : FixedSupport d ℂ K) (hp : p ∈ S) (t : ℝ) (ht : t * p.1 = 1) :
    (t : ℂ) * osc F A l b p t = osc F (low F A) l b p t +
      ∑ i, (-osc F (high F A i) (i :: l) b p t - osc F (diffA (high F A i) i) l b p t) := by
  have al := good_low a hf hn
  have ah := good_high al hf
  let G := fun i y => high F A i p y * wave F p t y
  have hg (i) : ∀ x ∈ K, ContDiffAt ℝ ∞ (G i) x :=
    fun x hx => ((ah i).atX hp hx).mul (wave_smooth (hf x hx) p t)
  let D := fun i x => fderiv ℝ (G i) x (coordinateVector d i)
  have hd (i) : Integrable (fun x => partialWord b l x * D i x) :=
    word_int b l fun x hx =>
      (((hg i x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  let R := fun i x => diffA (high F A i) i p x * wave F p t x
  have hr (i) : Integrable (fun x => partialWord b l x * R i x) :=
    word_int b l fun x hx =>
      ((((ah i).diff i).atX hp hx).mul (wave_smooth (hf x hx) p t)).continuousAt
  have hl : Integrable (fun x => partialWord b l x * (low F A p x * wave F p t x)) :=
    word_int b l fun x hx => ((al.atX hp hx).mul (wave_smooth (hf x hx) p t)).continuousAt
  have he (x : Space d) : (t : ℂ) * (partialWord b l x * (A p x * wave F p t x)) =
      partialWord b l x * (low F A p x * wave F p t x) +
      ∑ i, (partialWord b l x * D i x - partialWord b l x * R i x) := by
    by_cases hx : x ∈ K
    · exact step_point (hf x hx) (hn p hp x hx) (fun i => (ah i).atX hp hx) t ht _
    simp [image_eq_zero_of_notMem_tsupport (f := partialWord b l)
      (fun h => hx (word_support b l h))]
  unfold osc
  rw [← integral_const_mul]
  simp_rw [he]
  rw [integral_add hl (integrable_finsetSum _ fun i _ => (hd i).sub' (hr i)),
    integral_finsetSum _ fun i _ => (hd i).sub' (hr i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub (hd i) (hr i)]
  congr 1
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := partialWord b l) (g := G i) (v := coordinateVector d i)
    (word_int b (i :: l) fun x hx => (hg i x hx).continuousAt)
    (hd i) (word_int b l fun x hx => (hg i x hx).continuousAt)
    (fun x _ => (partialWord_contDiff b.contDiff l).differentiable (by simp) x)
    (fun x hx => (hg i x (word_support b l hx)).differentiableAt (by simp))

private lemma wave_norm (F : Space d → Space m) (p : Par d m) (t : ℝ) (x : Space d) :
    ‖wave F p t x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma estimate (hs : IsCompact S) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ F x)
    (hn : ∀ p ∈ S, ∀ x ∈ K, den F p x ≠ 0) (N n : ℕ) (l : List (Fin d))
    (hl : l.length + n ≤ N) (a : Good S K A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : FixedSupport d ℂ K) (p : Par d m), p ∈ S →
      ∀ t : ℝ, t * p.1 = 1 →
      ‖(t : ℂ)^n * osc F A l b p t‖ ≤ C * coordinateSupSeminorm ℂ K N b := by
  induction n generalizing l A with
  | zero =>
    have hc : ContinuousOn (Function.uncurry A) (S ×ˢ (K : Set (Space d))) :=
      fun z hz => (a _ hz.1 _ hz.2).continuousAt.continuousWithinAt
    obtain ⟨M,hM⟩ := (hs.prod K.isCompact).exists_bound_of_continuousOn hc
    refine ⟨|M| * volume.real (K : Set (Space d)), by positivity, ?_⟩
    intro b p hp t _
    let B := coordinateSupSeminorm ℂ K N b
    have hB : 0 ≤ B := apply_nonneg _ _
    have hz : ∀ x ∉ (K : Set (Space d)), partialWord b l x * (A p x * wave F p t x) = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (word_support b l h)), zero_mul]
    rw [pow_zero, one_mul, osc, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      mul_right_comm, mul_comm |M|]
    apply norm_setIntegral_le_of_norm_le_const K.isCompact.measure_lt_top
    intro x hx
    rw [norm_mul, norm_mul, wave_norm, mul_one]
    exact mul_le_mul (partialWord_stage_bound K b N l hl x)
      ((hM (p,x) ⟨hp,hx⟩).trans (le_abs_self M)) (norm_nonneg _) hB
  | succ n ih =>
    have al := good_low a hf hn
    have ah := good_high al hf
    obtain ⟨C,hC,h0⟩ := ih l (by omega) al
    choose D hD h1 using fun i => ih (i :: l) (by simp; omega) (ah i)
    choose E hE h2 using fun i => ih l (by omega) ((ah i).diff i)
    refine ⟨C + ∑ i, (D i + E i), add_nonneg hC (Finset.sum_nonneg
      fun i _ => add_nonneg (hD i) (hE i)), ?_⟩
    intro b p hp t ht
    rw [pow_succ, mul_assoc, step hf hn a l b hp t ht, mul_add, Finset.mul_sum,
      add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add (h0 b p hp t ht)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))
    intro i _
    rw [mul_sub, mul_neg, add_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add (h1 i b p hp t ht) (h2 i b p hp t ht)

private def params (F : Space d → Space m) (K : Compacts (Space d)) (c : ℝ) : Set (Par d m) :=
  {p | 0 ≤ p.1 ∧ p.1 + ‖p.2.1‖ + ‖p.2.2‖ = 1 ∧
    ∀ x ∈ K, c * (‖p.2.1‖ + ‖p.2.2‖) ≤ ‖(fderiv ℝ F x).adjoint p.2.1 - p.2.2‖}

private lemma params_compact (F : Space d → Space m) (K : Compacts (Space d)) (c : ℝ) :
    IsCompact (params F K c) := by
  apply (isCompact_closedBall (0 : Par d m) 1).of_isClosed_subset
  · unfold params
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_le continuous_const continuous_fst)
      (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
        (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)))
  intro p hp
  obtain ⟨hs,he,_⟩ := hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def,
    Real.norm_eq_abs, abs_of_nonneg hs, max_le_iff, max_le_iff]
  have := norm_nonneg p.2.1
  have := norm_nonneg p.2.2
  constructor
  · linarith
  constructor <;> linarith

private lemma params_den {c : ℝ} (hc : 0 < c) (hp : p ∈ params F K c) (hx : x ∈ K) :
    den F p x ≠ 0 := by
  rw [den_eq]
  obtain ⟨hs,he,h⟩ := hp
  rcases hs.eq_or_lt with e|e
  · have hpos : 0 < ‖(fderiv ℝ F x).adjoint p.2.1 - p.2.2‖ :=
      lt_of_lt_of_le (mul_pos hc (by linarith)) (h x hx)
    positivity
  positivity

/-- Uniform joint decay for the phase in the pullback formula, AN11-D03-05. -/
theorem phaseDecay : Expected.phaseDecay := by
  intro d m U F hF K hK c hc N
  have hf : ∀ x ∈ K, ContDiffAt ℝ ∞ F x :=
    fun x hx => hF.contDiffAt (U.isOpen.mem_nhds (hK hx))
  have hn : ∀ p ∈ params F K c, ∀ x ∈ K, den F p x ≠ 0 :=
    fun _ hp _ hx => params_den hc hp hx
  obtain ⟨C,hC,h⟩ := estimate (params_compact F K c) hf hn N N [] (by simp)
    (A := fun _ _ => 1) (fun _ _ _ _ => contDiffAt_const)
  refine ⟨C,hC,?_⟩
  intro b η ξ hsep
  let t := 1 + ‖η‖ + ‖ξ‖
  have ht : 0 < t := by unfold t; positivity
  let p : Par d m := (t⁻¹, t⁻¹ • η, t⁻¹ • ξ)
  have hp : p ∈ params F K c := by
    unfold params
    simp only [Set.mem_ofPred_eq, p, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht)]
    refine ⟨by positivity, ?_, ?_⟩
    · calc
        _ = t⁻¹ * t := by conv => rhs; arg 2; unfold t
                          ring
        _ = 1 := inv_mul_cancel₀ ht.ne'
    intro x hx
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hsep x hx) (by positivity)
  have hw (x : Space d) : wave F p t x =
      Complex.exp (2 * Real.pi * Complex.I * ↑(⟪F x, η⟫ - ⟪x, ξ⟫ : ℝ)) := by
    unfold wave
    simp only [p, real_inner_smul_right, ← mul_sub, Complex.ofReal_mul, ← mul_assoc]
    rw [mul_assoc _ (t : ℂ) (↑(t⁻¹) : ℂ), ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne',
      Complex.ofReal_one, mul_one]
  have hb := h b p hp t (mul_inv_cancel₀ ht.ne')
  simp only [osc, partialWord, one_mul, hw, mul_comm (b _) _] at hb
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos ht N), mul_comm]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hb
  exact hb

end JointAnalysis.AN11
