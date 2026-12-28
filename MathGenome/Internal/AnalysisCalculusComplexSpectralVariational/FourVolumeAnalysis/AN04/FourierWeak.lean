import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FourierWeak
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Complex SchwartzMap LineDeriv FourierTransform Filter Topology
open scoped ContDiff

namespace FourVolumeAnalysis.AN04.FourierWeak

private abbrev S := 𝓢(ℂ, ℂ)
private abbrev T := 𝓢'(ℂ, ℂ)
private abbrev emb (p : PlaneL2) : T := Lp.toTemperedDistribution p

private lemma intProd (φ : S) (p : PlaneL2) :
    Integrable (fun x => φ x * p x) :=
  (φ.memLp 2 volume).integrable_mul (Lp.memLp p)

private lemma scaleLimit {b u : ℂ → ℂ} (bc : Continuous b) (bs : HasCompactSupport b)
    (hu : Integrable u) :
    Tendsto (fun t : ℝ => ∫ x, b (t • x) * u x) (𝓝 0) (𝓝 (b 0 * ∫ x, u x)) := by
  obtain ⟨C,hC⟩ := bs.exists_bound_of_continuous bc
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖u x‖)
    (.of_forall fun t => (bc.comp ((continuous_const (y := t)).smul continuous_id)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable) (.of_forall fun t => ae_of_all _ fun x => ?_)
    (hu.norm.const_mul C) (ae_of_all _ fun x => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · have hc : Continuous (fun t : ℝ => b (t • x) * u x) := by fun_prop
    simpa only [zero_smul] using hc.tendsto (0 : ℝ)

private lemma scaleInt {b u : ℂ → ℂ} (bc : Continuous b) (bs : HasCompactSupport b)
    (hu : Integrable u) (t : ℝ) : Integrable (fun x => b (t • x) * u x) := by
  obtain ⟨C,hC⟩ := bs.exists_bound_of_continuous bc
  refine (hu.norm.const_mul C).mono'
    ((bc.comp ((continuous_const (y := t)).smul continuous_id)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

private def cut (b : S) (t : ℝ) (φ : S) (x : ℂ) := b (t • x) * φ x

private lemma cutLimit (b : S) (bs : HasCompactSupport ⇑b) (b0 : b 0 = 1)
    (φ : S) (p : PlaneL2) (m : ℂ) :
    Tendsto (fun t : ℝ => ∫ x, fderiv ℝ (cut b t φ) x m * p x) (𝓝 0)
      (𝓝 (emb p (∂_{m} φ))) := by
  have ds : HasCompactSupport ⇑(∂_{m} b : S) :=
    (bs.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L m) rfl
  have h := (scaleLimit b.continuous bs (intProd (∂_{m} φ) p)).add
    ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mul
      (scaleLimit (∂_{m} b : S).continuous ds (intProd φ p)))
  simp only [b0, one_mul, ofReal_zero, zero_mul, add_zero] at h
  simp only [emb, Lp.toTemperedDistribution_apply, smul_eq_mul]
  refine h.congr' (.of_forall fun t => ?_)
  rw [← integral_const_mul, ← integral_add (scaleInt b.continuous bs (intProd (∂_{m} φ) p) t)
    ((scaleInt (∂_{m} b : S).continuous ds (intProd φ p) t).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hd := ((b.differentiableAt (x := t • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)).mul (φ.differentiableAt (x := x)).hasFDerivAt
  unfold cut
  dsimp only
  erw [show (fun x => b (t • x) * φ x) = ((⇑b ∘ (fun z : ℂ => t • z)) * ⇑φ) from rfl, hd.fderiv]
  simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul]
  ring

private structure Rep (A : T) (u : ℂ → ℂ) : Prop where
  loc : LocallyIntegrable u volume
  int : ∀ φ : S, Integrable (fun x => φ x * u x)
  eq : ∀ φ : S, 𝓕 A φ = ∫ x, φ x * u x

variable {A B : T} {u v : ℂ → ℂ}

private lemma Rep.add (a : Rep A u) (b : Rep B v) :
    Rep (A+B) (fun x => u x + v x) := by
  refine ⟨a.loc.add b.loc, fun φ => ?_, fun φ => ?_⟩
  · simp_rw [mul_add]
    exact (a.int φ).add (b.int φ)
  · rw [FourierTransform.fourier_add]
    change 𝓕 A φ + 𝓕 B φ = _
    simp_rw [a.eq, b.eq, mul_add, integral_add (a.int φ) (b.int φ)]

private lemma Rep.scale (a : Rep A u) (c : ℂ) :
    Rep (c • A) (fun x => c * u x) := by
  refine ⟨a.loc.continuous_mul continuous_const, fun φ => ?_, fun φ => ?_⟩
  · simp_rw [mul_left_comm _ c]
    exact (a.int φ).const_mul c
  · rw [fourier_smul]
    change c * 𝓕 A φ = _
    rw [a.eq, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

private lemma baseRep (p : PlaneL2) : Rep (emb p) (planeFourier p) := by
  refine ⟨(Lp.memLp _).locallyIntegrable (by norm_num), fun φ => intProd φ _, fun φ => ?_⟩
  rw [emb, Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]
  rfl

private lemma diffRep (p : PlaneL2) (m : ℂ) :
    Rep (∂_{m} (emb p)) (fun x => 2 * (Real.pi : ℂ) * I * (inner ℝ x m : ℂ) * planeFourier p x) := by
  have hg : Function.HasTemperateGrowth (fun x : ℂ => (inner ℝ x m : ℂ)) := by fun_prop
  refine ⟨(baseRep p).loc.continuous_mul (by fun_prop), fun φ => ?_, fun φ => ?_⟩
  · have h := ((baseRep p).int (SchwartzMap.smulLeftCLM ℂ (fun x : ℂ => (inner ℝ x m : ℂ)) φ :
      S)).const_mul (2 * (Real.pi : ℂ) * I)
    apply h.congr
    refine ae_of_all _ fun x => ?_
    simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    ring
  · rw [TemperedDistribution.fourier_lineDerivOp_eq]
    change 2 * (Real.pi : ℂ) * I * 𝓕 (emb p)
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℂ => (inner ℝ x m : ℂ)) φ) = _
    rw [(baseRep p).eq, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    ring

private lemma Rep.iff (a : Rep A u) (b : Rep B v) :
    A = B ↔ ∀ᵐ x ∂volume, u x = v x := by
  constructor
  · intro he
    apply ae_eq_of_integral_contDiff_smul_eq a.loc b.loc
    intro g gd gs
    have gs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := gs.comp_left rfl
    let φ : S := gs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp gd)
    have h := (a.eq φ).symm.trans ((congrArg (fun C : T => 𝓕 C φ) he).trans (b.eq φ))
    simp only [Complex.real_smul]
    exact h
  · intro he
    have e : 𝓕 A = 𝓕 B := by
      ext1 φ
      rw [a.eq, b.eq]
      exact integral_congr_ae (he.mono fun x hx => congrArg (φ x * ·) hx)
    simpa using congrArg (fun C : T => 𝓕⁻ C) e

private lemma bump : ∃ b : S, HasCompactSupport ⇑b ∧ b 0 = 1 := by
  let c : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  have cs : HasCompactSupport (Complex.ofRealCLM ∘ c) := c.hasCompactSupport.comp_left rfl
  let b : S := cs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp c.contDiff)
  have bs : HasCompactSupport ⇑b := cs
  have b0 : b 0 = 1 := by
    change (c 0 : ℂ) = 1
    rw [c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le), ofReal_one]
  exact ⟨b, bs, b0⟩

private lemma cutTest (b φ : S) (bs : HasCompactSupport ⇑b) (t : ℝ) (ht : t ≠ 0) :
    HasCompactSupport (cut b t φ) ∧ ContDiff ℝ ∞ (cut b t φ) := by
  constructor
  · exact (bs.comp_smul ht).mul_right
  · unfold cut
    have h : ContDiff ℝ ∞ (fun x : ℂ => t • x) := by fun_prop
    exact ((b.smooth ⊤).comp h).mul (φ.smooth ⊤)

private lemma approx (φ : S) :
    ∃ ψ : ℝ → S, (∀ᶠ t in 𝓝[≠] (0 : ℝ), HasCompactSupport ⇑(ψ t)) ∧
      (∀ p : PlaneL2, Tendsto (fun t => emb p (ψ t)) (𝓝[≠] 0) (𝓝 (emb p φ))) ∧
      ∀ (p : PlaneL2) (m : ℂ), Tendsto (fun t => ∂_{m} (emb p) (ψ t))
        (𝓝[≠] 0) (𝓝 (∂_{m} (emb p) φ)) := by
  obtain ⟨b,bs,b0⟩ := bump
  let ψ : ℝ → S := fun t => if ht : t ≠ 0 then
    (cutTest b φ bs t ht).1.toSchwartzMap (cutTest b φ bs t ht).2 else φ
  have e : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ⇑(ψ t) = cut b t φ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp [ψ]
    rw [dite_eq_left (show t ≠ 0 from ht)]
    rfl
  refine ⟨ψ, ?_, fun p => ?_, fun p m => ?_⟩
  · filter_upwards [e, self_mem_nhdsWithin] with t ht hn
    rw [ht]
    exact (cutTest b φ bs t hn).1
  · have h := scaleLimit b.continuous bs (intProd φ p)
    rw [b0, one_mul] at h
    simp only [emb, Lp.toTemperedDistribution_apply, smul_eq_mul]
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [e] with t ht
    simp only [ht, cut, mul_assoc]
  · simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg]
    refine ((cutLimit b bs b0 φ p m).neg.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [e] with t ht
    simp only [emb, Lp.toTemperedDistribution_apply, smul_eq_mul,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, ht]

private def op (p q f g : PlaneL2) : T :=
  ∂_{(1 : ℂ)} (emb p) + ∂_{I} (emb q) +
  (((1/2 : ℂ) • ∂_{(1 : ℂ)} (emb f)) + (-I/2) • ∂_{I} (emb f)) +
  (((1/2 : ℂ) • ∂_{(1 : ℂ)} (emb g)) + (I/2) • ∂_{I} (emb g))

private lemma op_ext (p q f g h : PlaneL2) :
    (∀ φ : S, HasCompactSupport ⇑φ → op p q f g φ = emb h φ) ↔ op p q f g = emb h := by
  constructor
  · intro H
    ext1 φ
    obtain ⟨ψ, hc, he, hd⟩ := approx φ
    have hl : Tendsto (fun t => op p q f g (ψ t)) (𝓝[≠] 0) (𝓝 (op p q f g φ)) :=
      (((hd p 1).add (hd q I)).add (((hd f 1).const_mul (1/2)).add
        ((hd f I).const_mul (-I/2)))).add (((hd g 1).const_mul (1/2)).add
          ((hd g I).const_mul (I/2)))
    exact tendsto_nhds_unique (hl.congr' (hc.mono fun t ht => H _ ht)) (he h)
  · intro H φ _
    rw [H]

private lemma pairing (p : PlaneL2) (φ : S) :
    planePairing Set.univ p φ = emb p φ := by
  simp only [planePairing, Measure.restrict_univ, emb, Lp.toTemperedDistribution_apply,
    smul_eq_mul]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

private lemma pairW (p : PlaneL2) (φ : S) (c : ℂ) :
    planePairing Set.univ p (fun z => (fderiv ℝ φ z 1 + c * fderiv ℝ φ z I) / 2) =
    (1/2 : ℂ) * emb p (∂_{(1 : ℂ)} φ) + (c/2) * emb p (∂_{I} φ) := by
  let ψ : S := (1/2 : ℂ) • ∂_{(1 : ℂ)} φ + (c/2) • ∂_{I} φ
  have he : (fun z => (fderiv ℝ φ z 1 + c * fderiv ℝ φ z I) / 2) = ⇑ψ := by
    funext z
    simp [ψ, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    ring
  rw [he, pairing]
  simp only [ψ, map_add, map_smul, smul_eq_mul]

private lemma evalOp (p q f g : PlaneL2) (φ : S) :
    -planePairing Set.univ p (fun z => fderiv ℝ φ z 1) -
       planePairing Set.univ q (fun z => fderiv ℝ φ z I) -
       planePairing Set.univ f (wirtinger φ) -
       planePairing Set.univ g (dbar φ) = op p q f g φ := by
  have hw : wirtinger φ = fun z => (fderiv ℝ φ z 1 + -I * fderiv ℝ φ z I) / 2 := by
    funext z
    simp [wirtinger, sub_eq_add_neg]
  unfold dbar
  rw [hw, pairW, pairW]
  change -planePairing Set.univ p (∂_{(1 : ℂ)} φ : S) -
    planePairing Set.univ q (∂_{I} φ : S) - _ - _ = _
  rw [pairing, pairing]
  simp [op, TemperedDistribution.lineDerivOp_apply_apply, integral_neg]
  ring

theorem fourierWeak (p q f g h : PlaneL2) :
    (∀ φ, IsPlaneTest Set.univ φ →
      -planePairing Set.univ p (fun z => fderiv ℝ φ z 1) -
       planePairing Set.univ q (fun z => fderiv ℝ φ z I) -
       planePairing Set.univ f (wirtinger φ) -
       planePairing Set.univ g (dbar φ) = planePairing Set.univ h φ) ↔
    ∀ᵐ ξ : ℂ ∂volume,
      2 * (Real.pi : ℂ) * I * ξ.re * planeFourier p ξ +
      2 * (Real.pi : ℂ) * I * ξ.im * planeFourier q ξ +
      (Real.pi : ℂ) * (I * ξ.re + ξ.im) * planeFourier f ξ +
      (Real.pi : ℂ) * (I * ξ.re - ξ.im) * planeFourier g ξ = planeFourier h ξ := by
  have a := (((diffRep p 1).add (diffRep q I)).add
    (((diffRep f 1).scale (1/2)).add ((diffRep f I).scale (-I/2)))).add
    (((diffRep g 1).scale (1/2)).add ((diffRep g I).scale (I/2)))
  apply Iff.trans _ ((op_ext p q f g h).trans ((a.iff (baseRep h)).trans ?_))
  · constructor
    · intro H φ hc
      rw [← evalOp, ← pairing]
      exact H φ ⟨φ.smooth ⊤, hc, Set.subset_univ _⟩
    · intro H φ ht
      let ψ : S := ht.2.1.toSchwartzMap ht.1
      exact (evalOp p q f g ψ).trans ((H ψ ht.2.1).trans (pairing h ψ).symm)
  · apply eventually_congr
    exact .of_forall fun ξ => by
      apply iff_of_eq
      congr 1
      simp
      ring_nf
      simp [Complex.I_sq]
      ring

end FourVolumeAnalysis.AN04.FourierWeak
