import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.IntervalH1
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.IntervalPrimitive
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev

noncomputable section
open MeasureTheory Set Filter VariationalNotes.Sobolev
open scoped ContDiff Interval
namespace FourVolumeAnalysis.AN17.IntervalH1

private abbrev p := Exponent.two
private abbrev ν := domainMeasure unitOpen
private abbrev Z := GraphAmbient unitOpen 1 p
private abbrev Test := P102.U4.TestSpace ℝ unitOpen

private lemma two : p.ennreal = 2 := by norm_num [p, Exponent.two, Exponent.ennreal]

private lemma mp : MeasurePreserving coord ν μ :=
  coord.measurePreserving.restrict_preimage measurableSet_Ioo

private lemma back : MeasurePreserving coord.symm μ ν := by
  have h := coord.symm.measurePreserving.restrict_preimage unitOpen.isOpen.measurableSet
  have e : coord.symm ⁻¹' (unitOpen : Set (Domain 1)) = Ioo 0 1 := by
    change coord.symm ⁻¹' (coord ⁻¹' Ioo 0 1) = _
    ext; simp
  rwa [e] at h

variable {ι : Type} [Fintype ι]
private abbrev Field (ι : Type) [Fintype ι] := Lp (EuclideanSpace ℝ ι) p.ennreal ν
private def pull (i : ι) (u : Field ι) (t : ℝ) := u (coord.symm t) i
private lemma pulled (i : ι) (u : Field ι) :
    (coordinateLp unitOpen p i u) ∘ coord.symm =ᵐ[μ] pull i u :=
  (coordinateLp_ae unitOpen p i u).comp_tendsto back.quasiMeasurePreserving.tendsto_ae

private lemma lp (i : ι) (u : Field ι) : MemLp (pull i u) 2 μ := by
  rw [← two]
  exact ((Lp.memLp _).comp_measurePreserving back).ae_eq (pulled i u)

private lemma liftField (i : ι) {f : ℝ → ℝ} (h : MemLp f 2 μ) :
    ∃ u : Field ι, pull i u =ᵐ[μ] f := by
  rw [← two] at h
  let g := (h.comp_measurePreserving mp).toLp (f ∘ coord)
  refine ⟨assembleLp unitOpen p (fun _ : ι => g), (pulled i _).symm.trans ?_⟩
  rw [coordinate_assemble]
  have e := (h.comp_measurePreserving mp).coeFn_toLp.comp_tendsto
    back.quasiMeasurePreserving.tendsto_ae
  filter_upwards [e] with t ht
  simpa [Function.comp, g] using ht

private lemma pairing (i : ι) (u : Field ι) (φ : Test) :
    P102.U4.lpTestPairing unitOpen p.ennreal φ (coordinateLp unitOpen p i u) =
      ∫ t, pull i u t * φ (coord.symm t) ∂μ := by
  rw [P102.U4.lpTestPairing_eq_integral, ← back.integral_comp
    coord.symm.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae ((pulled i u).mul (EventuallyEq.rfl))

private lemma diff (φ : Test) (t : ℝ) :
    P102.U4.testPartialWord unitOpen [0] φ (coord.symm t) =
      deriv (φ ∘ coord.symm) t := by
  have hv : P102.U4.coordinateVector 1 0 = coord.symm 1 := by
    apply coord.injective
    rw [coord.apply_symm_apply]
    change P102.U4.coordinateVector 1 0 0 = 1
    simp [P102.U4.coordinateVector]
  have h := (φ.contDiff.differentiable (by simp)).differentiableAt (x := coord.symm t)
  simp only [P102.U4.testPartialWord, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, TestFunction.lineDerivCLM_apply, le_top, ite_true,
    h.lineDeriv_eq_fderiv, hv]
  exact (h.hasFDerivAt.comp_hasDerivAt t
    (coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasDerivAt)).deriv.symm

private abbrev a (z : Z) := pull 0 (graphValue unitOpen 1 p z)
private abbrev b (z : Z) := pull (0,0) (graphGradient unitOpen 1 p z)

private lemma integrate (z : Z) (φ : Test) :
    derivativeEquation unitOpen 1 p 0 0 φ z =
      ∫ t, (inner ℝ (a z t) (deriv (φ ∘ coord.symm) t) +
        inner ℝ (b z t) (φ (coord.symm t))) ∂μ := by
  have h (ψ : Test) : MemLp (ψ ∘ coord.symm) 2 μ :=
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).comp_measurePreserving back
  let d := P102.U4.testPartialWord unitOpen [0] φ
  have hi : Integrable (fun t => b z t * φ (coord.symm t)) μ :=
    (lp _ _).integrable_mul (h φ)
  have hj : Integrable (fun t => a z t * d (coord.symm t)) μ :=
    (lp _ _).integrable_mul (h d)
  simp only [derivativeEquation, add_apply,
    ContinuousLinearMap.comp_apply, pairing]
  rw [← integral_add hi hj]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [d, diff, Real.inner_apply, a, b]
    ring

private lemma graph (z : Z) :
    z ∈ weakDerivativeGraph unitOpen 1 p ↔ WeakIntervalDerivative 0 1 (a z) (b z) := by
  simp only [weakDerivativeGraph, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  constructor
  · intro h f hf hk hs
    let φ : Test := ⟨f ∘ coord, hf.comp coord.toContinuousLinearEquiv.contDiff,
      hk.comp_homeomorph coord.toHomeomorph, by
        change tsupport (f ∘ coord.toHomeomorph) ⊆ _
        rw [tsupport_comp_eq_preimage f coord.toHomeomorph]
        exact preimage_mono hs⟩
    have he : φ ∘ coord.symm = f := by
      change (f ∘ coord) ∘ coord.symm = f
      ext; simp
    have H := h 0 0 φ
    rw [integrate, he] at H
    have heq : ∀ t, φ (coord.symm t) = f t := congrFun he
    simpa only [heq] using H
  · intro h i j φ
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, integrate]
    apply h (φ ∘ coord.symm) (φ.contDiff.comp coord.symm.toContinuousLinearEquiv.contDiff)
      (φ.hasCompactSupport.comp_homeomorph coord.symm.toHomeomorph)
    change tsupport (φ ∘ coord.symm.toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage φ coord.symm.toHomeomorph]
    intro t ht
    have H : coord (coord.symm t) ∈ Ioo 0 1 := φ.tsupport_subset ht
    simpa using H

private lemma forward (u : Space) : ∃ f, Represents u f := by
  have hi : IntegrableOn (a u.val) (Ioo 0 1) := (lp _ _).integrable (by norm_num)
  have hj : IntegrableOn (b u.val) (Ioo 0 1) := (lp _ _).integrable (by norm_num)
  have hq := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hj
  obtain ⟨k,hk,hac⟩ := (intervalPrimitive zero_lt_one hi.locallyIntegrableOn
    hj.locallyIntegrableOn ((graph _).mp u.property)).2.1 hq
  let f := fun x => k + ∫ t in (0:ℝ)..x, b u.val t
  have e : b u.val =ᵐ[μ] deriv f := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hq.ae_hasDerivAt_integral] with x hx h
    have hx' : x ∈ [[(0:ℝ),1]] := by
      rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self h
    exact ((hx hx' 0 (by simp)).const_add k).deriv.symm
  exact ⟨f,hac,(lp _ _).ae_eq e,hk,e⟩

private lemma continuous {f : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval f 0 1) :
    ContinuousOn f (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using h.continuousOn

private lemma reverse (f : ℝ → ℝ) (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hd : MemLp (deriv f) 2 μ) : ∃! u : Space, Represents u f := by
  have hc := continuous hf
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl : MemLp f 2 μ := by
    refine MemLp.of_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  obtain ⟨v,hv⟩ := liftField (0 : Fin 1) hl
  obtain ⟨w,hw⟩ := liftField ((0,0) : Fin 1 × Fin 1) hd
  let z : Z := WithLp.toLp _ (v,w)
  have hz : z ∈ weakDerivativeGraph unitOpen 1 p := by
    apply (graph z).mpr
    intro φ hφ _ hs
    have H := hf.integral_deriv_mul_eq_sub (hφ.contDiffOn.of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) |>.absolutelyContinuousOnInterval)
    have he (x : ℝ) (hx : x ∉ Ioo (0:ℝ) 1) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
    rw [he 1 (by simp),he 0 (by simp),mul_zero,mul_zero,sub_zero,
      intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc] at H
    refine Eq.trans (integral_congr_ae ?_) H
    filter_upwards [hv,hw] with t ht ht'
    change inner ℝ (pull 0 v t) _ + inner ℝ (pull (0,0) w t) _ = _
    rw [ht,ht',Real.inner_apply,Real.inner_apply]
    ring
  let u : Space := ⟨z,hz⟩
  refine ⟨u,⟨hf,hd,hv,hw⟩,?_⟩
  intro y hy
  apply Sobolev.value_injective unitOpen p
  apply coordinateLp_ext
  intro i
  rw [Subsingleton.elim i 0]
  apply Lp.ext
  have e := ((pulled 0 (value unitOpen 1 p y)).trans hy.2.2.1).trans
    ((pulled 0 v).trans hv).symm
  have E := e.comp_tendsto mp.quasiMeasurePreserving.tendsto_ae
  filter_upwards [E] with x hx
  simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using! hx

private lemma uniqueRep (u : Space) (f g : ℝ → ℝ) (hf : Represents u f)
    (hg : Represents u g) : EqOn f g (Icc 0 1) := by
  have h := hf.2.2.1.symm.trans hg.2.2.1
  unfold μ at h
  rw [restrict_Ioo_eq_restrict_Icc] at h
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h (continuous hf.1) (continuous hg.1)

private lemma normField [Unique ι] (i : ι) (u : Field ι) (f : ℝ → ℝ)
    (h : pull i u =ᵐ[μ] f) : ‖u‖ ^ 2 = ∫ t, (f t)^2 ∂μ := by
  have aux (q : ENNReal) [Fact (1 ≤ q)] (hq : q = 2)
      (w : Lp (EuclideanSpace ℝ ι) q ν) :
      ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂ν := by
    subst q
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [aux _ two u, ← back.integral_comp coord.symm.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [← ht]
  simp [EuclideanSpace.norm_eq, Finset.univ_unique, Real.sqrt_sq_eq_abs, pull,
    Subsingleton.elim i default]

private lemma normRep (u : Space) (f : ℝ → ℝ) (h : Represents u f) :
    ‖u‖ ^ 2 = (∫ t, (f t)^2 ∂μ) + ∫ t, (deriv f t)^2 ∂μ := by
  let _ : Unique (Fin 1 × Fin 1) := ⟨⟨(0,0)⟩,fun _ => Subsingleton.elim _ _⟩
  rw [← normField 0 (value unitOpen 1 p u) f h.2.2.1,
    ← normField (0,0) (gradient unitOpen 1 p u) (deriv f) h.2.2.2,
    Sobolev.norm_eq unitOpen p u]
  change ((_ ^ (2 : ℝ) + _ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 = _
  rw [← Real.sqrt_eq_rpow, Real.rpow_two, Real.rpow_two, Real.sq_sqrt (by positivity)]

private lemma traceBound (u : Space) (f : ℝ → ℝ) (h : Represents u f)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |f x| ≤ (∫ t, |f t| ∂μ) + ∫ t, |deriv f t| ∂μ := by
  have hi : Integrable f μ := ((lp 0 (value unitOpen 1 p u)).ae_eq h.2.2.1).integrable
    (by norm_num)
  have hj : Integrable (deriv f) μ := h.2.1.integrable (by norm_num)
  let M := ∫ t, |deriv f t| ∂μ
  have le : ∀ᵐ t ∂μ, |f x| ≤ |f t| + M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hs := uIcc_subset_Icc (Ioo_subset_Icc_self ht) hx
    have he := (h.1.mono (c := t) (d := x) (by rw [uIcc_of_le zero_le_one]; exact hs)).integral_deriv_eq_sub
    have H : |f x - f t| ≤ M := by
      rw [← he, ← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      unfold M μ
      rw [restrict_Ioo_eq_restrict_Icc]
      have HJ : IntegrableOn (fun t => ‖deriv f t‖) (Icc 0 1) := by
        rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hj.norm
      exact setIntegral_mono_set HJ (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ ht => hs (uIoc_subset_uIcc ht))
    exact (abs_sub_abs_le_abs_sub (f x) (f t) |>.trans H) |> sub_le_iff_le_add'.mp
  have H := integral_mono_ae (integrable_const _) (hi.abs.add (integrable_const M)) le
  simp only [Pi.add_apply] at H
  rw [integral_add hi.abs (integrable_const M)] at H
  simpa [integral_const, μ, Measure.real, M] using H

theorem identification : identificationSpec :=
  ⟨forward, reverse, uniqueRep, normRep, traceBound⟩

end FourVolumeAnalysis.AN17.IntervalH1
