import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Real
namespace JointExpansions.AN16.Weighted

private theorem finiteLine (G : H) (R : ℝ) : IntegrableOn (⇑G) (Icc (-R) R) :=
  ((Lp.memLp G).restrict _).integrable (by norm_num)

private theorem fourierExists : ∃ F : H ≃L[ℂ] H, FourierLaw F := by
  let e : AN19.E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
  let A : H →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (AN19.E 1)) :=
    Lp.compMeasurePreservingₗᵢ ℂ e he
  have ha (g : H) : ⇑(A g) =ᵐ[volume] g ∘ e := Lp.coeFn_compMeasurePreserving g he
  have hs : Function.Surjective A := by
    intro g
    refine ⟨Lp.compMeasurePreserving e.symm he.symm g, Lp.ext ?_⟩
    refine (ha _).trans ?_
    filter_upwards [he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g he.symm)]
      with x hx
    simpa using hx
  let B := LinearIsometryEquiv.ofSurjective A hs
  obtain ⟨U, hu, hp⟩ := AN19.FourierScale.plancherel 1
  let F := (B.toContinuousLinearEquiv.trans U).trans B.symm.toContinuousLinearEquiv
  refine ⟨F, ?_, ?_, ?_⟩
  · intro g
    change ‖B.symm (U (B g))‖ ^ 2 = _
    rw [B.symm.norm_map]
    have h := hp (B g) (B g)
    simp only [AN19.hermitian, inner_self_eq_norm_sq_to_K, B.norm_map, pow_one] at h
    have hn : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (show (2*π : ℝ) ≠ 0 by positivity)
    have hh := congrArg (fun z => (2 * (π : ℂ)) * z) h
    rw [mul_inv_cancel_left₀ hn] at hh
    apply Complex.ofReal_injective
    push_cast
    exact hh.symm
  · intro g hg
    have hm := (Lp.memLp g).comp_measurePreserving he
    have h := hu _ hm (memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving he))
    have heq : hm.toLp _ = B g := Lp.ext (hm.coeFn_toLp.trans (ha g).symm)
    rw [heq] at h
    have transfer (v : H) (w : ℝ → ℂ) (hw : ⇑(B v) =ᵐ[volume] w ∘ e) :
        ⇑v =ᵐ[volume] w := by
      have ht := (ha v).symm.trans hw
      filter_upwards [he.symm.quasiMeasurePreserving.ae ht] with x hx
      simpa using hx
    constructor
    · apply transfer
      change ⇑(B (B.symm (U (B g)))) =ᵐ[volume] _
      rw [B.apply_symm_apply]
      refine h.1.trans (Eventually.of_forall fun x => ?_)
      refine ((AN19.FourierScale.realCoordinates g x).1).trans ?_
      change _ = fourier g (x 0)
      simp [fourier, mul_assoc]
    · apply transfer
      change ⇑(B (B.symm (U.symm (B g)))) =ᵐ[volume] _
      rw [B.apply_symm_apply]
      refine h.2.trans (Eventually.of_forall fun x => ?_)
      refine ((AN19.FourierScale.realCoordinates g x).2).trans ?_
      change _ = inverseFourier g (x 0)
      simp [inverseFourier, mul_assoc, mul_comm, mul_left_comm]
  · intro g R
    refine ⟨finiteLine g R, fun u => (finiteLine g R).bdd_mul (c := 1) ?_ ?_⟩
    · exact (show Continuous (fun τ : ℝ => Complex.exp (Complex.I*u*τ)) by fun_prop).aestronglyMeasurable
    · filter_upwards with τ
      simp [Complex.norm_exp]

private theorem sqInt (g : H) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rfl

private def cut (g : H) (s : Set ℝ) (hs : MeasurableSet s) : H :=
  ((Lp.memLp g).indicator hs.nullMeasurableSet).toLp _

private theorem cut_ae (g : H) {s : Set ℝ} (hs : MeasurableSet s) :
    ⇑(cut g s hs) =ᵐ[volume] s.indicator (⇑g) :=
  ((Lp.memLp g).indicator hs.nullMeasurableSet).coeFn_toLp

private theorem cut_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (g : H) (s : ι → Set ℝ) (hs : ∀ i, MeasurableSet (s i))
    (he : ∀ x, ∀ᶠ i in l, x ∈ s i) :
    Tendsto (fun i => cut g (s i) (hs i)) l (𝓝 g) := by
  let D := fun i x => ‖(s i).indicator (⇑g) x - g x‖ ^ 2
  have hi : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have ht : Tendsto (fun i => ∫ x, D i x) l (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ ^ 2) _ _ hi
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [he x] with i hx
      simp [D, indicator_of_mem hx]
    · filter_upwards with i
      have h := Lp.aestronglyMeasurable g
      exact (((h.indicator (hs i)).sub h).norm.pow 2)
    · filter_upwards with i
      filter_upwards with x
      by_cases h : x ∈ s i <;> simp [D, h]
  rw [integral_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq : Tendsto (fun i => ‖cut g (s i) (hs i) - g‖ ^ 2) l (𝓝 0) := by
    refine ht.congr fun i => ?_
    rw [sqInt]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (cut g (s i) (hs i)) g, cut_ae g (hs i)] with x hx hy
    simp only [D, hx, Pi.sub_apply, hy]
  simpa using hsq.sqrt


private theorem density (g : H) :
    ∃ a : ℕ → H, Tendsto a atTop (𝓝 g) ∧ (∀ j, Integrable (a j)) ∧
      ∀ j, ∀ᵐ x : ℝ, g x = 0 → a j x = 0 := by
  let s := fun j : ℕ => Icc (-(j : ℝ)) j ∩ {x | ‖g x‖ ≤ j}
  have hs (j) : MeasurableSet (s j) :=
    measurableSet_Icc.inter (measurableSet_le (Lp.stronglyMeasurable g).measurable.norm
      measurable_const)
  refine ⟨fun j => cut g _ (hs j), cut_limit g s hs ?_, ?_, ?_⟩
  · intro x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖g x‖)] with j hx hy
    exact ⟨abs_le.mp hx, hy⟩
  · intro j
    apply Integrable.congr _ (cut_ae g (hs j)).symm
    exact ((finiteLine g j).mono_set inter_subset_left).integrable_indicator (hs j)
  · intro j
    filter_upwards [cut_ae g (hs j)] with x hx
    intro h
    rw [hx, indicator_apply]
    simp [h]

private theorem inverseLimit (F : H ≃L[ℂ] H) (hF : FourierLaw F) (g : H) :
    Tendsto (fun R => eLpNorm (partialInv (F g) R - ⇑g) 2 volume) atTop (𝓝 0) := by
  let G := F g
  let a := fun R : ℝ => cut G (Icc (-R) R) measurableSet_Icc
  have ha : Tendsto a atTop (𝓝 G) :=
    cut_limit G _ _ (fun x => (eventually_ge_atTop |x|).mono fun _ h => abs_le.mp h)
  have hlim : Tendsto (fun R => F.symm (a R)) atTop (𝓝 g) := by
    simpa [G, Function.comp_def] using (F.symm.continuous.tendsto G).comp ha
  refine (tendsto_iff_edist_tendsto_0.mp hlim).congr fun R => ?_
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  refine EventuallyEq.sub ?_ EventuallyEq.rfl
  have hc : ⇑(a R) =ᵐ[volume] (Icc (-R) R).indicator (⇑G) := cut_ae _ _
  have hi := ((finiteLine G R).integrable_indicator measurableSet_Icc).congr hc.symm
  refine (hF.2.1 _ hi).2.trans (Eventually.of_forall fun u => ?_)
  rw [inverseFourier, partialInv, ← integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  filter_upwards [hc] with x hx
  rw [hx]
  by_cases h : x ∈ Icc (-R) R <;> simp only [indicator_apply, h, ite_true, ite_false, mul_zero, G]

private theorem normId (F : H ≃L[ℂ] H) (hF : FourierLaw F) (g : H)
    (l : ℝ → ℂ) (hl : ⇑(F g) =ᵐ[volume] l) :
    (∫ x, ‖l x‖ ^ 2) = 2 * π * ∫ x, ‖g x‖ ^ 2 := by
  rw [← sqInt, ← hF.1, sqInt]
  apply integral_congr_ae
  filter_upwards [hl] with x hx using by rw [hx]

private theorem laplaceResult (F : H ≃L[ℂ] H) (hF : FourierLaw F) (c : ℝ) :
    laplaceLaw F c := by
  obtain ⟨S, hc, hs, T, ht, -, hd⟩ := laplaceCoordinates c 2 (by simp)
  have hn (f : LaplaceSpace c 2) :
      eLpNorm (⇑(T f).val) 1 volume = laplaceNorm c 1 f.val :=
    (eLpNorm_congr_ae (ht f)).trans (zeroExtension c 1 _)
  refine ⟨S, hc, hs, T, ht, hd, ?_, ?_⟩
  · ext y
    exact ⟨by rintro ⟨f,rfl⟩; exact ⟨_, (T f).property, rfl⟩,
      by rintro ⟨g,hg,rfl⟩; exact ⟨T.symm ⟨g,hg⟩, by simp⟩⟩
  intro f
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha, hi, hz⟩ := density (T f).val
    have hm (j) : a j ∈ S := by
      apply (hs _).mpr
      filter_upwards [(hs _).mp (T f).property, hz j] with x hx hy using fun h => hy (hx h)
    let b := fun j => T.symm ⟨a j, hm j⟩
    have hb (j) : (T (b j)).val = a j := by simp [b]
    refine ⟨b, fun j => ⟨le_rfl, by simp, (b j).property.2.2.1, ?_⟩, ?_⟩
    · rw [← hn, hb]
      exact memLp_one_iff_integrable.mpr (hi j)
    · simp_rw [← hd, hb]
      exact tendsto_iff_edist_tendsto_0.mp ha
  · intro hf
    have hi : Integrable (T f).val :=
      memLp_one_iff_integrable.mp ((hn f).trans_lt hf.2.2.2)
    have hl : ⇑(F (T f).val) =ᵐ[volume] fun τ : ℝ => laplace f.val (c + Complex.I*τ) := by
      refine (hF.2.1 _ hi).1.trans (Eventually.of_forall fun τ => ?_)
      refine Eq.trans ?_ (laplaceFourierLine c τ _ hf).symm
      unfold fourier
      apply integral_congr_ae
      filter_upwards [ht f] with x hx using by rw [hx]
    refine ⟨hl, (normId F hF _ _ hl).trans ?_⟩
    unfold halfLine
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    apply integral_congr_ae
    filter_upwards [ht f] with x hx
    by_cases h : 0 < x <;> simp [hx, h]
    rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (inverseLimit F hF (T f).val) (fun _ => bot_le) ?_
    intro R
    refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ (Measure.restrict_le_self
      (s := Ioi (0 : ℝ))))
    apply eLpNorm_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [ht f] with x hx
    intro h
    simp only [laplaceWeight, Pi.sub_apply, smul_sub, smul_smul, ← Real.exp_add,
      neg_mul, neg_add_cancel, Real.exp_zero, one_smul, hx, indicator_of_mem h]

private def reflect : H ≃ H :=
  let r : H → H := Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume)
  have hr : Function.Involutive r := by
    intro g
    apply Lp.ext
    have h (v : H) : ⇑(r v) =ᵐ[volume] fun t => v (-t) :=
      Lp.coeFn_compMeasurePreserving v (Measure.measurePreserving_neg volume)
    refine (h _).trans ?_
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (h g)]
      with x hx
    simpa using hx
  ⟨r,r,hr,hr⟩

private theorem negNorm (g : ℝ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun t => g (-t)) p volume = eLpNorm g p volume := by
  have he : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    measurable_neg.measurableEmbedding neg_injective
  have h := he.eLpNorm_map_measure (μ := volume) (p := p) (g := g)
  rw [(Measure.measurePreserving_neg volume).map_eq] at h
  exact h.symm

private theorem mellinResult (F : H ≃L[ℂ] H) (hF : FourierLaw F) (c : ℝ) :
    mellinLaw F c := by
  obtain ⟨U, hu, -, hd⟩ := mellinCoordinates c 2 (by simp)
  let T := U.trans reflect
  have ht (f : MellinSpace c 2) :
      ⇑(T f) =ᵐ[volume] fun u => Real.exp (c*(-u)) • f.val (Real.exp (-u)) := by
    refine (Lp.coeFn_compMeasurePreserving (U f) (Measure.measurePreserving_neg volume)).trans ?_
    exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (hu f)
  have he (f h : MellinSpace c 2) :
      edist (T f) (T h) = mellinNorm c 2 (⇑f.val - ⇑h.val) :=
    ((Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2)
      (Measure.measurePreserving_neg (volume : Measure ℝ))) (U f) (U h)).trans (hd f h)
  have hn (f : MellinSpace c 2) :
      eLpNorm (⇑(T f)) 1 volume = mellinNorm c 1 f.val := by
    rw [eLpNorm_congr_ae (ht f), ← logSubstitution]
    exact negNorm (fun u => Real.exp (c*u) • f.val (Real.exp u)) _
  refine ⟨T, ht, he, F.surjective.comp T.surjective, ?_⟩
  intro f
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha, hi, -⟩ := density (T f)
    refine ⟨fun j => T.symm (a j), fun j =>
      ⟨le_rfl, by simp, (T.symm (a j)).property.2.2.1, ?_⟩, ?_⟩
    · rw [← hn, T.apply_symm_apply]
      exact memLp_one_iff_integrable.mpr (hi j)
    · simp_rw [← he, T.apply_symm_apply]
      exact tendsto_iff_edist_tendsto_0.mp ha
  · intro hf
    have hi : Integrable (T f) :=
      memLp_one_iff_integrable.mp ((hn f).trans_lt hf.2.2.2)
    have hl : ⇑(F (T f)) =ᵐ[volume] fun τ : ℝ => mellinTransform f.val (c + Complex.I*τ) := by
      refine (hF.2.1 _ hi).1.trans (Eventually.of_forall fun τ => ?_)
      refine Eq.trans ?_ (mellinFourierLine c τ _ hf).symm
      unfold fourier
      refine Eq.trans ?_ (integral_neg_eq_self _ volume)
      apply integral_congr_ae
      filter_upwards [ht f] with x hx
      simp only [hx, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
      <;> rfl
    refine ⟨hl, (normId F hF _ _ hl).trans ?_⟩
    congr 1
    have emb := Real.measurable_exp.measurableEmbedding Real.exp_injective
    have mp : MeasurePreserving Real.exp volume logMeasure := ⟨Real.measurable_exp, map_exp_volume⟩
    refine Eq.trans ?_ (mp.integral_comp emb (fun x => ‖mellinWeight c f.val x‖ ^ 2))
    refine Eq.trans ?_ (integral_neg_eq_self _ volume)
    apply integral_congr_ae
    filter_upwards [ht f] with x hx
    simp only [hx, mellinWeight, Real.log_exp]
    <;> rfl
  · refine (inverseLimit F hF (T f)).congr fun R => ?_
    rw [← logSubstitution]
    refine Eq.trans ?_ (negNorm _ _)
    apply eLpNorm_congr_ae
    filter_upwards [ht f] with x hx
    simp only [Pi.sub_apply, Real.log_exp, neg_neg, smul_sub, smul_smul, ← Real.exp_add,
      neg_mul, mul_neg, neg_add_cancel, Real.exp_zero, one_smul, hx]
    <;> rfl

theorem weightedPlancherel : weightedPlancherelType := by
  obtain ⟨F, hF⟩ := fourierExists
  exact ⟨F, hF, fun c => ⟨laplaceResult F hF c, mellinResult F hF c⟩⟩

end JointExpansions.AN16.Weighted
