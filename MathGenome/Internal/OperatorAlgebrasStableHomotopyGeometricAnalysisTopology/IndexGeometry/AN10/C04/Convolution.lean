import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Translations

noncomputable section
namespace IndexGeometry.AN10.C04
open MeasureTheory Haar HaarIntegration D11.Ch21 Filter
open scoped Topology
universe u
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

private abbrev Index (G : Type u) [Group G] [TopologicalSpace G] :=
  OrderDual {V : Set G // V ∈ 𝓝 (1 : G)}

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private lemma distance (x y : ScalarLp μ 1) (f g : G → ℂ)
    (hx : ⇑x =ᵐ[μ] f) (hy : ⇑y =ᵐ[μ] g) :
    dist x y = ∫ s, ‖f s - g s‖ ∂μ := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub x y, hx, hy] with s hs hf hg
  exact congrArg norm (hs.trans (congrArg₂ (· - ·) hf hg))

include hμ in
private lemma estimate (w f b : Cc G) (K : G × G → ℂ) (B : G × G → G)
    (hc : Continuous K) (hb : Continuous B)
    (hk : ∀ s t, K (s,t) ≠ 0 → ∃ y ∈ tsupport f, B (y,t) = s)
    (hw : (∫ t, w t ∂μ) = 1) (hn : (∫ t, ‖w t‖ ∂μ) = 1)
    (he : ∀ s, b s = ∫ t, w t * K (s,t) ∂μ)
    {r : ℝ} (hr : ∀ t ∈ tsupport w, (∫ s, ‖K (s,t) - f s‖ ∂μ) ≤ r) :
    (∫ s, ‖b s - f s‖ ∂μ) ≤ r := by
  let F := fun p : G × G => w p.2 * (K p - f p.1)
  have hf : Continuous F := (w.continuous.comp continuous_snd).mul
    (hc.sub (f.continuous.comp continuous_fst))
  have hs : HasCompactSupport F := by
    have hp := f.hasCompactSupport.prod w.hasCompactSupport
    apply HasCompactSupport.intro (hp.union (hp.image (hb.prodMk continuous_snd)))
    rintro ⟨s,t⟩ h
    change w t * (K (s,t) - f s) = 0
    by_cases ht : w t = 0
    · rw [ht,zero_mul]
    have ht' := subset_tsupport w ht
    have hz : f s = 0 := by
      by_contra hnz
      exact h (.inl ⟨subset_tsupport f hnz, ht'⟩)
    have hz' : K (s,t) = 0 := by
      by_contra hnz
      obtain ⟨y,hy,e⟩ := hk s t hnz
      exact h (.inr ⟨(y,t),⟨hy,ht'⟩,Prod.ext e rfl⟩)
    simp [hz,hz']
  have wi := (vectorIntegral.{u,0,0} μ hμ w w.continuous w.hasCompactSupport).1
  have fi := (fubini μ hμ μ hμ F hf hs).1
  have eq (s : G) : b s - f s = ∫ t, F (s,t) ∂μ := by
    have hi := wi.mul_const (f s)
    have hi' : Integrable (fun t => w t * K (s,t)) μ := by
      convert (fi s).add hi using 1
      ext t
      simp [F,mul_sub]
    simp only [F,mul_sub,integral_sub hi' hi,integral_mul_const,hw,one_mul,he]
  obtain ⟨_,_,hi,hj,swap⟩ := fubini μ hμ μ hμ (fun p => ‖F p‖) hf.norm hs.norm
  have bi := (vectorIntegral.{u,0,0} μ hμ b b.continuous b.hasCompactSupport).1
  have gi := (vectorIntegral.{u,0,0} μ hμ f f.continuous f.hasCompactSupport).1
  refine (integral_mono (bi.sub gi).norm hi (fun s => ?_)).trans (swap.le.trans ?_)
  · change ‖b s - f s‖ ≤ _
    rw [eq]
    exact norm_integral_le_integral_norm _
  refine (integral_mono hj (wi.norm.mul_const r) (fun t => ?_)).trans_eq ?_
  · simp only [F,norm_mul,integral_const_mul]
    by_cases h : w t = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hr t (subset_tsupport w h)) (norm_nonneg _)
  · rw [integral_mul_const, hn, one_mul]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private lemma converge (i : Cc G →ₗ[ℂ] ScalarLp μ 1) (hd : DenseRange i)
    (w : Index G → Cc G) (hs : ∀ V, tsupport (w V) ⊆ (OrderDual.ofDual V).val)
    (M : Index G → ScalarLp μ 1 → ScalarLp μ 1)
    (hm : ∀ V x y, dist (M V x) (M V y) ≤ dist x y)
    (T : G → ScalarLp μ 1 → ScalarLp μ 1)
    (hc : ∀ f, Continuous (fun t => T t f))
    (ho : ∀ f, T 1 f = f)
    (he : ∀ V f r, (∀ t ∈ tsupport (w V), dist (T t (i f)) (i f) ≤ r) →
      dist (M V (i f)) (i f) ≤ r)
    (x : ScalarLp μ 1) : Tendsto (fun V => M V x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨f,hf⟩ := Metric.denseRange_iff.mp hd x _ hp
  have h : {t | dist (T t (i f)) (i f) < ε / 3} ∈ 𝓝 (1 : G) :=
    ((hc (i f)).continuousAt.preimage_mem_nhds (by
      rw [ho]
      exact Metric.ball_mem_nhds _ hp))
  let U : Index G := OrderDual.toDual ⟨_,h⟩
  filter_upwards [eventually_ge_atTop U] with V hv
  have hsub : (OrderDual.ofDual V).val ⊆ {t | dist (T t (i f)) (i f) < ε / 3} := hv
  have hb := he V f (ε / 3) (fun t ht => le_of_lt (hsub (hs V ht)))
  refine (dist_triangle4 (M V x) (M V (i f)) (i f) x).trans_lt ?_
  rw [dist_comm (i f) x]
  linarith [hm V x (i f)]

include hμ in
private lemma rightFormula (w f : Cc G) (s : G) :
    (∫ t, f t * w (t⁻¹*s) ∂μ) =
    ∫ t, w t * ((delta μ t)⁻¹ • f (s*t⁻¹)) ∂μ := by
  rw [← (changes μ hμ (fun t => f t * w (t⁻¹*s))).1 s]
  have e := (changes μ hμ (fun t => f (s*t⁻¹) * w ((s*t⁻¹)⁻¹*s))).2.2
  simp only [inv_inv] at e
  refine e.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  simp [Haar.delta,mul_comm,mul_left_comm,mul_assoc]

theorem convolution : Spec.convolution.{u} := by
  refine ⟨Translations.leftOrbits, ?_⟩
  intro G _ _ _ _ _ μ hμ
  obtain ⟨i,c,a,m,j,complete,hd,rep,cv,ad,aa,rev,mi,ji,assoc,bound,iso,jj,jm⟩ :=
    Convolution.groupAlgebra μ hμ
  obtain ⟨w,hw⟩ := Translations.cutoffs μ hμ
  have hn (V) : (∫ t, ‖w V t‖ ∂μ) = 1 := by
    have hi := (vectorIntegral.{u,0,0} μ hμ (w V) (w V).continuous (w V).hasCompactSupport).1
    refine (integral_congr_ae (g := fun t => RCLike.re (w V t)) ?_).trans ?_
    · filter_upwards with t
      obtain ⟨r,hr,e⟩ := (hw V).2.1 t
      rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
      rfl
    · rw [integral_re hi,(hw V).2.2,RCLike.one_re]
  have normOne (V) : ‖i (w V)‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    exact (integral_congr_ae ((rep (w V)).fun_comp norm)).trans (hn V)
  refine ⟨i,c,a,m,j,complete,hd,rep,cv,ad,aa,rev,mi,ji,assoc,bound,iso,jj,jm,w,
    fun V => ⟨(hw V).1,(hw V).2.1,(hw V).2.2,normOne V⟩,?_⟩
  intro x
  constructor
  · refine converge μ i hd w (fun V => (hw V).1) (fun V y => m (i (w V)) y)
      ?_ (fun t y => Haar.leftTranslation μ hμ 1 t y) (Translations.leftOrbits μ hμ 1 (by simp)).2 ?_ ?_ x
    · intro V y z
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      simpa only [normOne,one_mul] using bound (i (w V)) (y-z)
    · intro y
      apply Lp.ext
      filter_upwards [leftTranslation_ae μ hμ 1 1 y] with s e
      simpa using e
    · intro V f r hr
      rw [mi,distance μ _ _ _ _ (rep _) (rep _)]
      refine estimate μ hμ (w V) f (c (w V) f) (fun p => f (p.2⁻¹*p.1))
        (fun p => p.2*p.1) (by fun_prop) (by fun_prop) ?_ (hw V).2.2 (hn V)
        (cv _ _) ?_
      · intro s t h
        exact ⟨_,subset_tsupport f h,mul_inv_cancel_left t s⟩
      · intro t ht
        have hp : MeasurePreserving (fun s => t⁻¹*s) μ μ :=
          ⟨(continuous_const_mul _).measurable,
            HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
        have e := (leftTranslation_ae μ hμ 1 t (i f)).trans
          (hp.quasiMeasurePreserving.ae_eq_comp (rep f))
        exact (distance μ _ _ _ _ e (rep f)).symm.le.trans (hr t ht)
  · refine converge μ i hd w (fun V => (hw V).1) (fun V y => m y (i (w V)))
      ?_ (Haar.rightTranslation μ hμ) (Translations.rightOrbits μ hμ).2 ?_ ?_ x
    · intro V y z
      rw [dist_eq_norm,dist_eq_norm,← sub_apply,← map_sub]
      simpa only [normOne,mul_one] using bound (y-z) (i (w V))
    · intro y
      apply Lp.ext
      filter_upwards [rightTranslation_ae μ hμ 1 y] with s e
      have ho : delta μ 1 = 1 := ModularProperties.map_one μ hμ
      simpa only [ho,inv_one,mul_one,one_smul] using e
    · intro V f r hr
      rw [mi,distance μ _ _ _ _ (rep _) (rep _)]
      refine estimate μ hμ (w V) f (c f (w V))
        (fun p => (delta μ p.2)⁻¹ • f (p.1*p.2⁻¹)) (fun p => p.1*p.2)
        ?_ (by fun_prop) ?_ (hw V).2.2 (hn V)
        (fun s => (cv _ _ s).trans (rightFormula μ hμ _ _ s)) ?_
      · exact (((ModularProperties.continuous μ hμ).comp continuous_snd).inv₀
          (fun p => (delta_spec μ hμ p.2).1.ne')).smul
            (f.continuous.comp (continuous_fst.mul continuous_snd.inv))
      · intro s t h
        refine ⟨s*t⁻¹,subset_tsupport f ?_,inv_mul_cancel_right s t⟩
        intro e
        exact h (by rw [e,smul_zero])
      · intro t ht
        have hp : QuasiMeasurePreserving (fun s => s*t⁻¹) μ μ := by
          refine ⟨(continuous_id.mul_const t⁻¹).measurable, ?_⟩
          change ModularFunction.rightTranslatedMeasure μ t ≪ μ
          rw [((ModularFunction.factor_iff_measure_eq μ t _).mp
            (ModularFunction.modularFunction_spec μ hμ t)).2]
          exact Measure.smul_absolutelyContinuous
        have e := (rightTranslation_ae μ hμ t (i f)).trans
          ((hp.ae_eq_comp (rep f)).fun_comp (fun z => (delta μ t)⁻¹ • z))
        exact (distance μ _ _ _ _ e (rep f)).symm.le.trans (hr t ht)

end IndexGeometry.AN10.C04
