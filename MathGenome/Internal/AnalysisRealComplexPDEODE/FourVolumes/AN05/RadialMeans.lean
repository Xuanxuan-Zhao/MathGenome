import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RadialMeans
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_SUBMEAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Filter Metric Real Topology InnerProductSpace
open scoped ENNReal
namespace FourVolumes.AN05.Radial
variable {n : ℕ}

lemma len_cont : Continuous (euclideanLength (n := n)) := by
  unfold euclideanLength
  fun_prop

lemma len_smul {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra 𝕜 ℂ] (c : 𝕜) (x : Cn n) :
    euclideanLength (c • x) = ‖c‖ * euclideanLength x := by
  simp only [euclideanLength, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma len_nonneg (x : Cn n) : 0 ≤ euclideanLength x := Real.sqrt_nonneg _

lemma compact (a : Cn n) {R : ℝ} (hR : 0 ≤ R) : IsCompact (euclideanClosedBall a R) := by
  apply (isCompact_closedBall a R).of_isClosed_subset
  · exact isClosed_le (len_cont.comp (continuous_id.sub continuous_const)) continuous_const
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  exact le_trans (Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => ‖(x-a) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) hx

lemma inBall {x : Cn n} (hx : euclideanLength x ≤ 1) (a : Cn n)
    {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) : a + z • x ∈ euclideanClosedBall a R := by
  change euclideanLength (_ - a) ≤ R
  rw [add_sub_cancel_left, len_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hz

lemma inBallR {x : Cn n} (hx : euclideanLength x ≤ 1) (a : Cn n)
    {r R : ℝ} (hr : r ∈ Icc 0 R) : a + r • x ∈ euclideanClosedBall a R := by
  change euclideanLength (_ - a) ≤ R
  rw [add_sub_cancel_left, len_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_right hr.1 hx).trans hr.2

lemma ballMeas : MeasurableSet (euclideanBall (0 : Cn n) 1) :=
  (isOpen_lt (len_cont.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet

instance : IsFiniteMeasure (ballLaw n) := by
  refine ⟨?_⟩
  rw [ballLaw, Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono (show euclideanBall (0 : Cn n) 1 ⊆
    euclideanClosedBall 0 1 from fun x h => (show euclideanDist x 0 < 1 from h).le))
    ((compact 0 zero_le_one).measure_lt_top (μ := volume))

lemma ballAE : ∀ᵐ x ∂ballLaw n, euclideanLength x ≤ 1 := by
  filter_upwards [ae_restrict_mem (μ := lebesgueVolume n) ballMeas] with x hx
  simpa [euclideanBall, euclideanDist] using (le_of_lt (show euclideanDist x 0 < 1 from hx))

lemma projMeas : Measurable (fun x : Cn n => (euclideanLength x)⁻¹ • x) :=
  len_cont.measurable.inv.smul measurable_id

lemma lawFacts {μ : Measure (Cn n)} (h : IsAveragingLaw μ) :
    IsFiniteMeasure μ ∧ ∀ᵐ x ∂μ, euclideanLength x ≤ 1 := by
  rcases h with rfl|rfl|⟨k,_,_,rfl,hf⟩
  · refine ⟨by unfold sphereLaw; infer_instance, ?_⟩
    apply (ae_map_iff projMeas.aemeasurable (measurableSet_le len_cont.measurable
      measurable_const)).mpr
    filter_upwards with x
    rw [len_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (len_nonneg x)]
    exact inv_mul_le_one
  · exact ⟨inferInstance, ballAE⟩
  exact ⟨hf, (withDensity_absolutelyContinuous _ _).ae_le ballAE⟩

lemma rotate {c : ℂ} (hc : ‖c‖ = 1) :
    MeasurePreserving (fun x : Cn n => c • x) (ballLaw n) (ballLaw n) := by
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { (LinearEquiv.smulOfNeZero ℂ ℂ c hn).restrictScalars ℝ with
      norm_map' := fun z => by change ‖c • z‖ = _; rw [norm_smul, hc, one_mul] }
  have hp : MeasurePreserving (fun x : Cn n => c • x) (lebesgueVolume n) (lebesgueVolume n) :=
    measurePreserving_pi (fun _ : Fin n => volume) (fun _ => volume) (f := fun _ => e)
      (fun _ => e.measurePreserving)
  have h := hp.restrict_preimage ballMeas
  rwa [show (fun x : Cn n => c • x) ⁻¹' euclideanBall 0 1 = euclideanBall 0 1 by
    ext x; simp [euclideanBall, euclideanDist, len_smul, hc]] at h

lemma invariant {μ : Measure (Cn n)} (h : IsAveragingLaw μ) {c : ℂ} (hc : ‖c‖ = 1)
    {g : Cn n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g (c • x) ∂μ) = ∫⁻ x, g x ∂μ := by
  have hp := rotate (n := n) hc
  rcases h with rfl|rfl|⟨k,hk,hr,rfl,_⟩
  · unfold sphereLaw
    erw [lintegral_map (hg.comp hp.measurable) projMeas, lintegral_map hg projMeas,
      ← hp.lintegral_comp (hg.comp projMeas)]
    simp only [Function.comp_apply, len_smul, hc, one_mul, smul_comm c]
  · exact hp.lintegral_comp hg
  erw [lintegral_withDensity_eq_lintegral_mul _ hk (hg.comp hp.measurable),
      lintegral_withDensity_eq_lintegral_mul _ hk hg, ← hp.lintegral_comp (hk.mul hg)]
  exact lintegral_congr (fun x => by simp [hr (c • x) x (by rw [len_smul,hc,one_mul])])

private abbrev angles := Ico (0 : ℝ) (2 * π)
private abbrev mass := ENNReal.ofReal (2 * π)
private lemma mass_ne : mass ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private def avg (f : ℝ → ℝ≥0∞) := (∫⁻ t in angles, f t) / mass

private lemma avg_const (c : ℝ≥0∞) : avg (fun _ => c) = c := by
  rw [avg, setLIntegral_const, Real.volume_Ico, sub_zero,
    ENNReal.mul_div_cancel_right mass_ne ENNReal.ofReal_ne_top]

private lemma shift {v : ℂ → EReal} {r M : ℝ}
    (h : ∀ t, v (circleMap 0 r t) ≤ (M : EReal)) :
    avg (fun t => ((M : EReal) - v (circleMap 0 r t)).toENNReal) =
    ((M : EReal) - extendedCircleMean v 0 r).toENNReal := by
  let b := fun t => v (circleMap 0 r t)
  let B := sSup (b '' angles)
  let A := B.toReal
  let d := fun t => ((A : EReal) - b t).toENNReal
  change avg (fun t => ((M : EReal) - b t).toENNReal) =
    ((M : EReal) - ((A : EReal) - (avg d : EReal))).toENNReal
  have hb : B ≤ (M : EReal) := sSup_le (by rintro _ ⟨t,_,rfl⟩; exact h t)
  have hbt (t) (ht : t ∈ angles) : b t ≤ B := le_sSup (mem_image_of_mem b ht)
  by_cases h0 : B = ⊥
  · have he (C : ℝ) : avg (fun t => ((C : EReal) - b t).toENNReal) = ⊤ := by
      rw [← avg_const ⊤]
      unfold avg
      congr 1
      apply setLIntegral_congr_fun measurableSet_Ico
      intro t ht
      simp [(hbt t ht).trans_eq h0 |>.antisymm bot_le]
    rw [he, show avg d = ⊤ from he A]
    simp
  have ha : (A : EReal) = B := EReal.coe_toReal (hb.trans_lt (EReal.coe_lt_top _)).ne h0
  have hn : 0 ≤ (M : EReal) - A :=
    (EReal.sub_nonneg (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).mpr (ha.le.trans hb)
  let c := ((M : EReal) - A).toENNReal
  have he : avg (fun t => ((M : EReal) - b t).toENNReal) = c + avg d := by
    calc
      _ = avg (fun t => c + d t) := by
        unfold avg
        congr 1
        apply setLIntegral_congr_fun measurableSet_Ico
        intro t ht
        have hn' : 0 ≤ (A : EReal) - b t :=
          (EReal.sub_nonneg (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).mpr
            ((hbt t ht).trans ha.ge)
        dsimp only [c, d]
        rw [← EReal.toENNReal_add hn hn', sub_eq_add_neg (A : EReal), ← add_assoc,
          EReal.sub_add_cancel, sub_eq_add_neg]
      _ = _ := by
        unfold avg
        rw [lintegral_add_left measurable_const, ENNReal.add_div, ← show
          avg (fun _ => c) = (∫⁻ _ in angles, c) / mass from rfl, avg_const]
  rw [he, sub_eq_add_neg (M : EReal), EReal.neg_sub (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _)), ← add_assoc, ← sub_eq_add_neg,
    EReal.toENNReal_add hn (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe]

private def phase (t : ℝ) := Complex.exp (t * Complex.I)
private lemma phase_norm (t) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

private def orbit (u : Cn n → EReal) (a x : Cn n) (M r : ℝ) :=
  avg (fun t => ((M : EReal) - u (a + r • (phase t • x))).toENNReal)

private lemma orbit_zero (u : Cn n → EReal) (a x : Cn n) (M : ℝ) :
    orbit u a x M 0 = ((M : EReal) - u a).toENNReal := by
  simp [orbit,avg_const]

private lemma orbit_mono {D : Set (Cn n)} {u : Cn n → EReal} (hu : IsPlurisubharmonicOn D u)
    {a : Cn n} {R M : ℝ} (hR : 0 ≤ R) (hd : euclideanClosedBall a R ⊆ D)
    (hm : ∀ z ∈ euclideanClosedBall a R, u z ≤ M) {x : Cn n} (hx : euclideanLength x ≤ 1) :
    AntitoneOn (orbit u a x M) (Icc 0 R) := by
  intro r hr s hs hrs
  by_cases h0 : x = 0
  · simp [h0, orbit]
  let L := fun z : ℂ => a + z • x
  have hb : closedBall (0 : ℂ) R ⊆ L ⁻¹' D := by
    intro z hz
    exact hd (inBall hx a (by simpa [mem_closedBall] using hz : ‖z‖ ≤ R))
  have hz := mem_closedBall_self (x := (0 : ℂ)) hR
  have hc := (convex_closedBall (0 : ℂ) R).isPreconnected.subset_connectedComponentIn hz hb
  have hv := hu.2.2 a x h0 0 (hb hz)
  have he (q : ℝ) (hq : q ∈ Icc 0 R) : orbit u a x M q =
      ((M : EReal) - extendedCircleMean (u ∘ L) 0 q).toENNReal := by
    have eq (t : ℝ) : L (circleMap 0 q t) = a + q • (phase t • x) := by
      simp [L, circleMap_zero, mul_smul, phase]
    rw [← shift (fun t => by
      rw [Function.comp_apply, eq]
      exact hm _ (inBallR (by rw [len_smul, phase_norm, one_mul]; exact hx) a hq))]
    simp only [orbit, Function.comp_apply, eq]
  rcases hrs.eq_or_lt with heq|hlt
  · exact heq ▸ le_rfl
  rw [he s hs]
  have hsub := (closedBall_subset_closedBall (x := (0 : ℂ)) hs.2).trans hc
  rcases hr.1.eq_or_lt with heq|hp
  · subst r
    rw [orbit_zero]
    have hi := hv.2.2 0 (hc hz) s (hr.1.trans_lt hlt) hsub
    simp only [Function.comp_apply, zero_smul, add_zero] at hi
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hi)
  rw [he r hr]
  exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (radiusMonotonicity hv hp hrs hsub))

private lemma avginv {μ : Measure (Cn n)} (hμ : IsAveragingLaw μ)
    {g : Cn n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, avg (fun t => g (phase t • x)) ∂μ) = ∫⁻ x, g x ∂μ := by
  have := (lawFacts hμ).1
  have hm : Measurable (Function.uncurry (fun (x : Cn n) (t : ℝ) => g (phase t • x))) :=
    hg.comp (show Continuous (fun p : Cn n × ℝ => phase p.2 • p.1) by unfold phase; fun_prop).measurable
  simp only [avg, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr mass_ne),
    lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [invariant hμ (phase_norm _) hg]
  rw [← ENNReal.div_eq_inv_mul]
  exact avg_const _

private lemma extend {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Zero Y]
    {D : Set X} {f : X → Y} (hd : MeasurableSet D) (hf : Measurable (D.domRestrict f)) :
    Measurable (D.indicator f) := by
  apply measurable_of_restrict_of_restrict_compl hd
  · rwa [show D.domRestrict (D.indicator f) = D.domRestrict f from
      funext (fun x => indicator_of_mem x.property _)]
  · have he : Dᶜ.domRestrict (D.indicator f) = fun _ => 0 :=
      funext (fun x => indicator_of_notMem x.property _)
    rw [he]; exact measurable_const

private lemma integrated {D : Set (Cn n)} {u : Cn n → EReal} (hu : IsPlurisubharmonicOn D u)
    {a : Cn n} {r R : ℝ} (hr : r ∈ Icc 0 R) (hd : euclideanClosedBall a R ⊆ D)
    (M : ℝ) {μ : Measure (Cn n)} (hμ : IsAveragingLaw μ) :
    (∫⁻ x, orbit u a x M r ∂μ) = loss μ u a M r := by
  let g := fun x : Cn n => ((M : EReal) - D.indicator u (a + r • x)).toENNReal
  have hg : Measurable g := (measurable_const.sub ((extend hu.1.measurableSet
    (upperSemicontinuousOn_iff_restrict.mpr hu.2.1.1).measurable).comp
      (show Continuous (fun x : Cn n => a + r • x) by fun_prop).measurable)).ereal_toENNReal
  have he (x : Cn n) (hx : euclideanLength x ≤ 1) :
      g x = ((M : EReal) - u (a + r • x)).toENNReal := by
    unfold g
    rw [indicator_of_mem (hd (inBallR hx a hr))]
  refine Eq.trans ?_ ((avginv hμ hg).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [(lawFacts hμ).2] with x hx
    unfold orbit
    exact congrArg avg (funext (fun t => (he _ (by rw [len_smul, phase_norm, one_mul]; exact hx)).symm))
  apply lintegral_congr_ae
  filter_upwards [(lawFacts hμ).2] with x hx using he x hx

theorem meanBounds : MeanBounds := by
  intro n D u hu a R hR hd
  constructor
  · have ha : a ∈ euclideanClosedBall a R := by
      simpa [euclideanClosedBall, euclideanDist, euclideanLength] using hR
    obtain ⟨x,hx,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨a,ha⟩
      (compact a hR) (hu.2.1.1.mono hd)
    exact ⟨(u x).toReal, fun y hy => (hmax hy).trans (EReal.le_coe_toReal (hu.2.1.2 _ (hd hx)))⟩
  intro M hm μ hμ r hr s hs hrs
  rw [← integrated hu hs hd M hμ, ← integrated hu hr hd M hμ]
  apply lintegral_mono_ae
  filter_upwards [(lawFacts hμ).2] with x hx using orbit_mono hu hR hd hm hx hr hs hrs

private lemma center (a : Cn n) {r : ℝ} (hr : 0 ≤ r) : a ∈ euclideanClosedBall a r := by
  simpa [euclideanClosedBall,euclideanDist,euclideanLength] using hr

private lemma lower {D : Set (Cn n)} {f : Cn n → ℝ}
    (hf : IsPlurisubharmonicOn D (fun x => f x)) {a : Cn n} {r : ℝ}
    (hr : 0 ≤ r) (hd : euclideanClosedBall a r ⊆ D)
    {μ : Measure (Cn n)} (hμ : IsAveragingLaw μ)
    (hi : Integrable (fun x => f (a + r • x)) μ) :
    μ.real univ * f a ≤ ∫ x, f (a + r • x) ∂μ := by
  have := (lawFacts hμ).1
  obtain ⟨⟨M,hm⟩,ht⟩ := meanBounds hf hr hd
  have h := ht M hm μ hμ (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  have hp : ∀ᵐ x ∂μ, 0 ≤ M - f (a + r • x) := by
    filter_upwards [(lawFacts hμ).2] with x hx
    exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (hm _ (inBallR hx a ⟨hr,le_rfl⟩)))
  have ha := sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (hm _ (center a hr)))
  have hh : ENNReal.ofReal (∫ x, M - f (a + r • x) ∂μ) ≤
      ENNReal.ofReal (∫ _ : Cn n, M - f a ∂μ) := by
    erw [ofReal_integral_eq_lintegral_ofReal ((integrable_const M).sub hi) hp,
      ofReal_integral_eq_lintegral_ofReal (integrable_const _) (Eventually.of_forall (fun _ => ha))]
    simp only [loss, zero_smul, add_zero, ← EReal.coe_sub] at h
    exact h
  rw [integral_sub (integrable_const _) hi, integral_const, integral_const,
      smul_eq_mul, smul_eq_mul, ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg ha),
      mul_sub] at hh
  linarith only [hh]

theorem bothSigns : BothSigns := by
  intro n D f hf hn a r hr hd μ hμ
  have := (lawFacts hμ).1
  obtain ⟨M,hM⟩ := (meanBounds hf hr hd).1
  obtain ⟨N,hN⟩ := (meanBounds hn hr hd).1
  have hi : Integrable (fun x => f (a + r • x)) μ := by
    apply (integrable_const (max M N)).mono'
    · have hm := (extend hf.1.measurableSet
        (upperSemicontinuousOn_iff_restrict.mpr hf.2.1.1).measurable).ereal_toReal.comp
          (show Continuous (fun x : Cn n => a + r • x) by fun_prop).measurable
      apply hm.aestronglyMeasurable.congr
      filter_upwards [(lawFacts hμ).2] with x hx
      simp [indicator_of_mem (hd (inBallR hx a ⟨hr,le_rfl⟩))]
    filter_upwards [(lawFacts hμ).2] with x hx
    have hu := inBallR hx a (r := r) (R := r) ⟨hr,le_rfl⟩
    rw [Real.norm_eq_abs, abs_eq_max_neg]
    exact max_le_max (EReal.coe_le_coe_iff.mp (hM _ hu)) (EReal.coe_le_coe_iff.mp (hN _ hu))
  refine ⟨hi, le_antisymm ?_ (lower hf hr hd hμ hi)⟩
  have h := lower hn hr hd hμ hi.neg
  rwa [integral_neg, mul_neg, neg_le_neg_iff] at h

private lemma componentPSH {D : Set (Cn n)} {f : Cn n → ℂ} (ho : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (p : ℂ → ℝ) (hp : Continuous p)
    (hh : ∀ {g : ℂ → ℂ} {z}, AnalyticAt ℂ g z → HarmonicAt (fun w => p (g w)) z) :
    IsPlurisubharmonicOn D (fun x => ↑(p (f x))) := by
  have hcont := hp.comp_continuousOn hf.continuousOn
  have hu := (continuous_coe_real_ereal.comp_continuousOn hcont).upperSemicontinuousOn
  refine ⟨ho, ⟨hu, fun _ _ => EReal.coe_ne_top _⟩, ?_⟩
  intro a v _ L t _
  have hl : Differentiable ℂ L := by unfold L; fun_prop
  have hop := ho.preimage hl.continuous
  let S := connectedComponentIn (L ⁻¹' D) t
  have hm : MapsTo L S D := connectedComponentIn_subset _ _
  have hc : ContinuousOn (fun z => p (f (L z))) S := hcont.comp hl.continuous.continuousOn hm
  have ha : AnalyticOnNhd ℂ (f ∘ L) (L ⁻¹' D) :=
    (hf.comp hl.differentiableOn (mapsTo_preimage _ _)).analyticOnNhd hop
  refine ⟨hop.connectedComponentIn, ⟨hu.comp hl.continuous.continuousOn hm,
    fun _ _ => EReal.coe_ne_top _⟩, ?_⟩
  intro b _ r hr hd
  have hs := sphere_subset_closedBall.trans hd
  have harmonic : HarmonicOnNhd (fun z => p (f (L z))) (closedBall b |r|) := by
    rw [abs_of_pos hr]
    exact fun z hz => hh (ha z (hm (hd hz)))
  apply le_extendedCircleMean hr ⟨(hu.comp hl.continuous.continuousOn hm).mono hs,
    fun _ _ => EReal.coe_ne_top _⟩
  intro g hg hub
  apply EReal.coe_le_coe
  rw [← harmonic.circleAverage_eq]
  apply circleAverage_mono ((hc.mono hs).circleIntegrable hr.le) (hg.circleIntegrable hr.le)
  rw [abs_of_pos hr]
  exact fun z hz => EReal.coe_le_coe_iff.mp (hub z hz)

theorem holomorphicMeans : HolomorphicMeans := by
  intro n D f ho hf
  have hd := (holomorphicIff ho).mp hf
  exact ⟨bothSigns (componentPSH ho hd Complex.re Complex.continuous_re
      (fun h => h.harmonicAt_re))
    (componentPSH ho hd (fun z => -z.re) Complex.continuous_re.neg
      (fun h => h.harmonicAt_re.neg)),
    bothSigns (componentPSH ho hd Complex.im Complex.continuous_im
      (fun h => h.harmonicAt_im))
    (componentPSH ho hd (fun z => -z.im) Complex.continuous_im.neg
      (fun h => h.harmonicAt_im.neg))⟩

lemma ballMass : 0 < ballLaw n univ := by
  rw [ballLaw, Measure.restrict_apply_univ]
  apply IsOpen.measure_pos (volume : Measure (Cn n))
    (isOpen_lt (len_cont.comp (continuous_id.sub continuous_const)) continuous_const)
  exact ⟨0, by simp [euclideanLength]⟩

lemma sphereMass : 0 < sphereLaw n univ := by
  rw [sphereLaw, Measure.map_apply projMeas MeasurableSet.univ, preimage_univ]
  exact ballMass

lemma sphereAE [NeZero n] : ∀ᵐ x ∂sphereLaw n, euclideanLength x = 1 := by
  apply (ae_map_iff projMeas.aemeasurable (measurableSet_eq_fun len_cont.measurable
    measurable_const)).mpr
  have hn : ∀ᵐ x ∂ballLaw n, x ≠ 0 :=
    ae_restrict_of_ae (by simp [lebesgueVolume, ae_iff])
  filter_upwards [hn] with x hx
  have hp : 0 < euclideanLength x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact (norm_pos_iff.mpr (show x i ≠ 0 from hi)).trans_le (Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
  rw [len_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp, inv_mul_cancel₀ hp.ne']

lemma mollifierLaw {ρ : Cn n → ℝ} (h : IsRadialMollifier ρ) :
    let μ := (ballLaw n).withDensity (fun x => ENNReal.ofReal (ρ x))
    IsAveragingLaw μ ∧ IsProbabilityMeasure μ := by
  intro μ
  obtain ⟨hc,hp,hr,hs,hi⟩ := h
  have hint : Integrable ρ (lebesgueVolume n) := by
    by_contra h
    rw [integral_undef h] at hi
    exact zero_ne_one hi
  have hm : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ballLaw, ← lintegral_indicator ballMeas]
    have he : (euclideanBall 0 1).indicator (fun x => ENNReal.ofReal (ρ x)) =
        fun x => ENNReal.ofReal (ρ x) := by
      ext x
      by_cases hx : x ∈ euclideanBall 0 1
      · rw [indicator_of_mem hx]
      have hz : ρ x = 0 := by by_contra h; exact hx (hs h)
      simp [hx,hz]
    rw [he, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hp), hi,
      ENNReal.ofReal_one]
  exact ⟨.inr (.inr ⟨_, hc.continuous.measurable.ennreal_ofReal,
    fun x y hxy => congrArg ENNReal.ofReal (hr x y hxy), rfl, inferInstance⟩), hm⟩

lemma normalizedMeans {D : Set (Cn n)} {u : Cn n → EReal} (hu : IsPlurisubharmonicOn D u)
    {a : Cn n} {R M : ℝ} (hR : 0 ≤ R) (hd : euclideanClosedBall a R ⊆ D)
    (hm : ∀ z ∈ euclideanClosedBall a R, u z ≤ M)
    {μ : Measure (Cn n)} (hμ : IsAveragingLaw μ) (hp : 0 < μ univ) :
    let mean := fun r => (M : EReal) - ↑(loss μ u a M r / μ univ)
    MonotoneOn mean (Icc 0 R) ∧ ∀ r ∈ Icc 0 R, u a ≤ mean r := by
  intro mean
  have := (lawFacts hμ).1
  have hmono : MonotoneOn mean (Icc 0 R) := fun _ hr _ hs hrs =>
    EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (ENNReal.div_le_div_right ((meanBounds hu hR hd).2 M hm μ hμ hr hs hrs) _))
  refine ⟨hmono, fun r hr => le_trans ?_ (hmono (left_mem_Icc.mpr hR) hr hr.1)⟩
  have hn := (EReal.sub_nonneg (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).mpr
    (hm _ (center a hR))
  simp only [mean,loss,zero_smul,add_zero,lintegral_const,
    ENNReal.mul_div_cancel_right hp.ne' (measure_ne_top μ _), EReal.coe_toENNReal hn]
  rw [sub_eq_add_neg (M : EReal) ((M : EReal) - u a),
    EReal.neg_sub (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]

end FourVolumes.AN05.Radial
