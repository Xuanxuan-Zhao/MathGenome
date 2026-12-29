import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C06_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
import Batteries.Tactic.OpenPrivate
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Transport
open RealPrincipal.Geometry SobolevCore
open private coord synth R W norm_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore

variable {n : ℕ}
private lemma field (z : E (n+1) × E (n+1)) :
    principalHamiltonField tau z = timeVector n := by
  have h : HasGradientAt (fun ξ : E (n+1) => ξ 0) (EuclideanSpace.single 0 1) z.2 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (InnerProductSpace.toDual ℝ (E (n+1)) (EuclideanSpace.single 0 1)).hasFDerivAt using 1
    funext ξ
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  exact Prod.ext h.gradient (by change -gradient (Function.const _ (z.2 0)) z.1 = 0; rw [gradient_const, neg_zero])

theorem geometry : geometrySpec := by
  intro n U z
  refine ⟨?_, field z, ?_, ?_⟩
  · constructor
    · rintro ⟨⟨hx,hξ⟩,hz⟩
      refine ⟨hx,hz,?_⟩
      by_contra! h
      apply hξ
      ext i
      cases i using Fin.cases
      · exact hz
      · exact h _
    · rintro ⟨hx,hz,j,hj⟩
      exact ⟨⟨hx,fun he => hj (by rw [he]; rfl)⟩,hz⟩
  · intro a b hab hz hU
    have hc : MapsTo (fun r => shift z (r-a)) (Icc a b) (characteristicSet U tau) := by
      intro r hr
      have e : (shift z (r-a)).2 = z.2 := by simp [shift,timeVector]
      exact ⟨⟨hU r hr, by change (shift z (r-a)).2 ≠ 0; rw [e]; exact hz.1.2⟩,
        by change (shift z (r-a)).2 0 = 0; rw [e]; exact hz.2⟩
    refine ⟨hab,fun r hr => ⟨(hc hr).1,?_⟩,hc⟩
    rw [field]
    simpa [shift] using ((((hasDerivAt_id' r).sub_const a).smul_const
      (timeVector n)).const_add z).hasDerivWithinAt (s := Icc a b)
  · intro γ a b h r hr
    rcases h.1.eq_or_lt with e|hlt
    · have he : r = a := by grind
      simp [he, shift]
    let g := fun t => γ t - (t-a) • timeVector n
    have hd : ∀ t ∈ Icc a b, HasDerivWithinAt g 0 (Icc a b) t := by
      intro t ht
      have d := (h.2.1 t ht).2
      rw [field] at d
      simpa [g] using! d.sub (((hasDerivAt_id' t).sub_const a).smul_const
        (timeVector n)).hasDerivWithinAt
    have he := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hd t ht).differentiableWithinAt)
      (fun t ht => by rw [(hd t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt t ht)]
                      simp) hr (left_mem_Icc.mpr h.1)
    exact sub_eq_iff_eq_add.mp (by simpa [g] using he)

theorem model : modelSpec := by
  intro n s
  refine ⟨coord s, ?_, ?_, ?_, ?_⟩
  · intro x y
    change synth s ((factor n)⁻¹ • (x + y)) = _
    rw [smul_add]
    unfold synth
    rw [map_add]
    rfl
  · intro c x
    change synth s ((factor n)⁻¹ • c • x) = _
    rw [smul_comm]
    unfold synth
    rw [map_smul]
    rfl
  · intro x
    rw [norm_eq, Equiv.symm_apply_apply]
  · intro ψ
    let v := W (-s) (inverseFourierSchwartz n ψ)
    refine ⟨{ toFun := fun x => R n ((factor n)⁻¹ • x) v
              map_add' := by intros; rw [smul_add, map_add]; rfl
              map_smul' := by intros; rw [smul_comm, map_smul]; rfl
              cont := ?_ }, fun x => rfl⟩
    exact (continuous_eval_const (F := TemperedDistribution (E n) ℂ) v).comp ((R n).continuous.comp
      ((continuous_const (y := (factor n)⁻¹)).smul (continuous_id (X := Hilbert n))))

variable {J : Set ℝ} {φ : ℝ → ℝ} {t₀ : ℝ}
private lemma enclose (ho : IsOpen J) (_hc : J.OrdConnected) (ht : t₀ ∈ J)
    (h : Test J φ) :
    ∃ a ∈ J, ∃ b ∈ J, t₀ ∈ Ioo a b ∧ tsupport φ ⊆ Ioo a b := by
  have hk : IsCompact (insert t₀ (tsupport φ)) := h.2.1.isCompact.insert t₀
  have hs : insert t₀ (tsupport φ) ⊆ J := insert_subset ht h.2.2
  obtain ⟨l,hl⟩ := hk.exists_isLeast (insert_nonempty _ _)
  obtain ⟨r,hr⟩ := hk.exists_isGreatest (insert_nonempty _ _)
  obtain ⟨a,c,⟨hal,hlc⟩,ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (hs hl.1))
  obtain ⟨d,b,⟨hdr,hrb⟩,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (hs hr.1))
  obtain ⟨u,hau,hul⟩ := exists_between hal
  obtain ⟨w,hrw,hwb⟩ := exists_between hrb
  have sub : insert t₀ (tsupport φ) ⊆ Ioo u w := fun x hx =>
    ⟨hul.trans_le (hl.2 hx),(hr.2 hx).trans_lt hrw⟩
  exact ⟨u,ha ⟨hau, by order⟩,w,hb ⟨by order,hwb⟩,sub (mem_insert _ _),
    (subset_insert _ _).trans sub⟩

private lemma localize {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (h : ∀ x ∉ Ioo a b, g x = 0) :
    (∫ x, g x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => h x (fun he => hx (Ioo_subset_Ioc_self he)))).symm

private lemma primitive (ho : IsOpen J) (hc : J.OrdConnected) (ht : t₀ ∈ J)
    (h : Test J φ) (hz : (∫ x, φ x) = 0) :
    ∃ F, Test J F ∧ deriv F = φ := by
  obtain ⟨a,ha,b,hb,ht',hs⟩ := enclose ho hc ht h
  have hab := (ht'.1.trans ht'.2).le
  have hv : ∀ x ∉ Ioo a b, φ x = 0 :=
    fun _ hx => image_eq_zero_of_notMem_tsupport (fun e => hx (hs e))
  let F := fun x => ∫ t in a..x, φ t
  have c := h.1.continuous
  have d : ∀ x, HasDerivAt F (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have e : deriv F = φ := funext fun x => (d x).deriv
  have hf : ∀ x ∉ Icc a b, F x = 0 := by
    intro x hx
    rcases lt_or_ge x a with hxa|hxa
    · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_ge hxa.le]
      exact fun y hy => hv y (fun h' => h'.1.not_ge hy.2)
    have hbx := lt_of_not_ge (fun h' => hx ⟨hxa,h'⟩)
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable a b)
      (c.intervalIntegrable b x), ← localize hab hv, hz, zero_add]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hbx.le]
    exact fun y hy => hv y (fun h' => h'.2.not_ge hy.1)
  refine ⟨F, ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (d x).differentiableAt, e.symm ▸ h.1⟩,
    HasCompactSupport.intro isCompact_Icc hf, ?_⟩, e⟩
  exact (closure_minimal (show Function.support F ⊆ Icc a b from
    fun x hx => by_contra fun hn => hx (hf x hn)) isClosed_Icc).trans (hc.out ha hb)

private lemma testSub {ψ : ℝ → ℝ} (h : Test J φ) (k : Test J ψ) (c d : ℝ) :
    Test J (fun t => c * φ t - d * ψ t) :=
  ⟨(contDiff_const.mul h.1).sub (contDiff_const.mul k.1),
    (h.2.1.mul_left (f := fun _ => c)).sub (k.2.1.mul_left (f := fun _ => d)),
    (tsupport_sub _ _).trans (union_subset (tsupport_mul_subset_right.trans h.2.2)
      (tsupport_mul_subset_right.trans k.2.2))⟩

private lemma prodInt {g : ℝ → ℝ} (h : Test J φ) (hg : ContinuousOn g J) :
    Integrable (fun t => φ t * g t) := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)
    (fun t ht => subset_tsupport φ (show φ t ≠ 0 from fun e => ht (by simp [e])))]
  exact (h.1.continuous.continuousOn.mul (hg.mono h.2.2)).integrableOn_compact h.2.1

theorem constant : constantSpec := by
  intro J ho hc t ht T lin diff v tr φ h
  obtain ⟨V,hV,htV,hsub,g,hg,hv,rep⟩ := tr
  let m := ∫ x, φ x
  let q := fun x => T φ - m * g x
  have cq : ContinuousOn q V := continuousOn_const.sub (continuousOn_const.mul hg)
  have ae : ∀ᵐ x, x ∈ V → q x = 0 := by
    apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (cq.locallyIntegrableOn hV.measurableSet)
    intro ψ hd hk hs
    have k : Test J ψ := ⟨hd,hk,hs.trans hsub⟩
    let p := ∫ x, ψ x
    have i : Integrable φ := h.1.continuous.integrable_of_hasCompactSupport h.2.1
    have j : Integrable ψ := hd.continuous.integrable_of_hasCompactSupport hk
    obtain ⟨F,hF,e⟩ := primitive ho hc ht (testSub h k p m) (by
      rw [integral_sub (i.const_mul _) (j.const_mul _), integral_const_mul, integral_const_mul]
      exact sub_eq_zero.mpr (mul_comm p m))
    have he := diff F hF
    rw [e,lin φ ψ h k,rep ψ ⟨hd,hk,hs⟩] at he
    have eq : (fun x => ψ x • q x) = fun x => ψ x * T φ - m * (ψ x * g x) := by
      funext x
      simp only [q,smul_eq_mul]
      ring
    rw [eq, integral_sub (j.mul_const _) ((prodInt ⟨hd,hk,hs⟩ hg).const_mul _),
      integral_mul_const,integral_const_mul]
    exact he
  have eq := Measure.eqOn_open_of_ae_eq (g := fun _ => (0:ℝ))
    ((ae_restrict_iff' hV.measurableSet).mpr ae) hV cq continuousOn_const htV
  rw [← hv]
  exact sub_eq_zero.mp eq

private lemma weak (ho : IsOpen J) (hc : J.OrdConnected) (ht : t₀ ∈ J)
    {w g : ℝ → ℝ} (hg : ∀ a ∈ J, ∀ b ∈ J, IntervalIntegrable g volume a b)
    (hw : ∀ a ∈ J, ∀ b ∈ J, w b = w a + ∫ t in a..b, g t)
    (h : Test J φ) : action w (deriv φ) = -action g φ := by
  obtain ⟨a,ha,b,hb,ht',hs⟩ := enclose ho hc ht h
  have hab := (ht'.1.trans ht'.2).le
  have hv : ∀ x ∉ Ioo a b, φ x = 0 :=
    fun _ hx => image_eq_zero_of_notMem_tsupport (fun e => hx (hs e))
  let W := fun x => w a + ∫ t in a..x, g t
  have ac : AbsolutelyContinuousOnInterval W a b :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => w a) (uIcc a b) from contDiffOn_const).absolutelyContinuousOnInterval.add
      ((hg a ha b hb).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have ap : AbsolutelyContinuousOnInterval φ a b :=
    (h.1.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have ib := ap.integral_mul_deriv_eq_deriv_mul ac
  rw [hv b (by simp),hv a (by simp),zero_mul,zero_mul,sub_zero,zero_sub] at ib
  unfold action
  rw [localize hab (g := fun x => deriv φ x * w x) (fun x hx => by
        rw [deriv_of_notMem_tsupport (fun e => hx (hs e)),zero_mul]),
      localize hab (g := fun x => φ x * g x) (fun x hx => by rw [hv x hx,zero_mul])]
  calc
    _ = ∫ x in a..b, deriv φ x * W x := intervalIntegral.integral_congr fun x hx =>
      congrArg (deriv φ x * ·) (hw a ha x (hc.uIcc_subset ha hb hx))
    _ = -(∫ x in a..b, φ x * deriv W x) := by rw [ib,neg_neg]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(hg a ha b hb).ae_hasDerivAt_integral] with x hx hmem
      exact congrArg (φ x * ·) ((hx (uIoc_subset_uIcc hmem) a left_mem_uIcc).const_add (w a)).deriv

private lemma subtractLinear {w : ℝ → ℝ} (cw : ContinuousOn w J)
    {T : (ℝ → ℝ) → ℝ} (lin : LinearTests J T) :
    LinearTests J (fun ψ => T ψ - action w ψ) := by
  intro α β ha hb c d
  simp only [action]
  rw [lin α β ha hb]
  simp_rw [sub_mul,mul_assoc]
  rw [integral_sub ((prodInt ha cw).const_mul c) ((prodInt hb cw).const_mul d),
      integral_const_mul,integral_const_mul]
  ring

private lemma uniqueness (ho : IsOpen J) (hc : J.OrdConnected) (ht : t₀ ∈ J)
    {w : ℝ → ℝ} (cw : ContinuousOn w J) {T : (ℝ → ℝ) → ℝ}
    (lin : LinearTests J T) (tr : Trace J T t₀ (w t₀))
    (eq : ∀ ψ, Test J ψ → T (deriv ψ) = action w (deriv ψ))
    (h : Test J φ) : T φ = action w φ := by
  let D := fun ψ => T ψ - action w ψ
  have ld : LinearTests J D := subtractLinear cw lin
  have td : Trace J D t₀ 0 := by
    obtain ⟨V,hV,htV,hsub,g,hg,hv,rep⟩ := tr
    refine ⟨V,hV,htV,hsub,fun t => g t - w t,hg.sub (cw.mono hsub),sub_eq_zero.mpr hv,?_⟩
    intro ψ k
    unfold D
    rw [rep ψ k]
    unfold action
    simp_rw [mul_sub]
    rw [integral_sub (prodInt k hg) (prodInt k (cw.mono hsub))]
  have he := constant J ho hc t₀ ht D ld (fun ψ k => sub_eq_zero.mpr (eq ψ k)) 0 td φ h
  exact sub_eq_zero.mp (he.trans (mul_zero _))

theorem evolution : evolutionSpec := by
  intro n J ho hc t₀ ht x f hf u
  have step : ∀ a ∈ J, ∀ b ∈ J, u b = u a + Complex.I • ∫ r in a..b, f r := by
    intro a ha b hb
    unfold u
    rw [add_assoc, ← smul_add, intervalIntegral.integral_add_adjacent_intervals
      (hf t₀ ht a ha) (hf a ha b hb)]
  have cu : ContinuousOn u J := by
    intro t h
    obtain ⟨a,b,ht',hmem,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds h)
    have hab := ht'.1.trans ht'.2
    have hi := hf a (hsub (left_mem_Icc.mpr hab)) b (hsub (right_mem_Icc.mpr hab))
    have hp := intervalIntegral.continuousOn_primitive_interval' hi
      (show t ∈ uIcc a b by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at hp
    have hh : ContinuousOn u (Icc a b) :=
      ((continuousOn_const (c := u t)).add ((continuousOn_const (c := Complex.I)).smul hp)).congr fun y hy =>
        step t h y (hsub hy)
    exact (hh.continuousAt hmem).continuousWithinAt
  have init : u t₀ = x := by simp [u]
  refine ⟨cu,init,?_,?_⟩
  · intro t _
    apply (norm_add_le _ _).trans
    rw [norm_smul,Complex.norm_I,one_mul,intervalIntegral.integral_of_le min_le_max,
      min_comm t t₀,max_comm t t₀]
    exact add_le_add le_rfl intervalIntegral.norm_integral_le_integral_norm_uIoc
  intro L
  let g := fun r => L (Complex.I • f r)
  have ig : ∀ a ∈ J, ∀ b ∈ J, IntervalIntegrable g volume a b := by
    intro a ha b hb
    have hi := (hf a ha b hb).smul Complex.I
    exact ⟨L.integrable_comp hi.1,L.integrable_comp hi.2⟩
  have dw : ∀ a ∈ J, ∀ b ∈ J, (L ∘ u) b = (L ∘ u) a + ∫ r in a..b, g r := by
    intro a ha b hb
    have hi := (hf a ha b hb).smul Complex.I
    simp only [Function.comp_apply,step a ha b hb,map_add]
    congr 1
    have he := L.intervalIntegral_comp_comm hi
    simp only [Pi.smul_apply,intervalIntegral.integral_smul] at he
    exact he.symm
  have hw := fun φ (h : Test J φ) => weak ho hc ht ig dw h
  refine ⟨hw,?_⟩
  intro T lin tr eq φ h
  apply uniqueness ho hc ht (L.continuous.comp_continuousOn cu) lin _ _ h
  · simpa only [Function.comp_apply,init] using tr
  · intro ψ k
    exact (eq ψ k).trans (hw ψ k).symm


theorem symbol : symbolSpec := by
  intro n x ξ
  let L := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ξ))
  have e : (fun y => Complex.exp (Complex.I * (dot y ξ : ℂ))) =
      (fun y => Complex.exp (L y)) := by
    funext y
    unfold dot
    rw [real_inner_comm]
    rfl
  unfold D
  rw [e,L.hasFDerivAt.cexp.fderiv,smul_apply,smul_eq_mul]
  have h : L (EuclideanSpace.single 0 1) = Complex.I * (ξ 0 : ℂ) := by
    change Complex.I * (inner ℝ ξ (EuclideanSpace.single 0 1) : ℝ) = _
    rw [real_inner_comm,EuclideanSpace.inner_single_left]
    simp
  rw [h, ← congrFun e x]
  unfold tau
  linear_combination -Complex.exp (Complex.I * (dot x ξ : ℂ)) * (ξ 0 : ℂ) * Complex.I_sq

theorem tensor : tensorSpec := by
  intro n s
  obtain ⟨e,add,sm,norm,eval⟩ := model n s
  refine ⟨e,add,sm,norm,?_⟩
  intro J ho hc t ht x f hf u
  obtain ⟨cu,init,est,sol⟩ := evolution n J ho hc t ht x f hf
  refine ⟨cu,init,?_,?_⟩
  · intro r hr
    simp only [norm]
    exact est r hr
  intro ψ A w g
  obtain ⟨B,hB⟩ := eval ψ
  let L := A.comp (B.restrictScalars ℝ)
  have hl : ∀ y, L y = A ((e y).val ψ) := fun y => congrArg A (hB y)
  have hw : w = L ∘ u := funext fun r => (hl _).symm
  have hg : g = fun r => L (Complex.I • f r) := by
    funext r
    rw [hl,sm]
    rfl
  rw [hw,hg,← hl]
  refine ⟨⟨J,ho,ht,Subset.rfl,L ∘ u,L.continuous.comp_continuousOn cu,?_,fun _ _ => rfl⟩,
    sol L⟩
  exact congrArg L init
theorem classification : classificationSpec := by
  intro J ho hc t ht w cw T lin eq
  have ex : ∃ ψ, Test J ψ ∧ (∫ x, ψ x) ≠ 0 := by
    by_contra! hn
    have c : ContinuousOn (fun _ : ℝ => (1:ℝ)) J := continuousOn_const
    have ae : ∀ᵐ x, x ∈ J → (1:ℝ) = 0 := by
      apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (c.locallyIntegrableOn ho.measurableSet)
      intro ψ hd hk hs
      simpa only [smul_eq_mul,mul_one] using hn ψ ⟨hd,hk,hs⟩
    exact one_ne_zero (Measure.eqOn_open_of_ae_eq (g := fun _ => (0:ℝ))
      ((ae_restrict_iff' ho.measurableSet).mpr ae) ho c continuousOn_const ht)
  obtain ⟨ψ,k,hp⟩ := ex
  let D := fun φ => T φ - action w φ
  let p := ∫ x, ψ x
  let c := D ψ / p
  have rep : ∀ φ, Test J φ → T φ = action (fun r => w r + c) φ := by
    intro φ h
    have i : Integrable φ := h.1.continuous.integrable_of_hasCompactSupport h.2.1
    have j : Integrable ψ := k.1.continuous.integrable_of_hasCompactSupport k.2.1
    let m := ∫ x, φ x
    obtain ⟨F,hF,e⟩ := primitive ho hc ht (testSub h k p m) (by
      rw [integral_sub (i.const_mul _) (j.const_mul _), integral_const_mul, integral_const_mul]
      exact sub_eq_zero.mpr (mul_comm p m))
    have he : D (deriv F) = 0 := sub_eq_zero.mpr (eq F hF)
    have ld : LinearTests J D := subtractLinear cw lin
    rw [e,ld φ ψ h k] at he
    have hd : D φ = m * c := by
      unfold c
      rw [← mul_div_assoc,eq_div_iff hp,mul_comm]
      exact sub_eq_zero.mp he
    unfold action
    simp_rw [mul_add]
    rw [integral_add (prodInt h cw) (i.mul_const c),integral_mul_const,add_comm]
    exact sub_eq_iff_eq_add.mp hd
  exact ⟨c,⟨J,ho,ht,Subset.rfl,fun r => w r + c,cw.add continuousOn_const,rfl,rep⟩,rep⟩

end JointExpansions.AN19.Transport
