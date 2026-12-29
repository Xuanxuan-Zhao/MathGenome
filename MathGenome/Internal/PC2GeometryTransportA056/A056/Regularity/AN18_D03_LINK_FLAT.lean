import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_LINK_FLAT
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.LinkStability
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SimonsIdentity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.LinkIntegration
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatLinkClassification
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SmoothSupportSides
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MassRatioData
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.LinkStability
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace A056.LinkFlat
open SmoothLink SmoothLink.Geo SmoothLink.Integration
variable {m : ℕ} {S : Set (E (m+1))} {T : E (m+1) → Submodule ℝ (E (m+1))}
  {ν : E (m+1) → E (m+1)}

lemma chartAt (hs : IsLink S T) {x} (hx : x ∈ S) :
    ∃ c : LinkChart S T, ∃ a ∈ c.D, c.p a = x := by
  obtain ⟨D,O,p,hd,ho,hxO,e,b,hp,hT⟩ := hs.2.2 x hx
  exact ⟨⟨D,O,p,hd,ho,e,b,hp,hT⟩,show x ∈ p '' D by rw [e]; exact ⟨hx,hxO⟩⟩

/-- Extend the smooth pullback through a local inverse of the projected chart. -/
lemma extendTest (hs : IsLink S T) {u : E (m+1) → ℝ} (hu : Smooth S u)
    (x) (hx : x ∈ S) :
    ∃ (f : E (m+1) → ℝ) (O : Set (E (m+1))),
      O ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ f O ∧ ∀ᶠ y in 𝓝 x, y ∈ S → f y = u y := by
  obtain ⟨c,a,ha,rfl⟩ := chartAt hs hx
  let L := pinv (fderiv ℝ c.p a)
  let e := ContinuousLinearEquiv.refl ℝ (E (m-1))
  have hd : HasFDerivAt (L ∘ c.p) e.toContinuousLinearMap a := by
    have he : e.toContinuousLinearMap = L.comp (fderiv ℝ c.p a) :=
      ContinuousLinearMap.ext fun z => (pinv_left (c.tangent a ha).1 z).symm
    rw [he]
    exact L.hasFDerivAt.comp a ((c.smooth.contDiffAt
      (c.domain.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have sm (b) (hb : b ∈ c.D) : ContDiffAt ℝ ∞ (L ∘ c.p) b :=
    L.contDiff.contDiffAt.comp b (c.smooth.contDiffAt (c.domain.mem_nhds hb))
  let R := (sm a ha).toOpenPartialHomeomorph _ hd (by simp)
  have hR : a ∈ R.source := (sm a ha).mem_toOpenPartialHomeomorph_source hd (by simp)
  have hi : (fderiv ℝ (L ∘ c.p) a).IsInvertible := ⟨e,hd.fderiv.symm⟩
  have ht : Tendsto (R.symm ∘ L) (𝓝 (c.p a)) (𝓝 a) := by
    have h := (R.continuousAt_symm (R.map_source hR)).tendsto
    rw [R.left_inv hR] at h
    exact h.comp L.continuous.continuousAt
  let f := (u ∘ c.p) ∘ R.symm ∘ L
  refine ⟨f,{y | ContDiffAt ℝ ∞ f y},?_,fun y hy => ContDiffAt.contDiffWithinAt hy,?_⟩
  · have hcont := ((sm a ha).fderiv_right (by simp : ∞ + 1 ≤ ∞)).continuousAt
    filter_upwards [ht.eventually (c.domain.eventually_mem ha),
      ht.eventually (hcont.eventually hi.eventually_nhds),
      L.continuous.continuousAt.preimage_mem_nhds (R.open_target.mem_nhds (R.map_source hR))]
      with y hy hinv hyr
    obtain ⟨d,he⟩ := hinv
    have h := sm _ hy
    have h' := (h.differentiableAt (by simp)).hasFDerivAt
    rw [← he] at h'
    exact ((smooth_pullback c hu).contDiffAt (c.domain.mem_nhds hy)).comp y
      ((R.contDiffAt_symm hyr h' h).comp y L.contDiff.contDiffAt)
  · rw [← eventually_nhdsWithin_iff, ← chart_nhds c ha]
    exact eventually_map.mpr ((R.open_source.eventually_mem hR).mono fun b hb =>
      congrArg (u ∘ c.p) (R.left_inv hb))

lemma finiteArea (hs : IsLink S T) (hk : IsCompact S) : IsFiniteMeasure (linkArea S) := by
  constructor
  rw [linkArea,Measure.restrict_apply_univ]
  apply hk.measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨c,a,ha,rfl⟩ := chartAt hs hx
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.domain.mem_nhds ha)
  have hb := (Metric.ball_subset_closedBall.trans hsub)
  refine ⟨c.p '' Metric.ball a r,?_,?_⟩
  · rw [← chart_nhds c ha]
    exact image_mem_map (Metric.ball_mem_nhds a hr)
  rw [Integration.density hs c _ Metric.isOpen_ball hb]
  have hi : IntegrableOn (columnJacobianAt c.p) (Metric.ball a r) (euclideanVolume _) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall a r)
      (fun b h => (smooth_jac c (hsub h)).continuousAt.continuousWithinAt)).mono_set
        Metric.ball_subset_closedBall
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable hi.1
    (Eventually.of_forall fun x => columnJacobianAt_nonneg _ x)).mpr hi)

lemma qSmooth (g : Geo S T ν) : Smooth S (Q S T ν) :=
  (smAmb g.famB g.famB).congrS fun _ hx => g.normQ hx

lemma qShape (g : Geo S T ν) {x} (hx : x ∈ S) :
    Q S T ν x = ∑ i, ‖shape S T ν x (frame T x i)‖ ^ 2 := by
  rw [g.normQ hx,g.traceEq hx (std T x) g.famB g.famB]
  apply Finset.sum_congr rfl
  intro i _
  rw [shape,norm_neg,real_inner_self_eq_norm_sq]
  rfl

lemma ambCS {n : ℕ} (A L : E n → E n → E n) (x) :
    amb A L x ^ 2 ≤ amb A A x * amb L L x := by
  unfold amb
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => real_inner_self_nonneg)
    (fun _ _ => real_inner_self_nonneg)
  intro i _
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

/-- Differentiate the square of the regularized norm in each frame direction. -/
lemma gradBound (g : Geo S T ν) {ψ : E (m+1) → ℝ} (hψ : Smooth S ψ)
    {t : ℝ} (ht : 0 < t) (he : ∀ x, ψ x ^ 2 = Q S T ν x + t)
    {x} (hx : x ∈ S) :
    ‖SmoothLink.gradient S T ψ x‖ ^ 2 ≤ tensorNorm T (covariant S T (secondForm S T ν)) x ^ 2 := by
  rw [g.gradQ hx,← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; unfold SmoothLink.gradient
  rw [inner_sum]
  apply Finset.sum_le_sum
  intro i _
  let v := frame T x i
  let X := P T v
  have hX : TangentField S T X := g.parallel v
  have d := g.extD hx hX ((hψ.smulS hψ).subS (smoothConst t)) (b := Q S T ν)
    (fun y _ => by simp only [smul_eq_mul,← sq,he,add_sub_cancel_right])
  rw [g.subD hx hX (hψ.smulS hψ) (smoothConst t),g.constD hx hX,
    g.smulD hx hX hψ hψ,g.firstQ hx hX,sub_zero] at d
  simp only [smul_eq_mul] at d
  have eq : ψ x * D S X ψ x = amb (B S T ν) (J S T ν X) x := by linarith
  have h := ambCS (B S T ν) (J S T ν X) x
  rw [← eq,mul_pow,he,← g.normQ hx] at h
  have pos : 0 < Q S T ν x + t := add_pos_of_nonneg_of_pos (sq_nonneg _) ht
  have hn : 0 ≤ amb (J S T ν X) (J S T ν X) x :=
    Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  have hfix : project T x v = v := fixP (std T x i).prop
  rw [real_inner_smul_right,← gradient_pair,hfix]
  change fderivWithin ℝ ψ S x v * fderivWithin ℝ ψ S x v ≤ _
  have hh : D S X ψ x ^ 2 ≤ amb (J S T ν X) (J S T ν X) x :=
    le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht.le) hn)) pos
  simpa only [D,X,P,hfix,sq] using hh

def Stable (S : Set (E (m+1))) (T : E (m+1) → Submodule ℝ (E (m+1)))
    (ν : E (m+1) → E (m+1)) : Prop :=
  ∀ ψ : E (m+1) → ℝ, Smooth S ψ →
    linkIntegral S (fun x => Q S T ν x * ψ x ^ 2) ≤
    linkIntegral S (fun x => ‖SmoothLink.gradient S T ψ x‖ ^ 2) +
    (((m : ℝ) - 2) / 2) ^ 2 * linkIntegral S (fun x => ψ x ^ 2)

lemma integrableLink (hs : IsLink S T) (hk : IsCompact S)
    {f : E (m+1) → ℝ} (hf : ContinuousOn f S) : Integrable f (linkArea S) := by
  have h := (finiteArea hs hk).measure_univ_lt_top
  rw [linkArea,Measure.restrict_apply_univ] at h
  exact hf.integrableOn_of_subset_isCompact hk hk.measurableSet Subset.rfl h.ne

/-- Use t = ε². Simons gives an integrable upper bound on the gradient term,
and the error in stability is linear in t. -/
lemma vanishIntegral (lo : 2 ≤ m) (hi : m ≤ 6) (hs : IsLink S T) (hk : IsCompact S)
    (hn : LinkNormal S T ν) (hm : MinH S T ν) (st : Stable S T ν) :
    linkIntegral S (Q S T ν) ≤ 0 := by
  let g := linkGeo hs hn
  let q := Q S T ν
  let μ := linkArea S
  let k := (((m : ℝ) - 2) / 2) ^ 2
  let c := (m : ℝ) - 1
  let l := scalarLaplacian S T q
  have : IsFiniteMeasure μ := finiteArea hs hk
  have qs : Smooth S q := qSmooth g
  have qc : ContinuousOn q S := fun _ hx => (qs.diff hx).continuousWithinAt
  have qi : Integrable q μ := integrableLink hs hk qc
  have q2 : Integrable (fun x => q x ^ 2) μ := integrableLink hs hk (qc.pow 2)
  have qn (x) : 0 ≤ q x := sq_nonneg _
  have aeS : ∀ᵐ x ∂μ, x ∈ S := ae_restrict_mem hk.measurableSet
  obtain ⟨il,zl⟩ : Integrable l μ ∧ (∫ x, l x ∂μ) = 0 := Integration.integral hs hk qs
  have hbound (t : ℝ) (ht : 0 < t) :
      (c-k) * (∫ x, q x ∂μ) ≤ k * (μ.real univ * t) := by
    let ψ := fun x => Real.sqrt (q x + t)
    have pos (x) := add_pos_of_nonneg_of_pos (qn x) ht
    have he (x) : ψ x ^ 2 = q x + t := Real.sq_sqrt (pos x).le
    have hψ : Smooth S ψ := by
      intro x hx
      obtain ⟨f,hf,ef⟩ := qs x hx
      refine ⟨_,(hf.add (contDiffAt_const (c := t))).sqrt ?_,?_⟩
      · simpa only [← ef.eq_of_nhdsWithin hx] using (pos x).ne'
      · filter_upwards [ef] with y hy using congrArg (fun r => Real.sqrt (r+t)) hy
    have isum : Integrable (fun x => (1/2 : ℝ)*l x + q x^2) μ :=
      (il.const_mul _).add q2
    have hgrad : (∫ x, ‖SmoothLink.gradient S T ψ x‖ ^ 2 ∂μ) ≤
        ∫ x, (1/2 : ℝ) * l x + q x ^ 2 - c * q x ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (isum.sub (qi.const_mul c))
      filter_upwards [aeS] with x hx
      apply (gradBound g hψ ht he hx).trans
      have eq : (1/2 : ℝ) * l x = tensorNorm T (covariant S T (secondForm S T ν)) x ^ 2 +
          c * q x - q x ^ 2 := (simonsIdentity hs hn hm x hx).2
      simp only [Pi.sub_apply]
      linarith
    rw [integral_sub isum (qi.const_mul c),
      integral_add (il.const_mul (1/2 : ℝ)) q2, integral_const_mul, integral_const_mul, zl] at hgrad
    have hst : (∫ x, q x * ψ x ^ 2 ∂μ) ≤
        (∫ x, ‖SmoothLink.gradient S T ψ x‖ ^ 2 ∂μ) + k * (∫ x, ψ x ^ 2 ∂μ) := st ψ hψ
    have hl : (∫ x, q x ^ 2 ∂μ) ≤ ∫ x, q x * ψ x ^ 2 ∂μ := by
      simp_rw [he, mul_add, ← sq]
      exact integral_mono q2 (q2.add (qi.mul_const t))
        (fun x => le_add_of_nonneg_right (mul_nonneg (qn x) ht.le))
    have hr : (∫ x, ψ x ^ 2 ∂μ) = (∫ x, q x ∂μ) + μ.real univ * t := by
      simp_rw [he]
      rw [integral_add qi (integrable_const t),integral_const,smul_eq_mul]
    rw [hr] at hst
    linarith
  have hp : 0 < c-k := by
    unfold c k
    interval_cases m <;> norm_num
  have hlim : Tendsto (fun t : ℝ => k * (μ.real univ * t)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => k * (μ.real univ * t)) (𝓝[>] 0)
        (𝓝 (k * (μ.real univ * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul nhdsWithin_le_nhds)
    rwa [mul_zero,mul_zero] at hh
  exact nonpos_of_mul_nonpos_right (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono
    fun t ht => hbound t ht)) hp

lemma flat (lo : 2 ≤ m) (hi : m ≤ 6) (hs : IsLink S T) (hk : IsCompact S)
    (hn : LinkNormal S T ν) (hm : MinH S T ν) (st : Stable S T ν) :
    ∀ x ∈ S, ∀ a : Fin 2 → E (m+1), (∀ i, a i ∈ T x) → secondForm S T ν x a = 0 := by
  let g := linkGeo hs hn
  have qc : ContinuousOn (Q S T ν) S := fun _ hx => ((qSmooth g).diff hx).continuousWithinAt
  have qi : Integrable (Q S T ν) (linkArea S) := integrableLink hs hk qc
  have qz (x) (hx : x ∈ S) : Q S T ν x = 0 := by
    by_contra h
    have ev : ∀ᶠ y in 𝓝[S] x, Q S T ν y ≠ 0 :=
      (qc x hx).eventually (isOpen_ne.eventually_mem h)
    obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
    apply (vanishIntegral lo hi hs hk hn hm st).not_gt
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) qi).mpr
    have hu := Integration.positive hs ho ⟨x,hx,hxU⟩
    apply hu.trans_le
    rw [linkArea,Measure.restrict_apply ho.measurableSet,Measure.restrict_apply' hk.measurableSet]
    exact measure_mono fun y hy => ⟨hU hy.1 hy.2,hy.2⟩
  intro x hx a ha
  have hz := qz x hx
  rw [g.normQ hx,amb] at hz
  have hv (i) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => real_inner_self_nonneg)).mp hz i (Finset.mem_univ _)
  have hb : B S T ν (a 0) x = 0 := by
    let b := stdOrthonormalBasis ℝ (E (m+1))
    let L := (g.famB.linear x hx).mk' _
    change L (a 0) = 0
    rw [← b.sum_repr (a 0),map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h : L (b i) = 0 := inner_self_eq_zero.mp (hv i)
    rw [map_smul,h,smul_zero]
  have h := g.formB hx (ha 0) (ha 1)
  rw [hb,inner_zero_right,neg_zero] at h
  exact h

variable {C : Varifold (univ : Set (E (m+1))) m}

lemma supportEq (C : Varifold (univ : Set (E (m+1))) m) :
    Subtype.val '' C.M = C.ambientWeight.support := by
  let e := Homeomorph.Set.univ (E (m+1))
  change e '' C.weight.support = (C.weight.map e).support
  rw [Measure.support_eq_forall_isOpen,Measure.support_eq_forall_isOpen]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ U hU ho
    rw [Measure.map_apply e.continuous.measurable ho.measurableSet]
    exact hy _ hU (ho.preimage e.continuous)
  · intro hx
    refine ⟨e.symm x,?_,e.apply_symm_apply _⟩
    intro U hU ho
    have h := hx (e '' U) ⟨_,hU,e.apply_symm_apply _⟩ (e.isOpenMap U ho)
    rwa [Measure.map_apply e.continuous.measurable (e.isOpenMap U ho).measurableSet,
      preimage_image_eq _ e.injective] at h

lemma scaleMem (hc : C.IsCone) {x} (hx : x ∈ Subtype.val '' C.M)
    {r : ℝ} (hr : 0 < r) : r • x ∈ Subtype.val '' C.M := by
  rw [supportEq, Measure.support_eq_forall_isOpen] at hx ⊢
  have h : C.ambientWeight = blowUp m C.ambientWeight 0 r⁻¹ := by
    have hmap := C.rescale_weight 0 r⁻¹ (inv_pos.mpr hr)
    refine Eq.trans ?_ hmap
    let f := fun z : GrassmannBundle (η (0 : E (m+1)) r⁻¹ '' univ) m =>
      ((⟨z.1.val,mem_univ _⟩ : (univ : Set (E (m+1)))),z.2)
    have hf : Measurable f :=
      (measurable_subtype_coe.comp measurable_fst).subtype_mk.prodMk measurable_snd
    rw [Varifold.ambientWeight,Varifold.weight,Measure.map_map measurable_subtype_coe measurable_fst,
      ← hc r⁻¹ (inv_pos.mpr hr),Varifold.ambientRescale,
      Measure.map_map (measurable_subtype_coe.comp measurable_fst) hf]
    rfl
  intro U hu ho
  have hη : Continuous (η (0 : E (m+1)) r⁻¹) := by unfold η; fun_prop
  rw [h,blowUp,Measure.smul_apply,smul_eq_mul,Measure.map_apply hη.measurable ho.measurableSet]
  apply ENNReal.mul_pos
  · exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  · apply ne_of_gt
    apply hx _ _ (ho.preimage hη)
    simpa [η] using hu

lemma plane (hc : C.IsCone) {e : E (m+1)}
    (ne : (Subtype.val '' C.M ∩ Metric.sphere 0 1).Nonempty)
    (eq : Subtype.val '' C.M ∩ Metric.sphere 0 1 = {y | ‖y‖ = 1 ∧ ⟪e,y⟫ = 0}) :
    Subtype.val '' C.M = {x | ⟪x,e⟫ = 0} := by
  obtain ⟨w,hw,-⟩ := ne
  have hz : (0 : E (m+1)) ∈ Subtype.val '' C.M := by
    have ht : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 ((0 : ℝ) • w)) :=
      Tendsto.smul (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    rw [zero_smul] at ht
    have cl : IsClosed (Subtype.val '' C.M) := by rw [supportEq]; exact Measure.isClosed_support
    exact cl.mem_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => scaleMem hc hw ht)
  ext x
  by_cases h : x = 0
  · simp [h,hz]
  have hp := norm_pos_iff.mpr h
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  constructor
  · intro hx
    have hmem : ‖x‖⁻¹ • x ∈ Subtype.val '' C.M ∩ Metric.sphere 0 1 :=
      ⟨scaleMem hc hx (inv_pos.mpr hp),by simpa [Metric.mem_sphere] using hu⟩
    rw [eq] at hmem
    have he := hmem.2
    rw [real_inner_smul_right,real_inner_comm] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_pos.mpr hp).ne'
  · intro he
    have hmem : ‖x‖⁻¹ • x ∈ Subtype.val '' C.M ∩ Metric.sphere 0 1 := by
      rw [eq]
      exact ⟨hu,by rw [real_inner_smul_right,real_inner_comm,show ⟪x,e⟫ = 0 from he,mul_zero]⟩
    simpa [smul_inv_smul₀ hp.ne'] using scaleMem hc hmem.1 hp

open private Rigidity.off_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HalfSpaceRigidity

lemma phases {s : Set (E (m+1))} (hmin : GloballyMinimizesPerimeter s)
    (hb : C.IsUnitBoundary s) {e : E (m+1)} (he : ‖e‖ = 1)
    (h : Subtype.val '' C.M = {x | ⟪x,e⟫ = 0}) :
    ∃ v : E (m+1), ‖v‖ = 1 ∧ Subtype.val '' C.M = {x | ⟪x,v⟫ = 0} ∧
      ∀ᵐ x ∂euclideanVolume (m+1), x ∈ s ↔ ⟪x,v⟫ < 0 := by
  obtain ⟨_,ν,T',hp,-⟩ := hb
  have hs := hmin.2.1
  have lin : IsLinearMap ℝ (fun x => ⟪x,e⟫) :=
    ⟨fun _ _ => inner_add_left _ _ _, fun _ _ => real_inner_smul_left _ _ _⟩
  have cont : Continuous (fun x => ⟪x,e⟫) := continuous_id.inner continuous_const
  obtain ⟨b,hb⟩ := Sides.constSide isOpen_univ hs hp (isOpen_lt cont continuous_const)
    ((convex_halfSpace_lt lin 0).isConnected ⟨-e,by simp [inner_neg_left,he]⟩)
    (subset_univ _) (fun y hy hy' => (show ⟪y,e⟫ < 0 from hy).ne (show y ∈ {z | ⟪z,e⟫ = 0} by rw [← h]; exact hy'))
  obtain ⟨c,hc⟩ := Sides.constSide isOpen_univ hs hp (isOpen_lt continuous_const cont)
    ((convex_halfSpace_gt lin 0).isConnected ⟨e,by simp [he]⟩)
    (subset_univ _) (fun y hy hy' => (show 0 < ⟪y,e⟫ from hy).ne' (show y ∈ {z | ⟪z,e⟫ = 0} by rw [← h]; exact hy'))
  have off := Rigidity.off_plane he 0
  have diff : ¬ (b ↔ c) := by
    intro hbc
    have ha : ∀ᵐ x ∂volume, x ∈ s ↔ b := by
      filter_upwards [off,hb,hc] with x hx h1 h2
      exact hx.lt_or_gt.elim h1 (fun ht => (h2 ht).trans hbc.symm)
    obtain ⟨x,hx,-⟩ := (show (0 : E (m+1)) ∈ Subtype.val '' C.M by rw [h]; simp)
    have hf : HasLocallyFinitePerimeter univ s := ⟨subset_univ _,hs,hmin.2.2.1⟩
    obtain ⟨h1,h2⟩ := (reducedBorel isOpen_univ hf hp).2.2.2.2.2 x hx 1 one_pos (subset_univ _)
    by_cases t : b
    · apply h2.ne'
      apply measure_mono_null (show Metric.ball x.val 1 \ s ⊆ sᶜ from fun y hy => hy.2)
      exact ae_iff.mp (ha.mono fun y hy => hy.mpr t)
    · apply h1.ne'
      apply measure_mono_null inter_subset_left
      have hz : ∀ᵐ y ∂volume, y ∉ s := ha.mono fun y hy => mt hy.mp t
      simpa only [ae_iff,not_not,ofPred_mem_eq] using hz
  by_cases t : b
  · refine ⟨e,he,h,?_⟩
    filter_upwards [off,hb,hc] with x hx h1 h2
    rcases hx.lt_or_gt with ht|ht
    · exact iff_of_true ((h1 ht).mpr t) ht
    · exact iff_of_false (fun hy => diff (iff_of_true t ((h2 ht).mp hy))) (not_lt.mpr ht.le)
  · refine ⟨-e,by simpa using he,by rw [h]; simp,?_⟩
    have tc : c := by by_contra hh; exact diff (iff_of_false t hh)
    filter_upwards [off,hb,hc] with x hx h1 h2
    rw [inner_neg_right,neg_lt_zero]
    rcases hx.lt_or_gt with ht|ht
    · exact iff_of_false (mt (h1 ht).mp t) (not_lt.mpr ht.le)
    · exact iff_of_true ((h2 ht).mpr tc) ht

end A056.LinkFlat

namespace A056
open LinkFlat SmoothLink SmoothLink.Geo

theorem linkFlat_conditional (stability : linkStabilitySpec) : linkFlatSpec := by
  intro m s C lo hi hmin hb nz hc hs
  obtain ⟨T,ν,ne,hk,hL,hn,ht,st⟩ := stability lo hi hmin hb nz hc hs
  let S := Subtype.val '' C.M ∩ Metric.sphere 0 1
  have hm : MinH S T ν := by
    intro x hx
    refine Eq.trans (Finset.sum_congr rfl ?_) (ht x hx)
    intro i _
    rfl
  have hst : Stable S T ν := by
    intro ψ hψ
    refine le_trans (le_of_eq ?_) (st ψ (extendTest hL hψ))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := H ((m-1 : ℕ) : ℝ)) hk.measurableSet] with x hx
    exact congrArg (fun r => r * ψ x ^ 2) (qShape (linkGeo hL hn) hx)
  obtain ⟨conn,eq⟩ := FlatLinkClassification.classification lo hL ne hk hn
    (flat lo hi hL hk hn hm hst)
  obtain ⟨x,hx⟩ := ne
  have he := (eq x hx).2
  rw [conn.2.connectedComponentIn hx] at he
  exact phases hmin hb (hn.1.2 x hx).1 (plane hc ⟨x,hx⟩ he)

end A056

theorem _root_.«A056».«linkFlat» : _root_.«A056».«linkFlatSpec» :=
  @_root_.«A056».«linkFlat_conditional» (@_root_.«A056».«linkStability»)
