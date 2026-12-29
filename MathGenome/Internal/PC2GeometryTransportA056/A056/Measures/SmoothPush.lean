import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMaps

noncomputable section
open TopologicalSpace MeasureTheory Filter Set
open scoped ContDiff Topology BoundedContinuousFunction
namespace A056.SmoothPush
variable {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q}
  {χ : E N → ℝ} {S : AmbientCurrent q m}

theorem cutoff : SmoothPushSpec.cutoff := by
  intro N q m T f ht U hu hf
  obtain ⟨χ,hs,hc,hsub,h1,_⟩ := pullback_cutoff (U := U) m
    (α := fun _ => 0) ht.1 hu hf (fun _ _ => contDiffAt_const)
  exact ⟨χ,hs,hc,h1,fun x hx => hf.contDiffAt (U.isOpen.mem_nhds (hsub hx))⟩

lemma estimate (ht : currentMass T < ⊤) (α : AmbientTest N m) {C : ℝ}
    (h : ∀ x ∈ currentSupport T, ‖α x‖ ≤ C) :
    ‖T α‖ ≤ C * (currentMass T).toReal := by
  have hl : HasLocallyFiniteMass T := by
    intro V _ _
    refine lt_of_le_of_lt ?_ ht
    exact iSup_le fun β => iSup_le fun _ => iSup_le fun hb =>
      le_iSup_of_le β (le_iSup_of_le (Set.subset_univ _) (le_iSup_of_le hb le_rfl))
  obtain ⟨⟨ν,hν,_⟩,he,hm⟩ := CurrentMeasure.representation T hl
  have hs := CurrentMeasure.support T hl
  have hu : currentMass T = ν.variation univ := by
    rw [currentMass,hm,he ν hν]
    rfl
  rw [he ν hν] at hs
  have : IsFiniteMeasure ν.variation := ⟨hu ▸ ht⟩
  obtain ⟨_,τ,_,hτ,_,ha⟩ := hν
  rw [ha,hu]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hτ,ν.variation.support_mem_ae] with x hx hy
  rw [massNorm_eq_norm] at hx
  refine ((τ x).le_opNorm (α x)).trans ?_
  rw [hx,one_mul]
  exact h x (hs.symm ▸ mem_image_of_mem _ hy)

lemma congr_on (ht : currentMass T < ⊤) {α β : AmbientTest N m}
    (h : EqOn α β (currentSupport T)) : T α = T β := by
  have he := estimate ht (α - β) (C := 0) (by
    intro x hx
    change ‖α x - β x‖ ≤ 0
    rw [h hx,sub_self,norm_zero])
  simpa [sub_eq_zero] using he

lemma near (h : IsPushCutoff T f χ) (α : AmbientTest q m) {x} (hx : x ∈ currentSupport T) :
    ⇑(cutoffPullback f χ α) =ᶠ[𝓝 x] formPullback m f α := by
  filter_upwards [h.2.2.1 x hx] with y hy
  rw [cutoffPullback_apply h,hy,one_smul]

lemma smooth (h : IsPushCutoff T f χ) {x} (hx : x ∈ currentSupport T) :
    ContDiffAt ℝ ∞ f x :=
  h.2.2.2 x (subset_tsupport _ (show χ x ≠ 0 by rw [(h.2.2.1 x hx).eq_of_nhds]; exact one_ne_zero))

theorem independent : SmoothPushSpec.independent := by
  intro N q m T f χ ψ ht hc hp
  funext α
  exact congr_on ht.2.1 fun x hx => (near hc α hx).eq_of_nhds.trans (near hp α hx).eq_of_nhds.symm

lemma imageCompact (ht : CompactNormal T) (hc : IsPushCutoff T f χ) :
    IsCompact (f '' currentSupport T) :=
  ht.1.image_of_continuousOn fun _ hx => (smooth hc hx).continuousAt.continuousWithinAt

theorem support : SmoothPushSpec.support := by
  intro N q m T f χ S ht hs y hy
  by_contra h
  apply hy.2 ⟨_,(imageCompact ht hs.1).isClosed.isOpen_compl⟩ h
  intro α ha
  rw [hs.2,smoothPushPairing,← map_zero T]
  apply congr_on ht.2.1
  intro x hx
  rw [(near hs.1 α hx).eq_of_nhds,formPullback,image_eq_zero_of_notMem_tsupport
    (show f x ∉ tsupport α from fun hy => ha hy (mem_image_of_mem f hx)),map_zero]
  rfl

private lemma commute {i j : ℤ} (e : i+1 = j) {x : E N}
    (hf : ContDiffAt ℝ ∞ f x) (α : AmbientTest q i) (β : AmbientTest N i)
    (he : ⇑β =ᶠ[𝓝 x] formPullback i f α) :
    (Eq.mp (congrArg (fun r => AmbientTest N i →L[ℝ] AmbientTest N r) e)
      (formD ⊤ i)) β x = formPullback j f
      ((Eq.mp (congrArg (fun r => AmbientTest q i →L[ℝ] AmbientTest q r) e)
      (formD ⊤ i)) α) x := by
  subst j
  change formD ⊤ i β x = formPullback (i+1) f (formD ⊤ i α) x
  cases i with
  | negSucc k =>
    rw [formD_endpoint (Or.inl (by omega)),formD_endpoint (Or.inl (by omega))]
    simp [formPullback]
  | ofNat k =>
    erw [formD_apply,he.extDeriv_eq, pullback_d (k := k)
      (α.contDiff.differentiable (by simp) _) (hf.of_le (by simp))]
    rw [show ⇑(formD ⊤ (Int.ofNat k) α) = extDeriv (n := k) α from funext (formD_apply α)]
    rfl

theorem boundary : SmoothPushSpec.boundary := by
  intro N q m T f χ S ht hs
  have hc : IsPushCutoff (currentBoundary T) f χ :=
    ⟨hs.1.1,hs.1.2.1,fun x hx => hs.1.2.2.1 x (CurrentMeasure.boundarySupport T hx),hs.1.2.2.2⟩
  refine ⟨hc,fun α => ?_⟩
  change S (boundaryD ⊤ m α) = T (boundaryD ⊤ m (cutoffPullback f χ α))
  rw [hs.2,smoothPushPairing]
  apply congr_on ht.2.1
  intro x hx
  rw [(near hs.1 _ hx).eq_of_nhds]
  exact (commute (sub_add_cancel m 1) (smooth hs.1 hx) α _ (show ⇑(cutoffPullback f χ α) =ᶠ[𝓝 x] formPullback (m-1) f α by
    filter_upwards [hs.1.2.2.1 x hx] with y hy
    rw [cutoffPullback_apply hc,hy,one_smul])).symm

lemma pairBound (ht : currentMass T < ⊤) (hc : IsPushCutoff T f χ)
    {L C : ℝ} (hl : ∀ x ∈ currentSupport T, ‖fderiv ℝ f x‖ ≤ L)
    (α : AmbientTest q m) (ha : ∀ y, ‖α y‖ ≤ C) :
    ‖smoothPushPairing T f χ α‖ ≤ L ^ m.toNat * C * (currentMass T).toReal := by
  apply estimate ht
  intro x hx
  rw [(near hc α hx).eq_of_nhds,formPullback,← comass_eq_norm]
  refine (pullback_bound _ _).trans ?_
  rw [comass_eq_norm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hl x hx) _) (ha _)
    (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans (hl x hx)) _)

theorem mass : SmoothPushSpec.mass := by
  intro N q m T f χ S L ht hs hL hl
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun ha => ?_
  simp_rw [comass_eq_norm] at ha
  rw [hs.2]
  have he := pairBound ht.2.1 hs.1 hl α ha
  rw [mul_one] at he
  refine (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans he)).trans ?_
  rw [ENNReal.ofReal_mul (pow_nonneg hL _),ENNReal.ofReal_pow hL,
    ENNReal.ofReal_toReal ht.2.1.ne]

lemma derivativeBound (ht : CompactNormal T) (hc : IsPushCutoff T f χ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ currentSupport T, ‖fderiv ℝ f x‖ ≤ L := by
  have h : ContinuousOn (fderiv ℝ f) (currentSupport T) :=
    fun x hx => ((smooth hc hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := ht.1.exists_bound_of_continuousOn h
  exact ⟨max L 0,le_max_right _ _,fun x hx => (hL x hx).trans (le_max_left _ _)⟩


lemma closedSupport (T : AmbientCurrent N m) : IsClosed (currentSupport T) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨V,hv,hw⟩ : ∃ V : Opens (E N), x ∈ V ∧ currentVanishesOn T V := by
    by_contra! H
    exact hx ⟨trivial,H⟩
  exact ⟨V,fun y hy h => h.2 V hy hw,V.isOpen,hv⟩

lemma bdNormal (ht : CompactNormal T) : CompactNormal (currentBoundary T) := by
  refine ⟨ht.1.of_isClosed_subset (closedSupport _) (CurrentMeasure.boundarySupport T),ht.2.2,?_⟩
  rw [currentBoundary_square]
  simp [currentMass,currentMassOn]

lemma finitePush (ht : CompactNormal T) (hs : IsSmoothPush T f χ S) :
    currentMass S < ⊤ := by
  obtain ⟨L,hL,hl⟩ := derivativeBound ht hs.1
  exact lt_of_le_of_lt (mass ht hs hL hl)
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.ofReal_lt_top) ) ht.2.1)

abbrev supMap (N : ℕ) (m : ℤ) : AmbientTest N m →L[ℝ] (E N →ᵇ Covector N m) :=
  TestFunction.toBoundedContinuousFunctionCLM ℝ

lemma continuousPair (A : AmbientTest N m →ₗ[ℝ] ℝ) (C : ℝ)
    (h : ∀ α, ‖A α‖ ≤ C * ‖supMap N m α‖) : Continuous A := by
  apply continuous_of_continuousAt_zero A
  change Tendsto A (𝓝 0) (𝓝 (A 0))
  rw [map_zero]
  apply squeeze_zero_norm' (Eventually.of_forall h)
  simpa only [map_zero,norm_zero,mul_zero] using (((supMap N m).continuous.tendsto 0).norm.const_mul C)

theorem push : SmoothPushSpec.push := by
  intro N q m T f χ ht hc
  let A : AmbientTest q m →ₗ[ℝ] ℝ :=
    { toFun := smoothPushPairing T f χ
      map_add' := by
        intro α β
        unfold smoothPushPairing
        rw [← map_add]
        congr 1
        apply TestFunction.ext
        intro x
        simp [cutoffPullback_apply hc, formPullback,smul_add]
      map_smul' := by
        intro c α
        change T (cutoffPullback f χ (c • α)) = c • T (cutoffPullback f χ α)
        rw [← map_smul]
        congr 1
        apply TestFunction.ext
        intro x
        simp [cutoffPullback_apply hc,formPullback,smul_comm (χ x) c] }
  obtain ⟨L,_,hl⟩ := derivativeBound ht hc
  have ha : Continuous A := by
    apply continuousPair A (L ^ m.toNat * (currentMass T).toReal)
    intro α
    rw [mul_right_comm]
    exact pairBound ht.2.1 hc hl α (fun x => (supMap q m α).norm_coe_le_norm x)
  let S : AmbientCurrent q m := ⟨A,ha⟩
  have hs : IsSmoothPush T f χ S := ⟨hc,fun _ => rfl⟩
  exact ⟨S,hs,(imageCompact ht hc).of_isClosed_subset (closedSupport S) (support ht hs),
    finitePush ht hs,finitePush (bdNormal ht) (boundary ht hs)⟩

theorem composition : SmoothPushSpec.composition := by
  intro N q r m T f g χ θ ψ S R ht hs hr hθ hg
  let U : Opens (E q) := ⟨interior {y | ContDiffAt ℝ ∞ g y},isOpen_interior⟩
  have hu : f '' currentSupport T ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hg x hx)
  have hgu : ContDiffOn ℝ ∞ g U :=
    fun y hy => (show ContDiffAt ℝ ∞ g y from interior_subset hy).contDiffWithinAt
  obtain ⟨φ,hφ,hc,hsub,h1,_⟩ := pullback_cutoff (U := U) m (α := fun _ => 0)
    (imageCompact ht hs.1) hu hgu (fun _ _ => contDiffAt_const)
  have hp : IsPushCutoff S g φ := ⟨hφ,hc,fun y hy => h1 y (support ht hs hy),
    fun y hy => interior_subset (hsub hy)⟩
  have hn : CompactNormal S :=
    ⟨(imageCompact ht hs.1).of_isClosed_subset (closedSupport S) (support ht hs),
     finitePush ht hs,finitePush (bdNormal ht) (boundary ht hs)⟩
  refine ⟨hθ,fun α => ?_⟩
  rw [hr.2,independent hn hr.1 hp,smoothPushPairing,hs.2,smoothPushPairing,smoothPushPairing]
  apply congr_on ht.2.1
  intro x hx
  rw [(near hs.1 _ hx).eq_of_nhds,(near hθ _ hx).eq_of_nhds,
    pullback_comp m _ ((smooth hs.1 hx).differentiableAt (by simp))
      ((hg x hx).self_of_nhds.differentiableAt (by simp))]
  unfold formPullback
  rw [cutoffPullback_apply hp,(h1 _ (mem_image_of_mem f hx)).eq_of_nhds,one_smul]
  rfl

private abbrev X (N : ℕ) := ↥(⊤ : Opens (E N))

private lemma data (ht : currentMass T < ⊤) :
    ∃ (μ : Measure (X N)) (τ : X N → ExteriorVector N m), IsFiniteMeasure μ ∧
    (∀ᵐ x ∂μ, ‖τ x‖ = 1 ∧ x.val ∈ currentSupport T) ∧
    (∀ α : AmbientTest N m, Integrable (fun x : X N => τ x (α x)) μ) ∧
    ∀ α : AmbientTest N m, T α = ∫ x, τ x (α x) ∂μ := by
  have hl : HasLocallyFiniteMass T := by
    intro V _ _
    refine lt_of_le_of_lt ?_ ht
    exact iSup_le fun β => iSup_le fun _ => iSup_le fun hb =>
      le_iSup_of_le β (le_iSup_of_le (Set.subset_univ _) (le_iSup_of_le hb le_rfl))
  obtain ⟨⟨ν,hν,_⟩,he,hm⟩ := CurrentMeasure.representation T hl
  have hs := CurrentMeasure.support T hl
  have hu : currentMass T = ν.variation univ := by
    rw [currentMass,hm,he ν hν]
    rfl
  rw [he ν hν] at hs
  have : IsFiniteMeasure ν.variation := ⟨hu ▸ ht⟩
  obtain ⟨_,τ,hmτ,hτ,_,ha⟩ := hν
  simp_rw [massNorm_eq_norm] at hτ
  refine ⟨_,τ,inferInstance,?_,?_,ha⟩
  · filter_upwards [hτ,ν.variation.support_mem_ae] with x hx hy
    exact ⟨hx,hs.symm ▸ mem_image_of_mem _ hy⟩
  intro α
  let := borel (ExteriorVector N m)
  have : BorelSpace (ExteriorVector N m) := ⟨rfl⟩
  have := FiniteDimensional.proper ℝ (ExteriorVector N m)
  have hc : Continuous (fun p : ExteriorVector N m × Covector N m => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (integrable_const (μ := ν.variation) ‖supMap N m α‖).mono'
    (hc.comp_aestronglyMeasurable (hmτ.aestronglyMeasurable.prodMk
      (α.contDiff.continuous.comp continuous_subtype_val).aestronglyMeasurable)) ?_
  filter_upwards [hτ] with x hx
  refine ((τ x).le_opNorm _).trans ?_
  rw [hx,one_mul]
  exact (supMap N m α).norm_coe_le_norm x

lemma familyDeriv (ht : CompactNormal T) (A B : ℝ → AmbientTest N m)
    (hd : ∀ s x, HasDerivAt (fun t => A t x) (B s x) s)
    (hb : Continuous (fun p : ℝ × E N => B p.1 p.2)) (s : ℝ) :
    HasDerivAt (fun t => T (A t)) (T (B s)) s := by
  obtain ⟨μ,τ,hμ,htau,hi,ha⟩ := data ht.2.1
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := s-1) (b := s+1) |>.prod ht.1).exists_bound_of_continuousOn
    hb.continuousOn
  simp_rw [ha]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => τ x (A t x)) (F' := fun t x => τ x (B t x))
    (bound := fun _ => C) (Icc_mem_nhds (sub_lt_self s zero_lt_one) (lt_add_one s))
    (Eventually.of_forall fun t => (hi _).aestronglyMeasurable)
    (hi _) (hi _).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [htau] with x hx
    intro t ht'
    refine ((τ x).le_opNorm _).trans ?_
    rw [hx.1,one_mul]
    exact hC (t,x) ⟨ht',hx.2⟩
  · exact Eventually.of_forall fun x t _ => (τ x).hasFDerivAt.comp_hasDerivAt t (hd t x)

lemma familyCont (ht : CompactNormal T) (A : ℝ → AmbientTest N m)
    (hb : Continuous (fun p : ℝ × E N => A p.1 p.2)) :
    Continuous fun s => T (A s) := by
  obtain ⟨μ,τ,hμ,htau,hi,ha⟩ := data ht.2.1
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := s-1) (b := s+1) |>.prod ht.1).exists_bound_of_continuousOn
    hb.continuousOn
  simp only [ContinuousAt,ha]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun t => (hi _).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [Icc_mem_nhds (sub_lt_self s zero_lt_one) (lt_add_one s)] with t ht'
    filter_upwards [htau] with x hx
    refine ((τ x).le_opNorm _).trans ?_
    rw [hx.1,one_mul]
    exact hC (t,x) ⟨ht',hx.2⟩
  · exact Eventually.of_forall fun x =>
      ((τ x).continuous.comp (hb.comp (continuous_id.prodMk (continuous_const (y := x.val))))).tendsto s

private def e (N : ℕ) := timeSlice 1 (0 : E N)

lemma affine (s : ℝ) (x : E N) :
    timeSlice s x = s • e N + spaceInclusion N x := by
  change timeSlice s x = s • timeSlice 1 (0 : E N) + timeSlice 0 x
  ext i
  cases i using Fin.cases <;> simp [timeSlice]

lemma joint : Continuous (fun p : ℝ × E N => timeSlice p.1 p.2) := by
  simp_rw [affine]
  fun_prop

lemma sliceSpace (s : ℝ) (x : E N) :
    HasFDerivAt (timeSlice s) (spaceInclusion N) x := by
  simp_rw [show timeSlice (N := N) s = fun y => s • e N + spaceInclusion N y from funext (affine s)]
  exact (spaceInclusion N).hasFDerivAt.const_add _

private lemma sliceTime (s : ℝ) (x : E N) :
    HasDerivAt (fun t => timeSlice t x) (e N) s := by
  simp_rw [affine]
  simpa using ((hasDerivAt_id' s).smul_const (e N)).add_const (spaceInclusion N x)

lemma sliceCont (ht : CompactNormal T) (α : AmbientTest (N+1) (m+1)) :
    Continuous fun s => T (sliceTest m α s) :=
  familyCont ht _ ((timeComponent N m).continuous.comp (α.contDiff.continuous.comp joint))

def spatial (m : ℤ) (α : AmbientTest (N+1) m) (s : ℝ) : AmbientTest N m := by
  have hl : Function.LeftInverse (spaceProjection N) (timeSlice s) := by
    intro x
    ext i
    change (timeSlice s x) i.succ = x i
    simp [timeSlice]
  have hc := α.hasCompactSupport.comp_isClosedEmbedding
    (hl.isClosedEmbedding (spaceProjection N).continuous (timeSlice_smooth s).continuous)
  let L := exteriorPullback (spaceInclusion N) m
  exact ⟨L ∘ (α ∘ timeSlice s), L.contDiff.comp (α.contDiff.comp (timeSlice_smooth s)),
    hc.comp_left (map_zero L), Set.subset_univ _⟩

private def dt (m : ℤ) (α : AmbientTest (N+1) m) (z : E (N+1)) :=
  exteriorPullback (spaceInclusion N) m (fderiv ℝ α z (e N))

private lemma cartanSucc {k : ℕ} (α : AmbientTest (N+1) (↑k+1)) (s : ℝ) (x : E N) :
    dt (↑k+1) α (timeSlice s x) =
      sliceTest (↑k+1) (formD ⊤ (↑k+1) α) s x + formD ⊤ k (sliceTest k α s) x := by
  let I := spaceInclusion N
  let z := timeSlice s x
  let D := fderiv ℝ α z
  have hd : fderiv ℝ (sliceTest k α s) x = (timeComponent N k).comp (D.comp I) :=
    ((timeComponent N k).hasFDerivAt.comp x
      ((α.contDiff.differentiable (by simp) z).hasFDerivAt.comp x (sliceSpace s x))).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  change D (e N) (I ∘ v) =
    formD ⊤ (↑k+1) α z (Matrix.vecCons (e N) (I ∘ v)) + formD ⊤ k (sliceTest k α s) x v
  erw [formD_apply (k := k+1),formD_apply (k := k)]
  unfold extDeriv
  erw [hd,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  have h0 : (0 : Fin (k+2)).removeNth (Matrix.vecCons (e N) (I ∘ v)) = I ∘ v := by
    funext i
    simp [Fin.removeNth]
    rfl
  have hi (i : Fin (k+1)) : i.succ.removeNth (Matrix.vecCons (e N) (I ∘ v)) =
      Matrix.vecCons (e N) (I ∘ i.removeNth v) := by
    funext j
    cases j using Fin.cases <;> simp [Fin.removeNth]
    rfl
  simp only [h0,hi,Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib]
  rw [add_assoc]
  symm
  exact (congrArg (D (e N) (I ∘ v) + ·) (neg_add_cancel _)).trans (add_zero _)

private lemma cartanZero (α : AmbientTest (N+1) 0) (s : ℝ) (x : E N) :
    dt 0 α (timeSlice s x) = sliceTest 0 (formD ⊤ 0 α) s x := by
  apply ContinuousAlternatingMap.ext
  intro v
  change fderiv ℝ α (timeSlice s x) (e N) (spaceInclusion N ∘ v) =
    formD ⊤ 0 α (timeSlice s x) (Matrix.vecCons (e N) (spaceInclusion N ∘ v))
  erw [formD_apply (k := 0)]
  unfold extDeriv
  erw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero]
  exact congrArg _ (funext fun i => Fin.elim0 i)

private lemma cartan {i j : ℤ} (h : i+1 = j) (α : AmbientTest (N+1) j) (s : ℝ) (x : E N) :
    dt j α (timeSlice s x) =
      sliceTest j (formD ⊤ j α) s x +
        (Eq.mp (congrArg (fun r => AmbientTest N i →L[ℝ] AmbientTest N r) h) (formD ⊤ i))
          (sliceTest i (Eq.mpr (congrArg (AmbientTest (N+1)) h) α) s) x := by
  subst j
  change _ = _ + formD ⊤ i (sliceTest i α s) x
  cases i with
  | ofNat k => exact cartanSucc (k := k) α s x
  | negSucc k =>
    rw [formD_endpoint (m := Int.negSucc k) (Or.inl (by omega)),ContinuousLinearMap.zero_apply]
    change _ = _ + (0 : Covector N _)
    rw [add_zero]
    cases k with
    | zero => exact cartanZero α s x
    | succ n =>
      have := covector_outside (N := N) (m := Int.negSucc (n+1)+1) (Or.inl (by omega))
      exact Subsingleton.elim _ _

private def lower (α : AmbientTest (N+1) m) : AmbientTest (N+1) (m-1+1) :=
  Eq.mpr (congrArg (AmbientTest (N+1)) (sub_add_cancel m 1)) α

private lemma differentiate (ht : CompactNormal T) (α : AmbientTest (N+1) m) (s : ℝ) :
    HasDerivAt (fun t => T (spatial m α t))
      (T (sliceTest m (formD ⊤ m α) s) + currentBoundary T (sliceTest (m-1) (lower α) s)) s := by
  let B := fun t => sliceTest m (formD ⊤ m α) t +
    boundaryD ⊤ m (sliceTest (m-1) (lower α) t)
  have he (t : ℝ) (x : E N) : B t x = dt m α (timeSlice t x) :=
    (cartan (sub_add_cancel m 1) α t x).symm
  change HasDerivAt _ (T _ + T (boundaryD ⊤ m _)) _
  rw [← map_add]
  apply familyDeriv ht _ B
  · intro t x
    rw [he]
    exact (exteriorPullback (spaceInclusion N) m).hasFDerivAt.comp_hasDerivAt t
      (((α.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (sliceTime t x))
  · simp_rw [he]
    exact (exteriorPullback (spaceInclusion N) m).continuous.comp
      (((α.contDiff.continuous_fderiv (by simp)).comp joint).clm_apply continuous_const)

lemma formula (ht : CompactNormal T) (α : AmbientTest (N+1) m) :
    intervalPairing T (formD ⊤ m α) = T (spatial m α 1) - T (spatial m α 0) -
      intervalPairing (currentBoundary T) (lower α) := by
  apply eq_sub_iff_add_eq.mpr
  unfold intervalPairing
  have h := (sliceCont ht (formD ⊤ m α)).intervalIntegrable (μ := volume) 0 1
  have g := (sliceCont (bdNormal ht) (lower α)).intervalIntegrable (μ := volume) 0 1
  rw [← intervalIntegral.integral_add h g]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => differentiate ht α s) (h.add g)

lemma endpoint {s : ℝ} {S : AmbientCurrent (N+1) m} (ht : CompactNormal T)
    (hs : IsSmoothPush T (timeSlice s) χ S) (α : AmbientTest (N+1) m) :
    S α = T (spatial m α s) := by
  rw [hs.2,smoothPushPairing]
  apply congr_on ht.2.1
  intro x hx
  rw [(near hs.1 α hx).eq_of_nhds,formPullback,(sliceSpace s x).fderiv]
  rfl

theorem interval_boundary : SmoothPushSpec.interval_boundary := by
  intro N m T P ht hp χ₀ χ₁ S₀ S₁ h₀ h₁ α
  rw [hp,endpoint ht h₀,endpoint ht h₁]
  exact formula ht α

lemma productBound (ht : CompactNormal T) (α : AmbientTest (N+1) (m+1))
    {C : ℝ} (ha : ∀ x, ‖α x‖ ≤ C) :
    ‖intervalPairing T α‖ ≤ ‖timeComponent N m‖ * C * (currentMass T).toReal := by
  unfold intervalPairing
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖timeComponent N m‖ * C * (currentMass T).toReal) ?_).trans (by simp)
  intro t _
  apply estimate ht.2.1
  intro x _
  exact ((timeComponent N m).le_opNorm (α (timeSlice t x))).trans
    (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _))

lemma productExists (ht : CompactNormal T) : ∃ P, IsIntervalProduct T P := by
  let A : AmbientTest (N+1) (m+1) →ₗ[ℝ] ℝ :=
    { toFun := intervalPairing T
      map_add' := by
        intro α β
        have he (s : ℝ) : sliceTest m (α + β) s = sliceTest m α s + sliceTest m β s :=
          TestFunction.ext fun x => map_add (timeComponent N m) (α (timeSlice s x)) (β (timeSlice s x))
        unfold intervalPairing
        simp_rw [he,map_add]
        exact intervalIntegral.integral_add ((sliceCont ht α).intervalIntegrable _ _)
          ((sliceCont ht β).intervalIntegrable _ _)
      map_smul' := by
        intro c α
        have he (s : ℝ) : sliceTest m (c • α) s = c • sliceTest m α s :=
          TestFunction.ext fun x => map_smul (timeComponent N m) c (α (timeSlice s x))
        unfold intervalPairing
        simp_rw [he,map_smul,intervalIntegral.integral_smul]
        rfl }
  have ha : Continuous A := by
    apply continuousPair A (‖timeComponent N m‖ * (currentMass T).toReal)
    intro α
    rw [mul_right_comm]
    exact productBound ht α fun x => (supMap _ _ α).norm_coe_le_norm x
  exact ⟨⟨A,ha⟩,fun _ => rfl⟩

lemma massFinite (C : ℝ) (h : ∀ α : AmbientTest N m, (∀ x, ‖α x‖ ≤ 1) → ‖T α‖ ≤ C) :
    currentMass T < ⊤ := by
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun ha => ?_
  simp_rw [comass_eq_norm] at ha
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h α ha))

private lemma lowerBound {i j : ℤ} (e : i = j) (α : AmbientTest N j)
    (ha : ∀ y, ‖α y‖ ≤ 1) :
    ∀ y, ‖(Eq.mpr (congrArg (AmbientTest N) e) α) y‖ ≤ 1 := by
  subst j
  exact ha

private lemma boundD {P : AmbientCurrent (N+1) (m+1)}
    (ht : CompactNormal T) (hp : IsIntervalProduct T P)
    (α : AmbientTest (N+1) m) (ha : ∀ x, ‖α x‖ ≤ 1) :
    ‖P (formD ⊤ m α)‖ ≤
      (‖exteriorPullback (spaceInclusion N) m‖ * (currentMass T).toReal +
       ‖exteriorPullback (spaceInclusion N) m‖ * (currentMass T).toReal) +
       ‖timeComponent N (m-1)‖ * 1 * (currentMass (currentBoundary T)).toReal := by
  have hb (s : ℝ) : ‖T (spatial m α s)‖ ≤
      ‖exteriorPullback (spaceInclusion N) m‖ * (currentMass T).toReal := by
    apply estimate ht.2.1
    intro x _
    exact ((exteriorPullback (spaceInclusion N) m).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ha (timeSlice s x)))
  rw [hp,formula ht]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hb 1) (hb 0)))
    (productBound (bdNormal ht) (lower α) (lowerBound (sub_add_cancel m 1) α ha)))

private lemma finiteBoundary {i j : ℤ} (e : i+1 = j) (P : AmbientCurrent N j)
    (C : ℝ) (h : ∀ α : AmbientTest N i, (∀ x, ‖α x‖ ≤ 1) →
      ‖P ((Eq.mp (congrArg (fun r => AmbientTest N i →L[ℝ] AmbientTest N r) e) (formD ⊤ i)) α)‖ ≤ C) :
    currentMass (currentBoundary P) < ⊤ := by
  have g : i = j-1 := by omega
  subst i
  exact massFinite C h

theorem interval : SmoothPushSpec.interval := by
  intro N m T ht
  obtain ⟨P,hp⟩ := productExists ht
  let K := {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ x ∈ currentSupport T, timeSlice s x = z}
  have hk : IsCompact K := by
    have he : K = (fun p : ℝ × E N => timeSlice p.1 p.2) ''
        (Icc 0 1 ×ˢ currentSupport T) := by
      ext z
      constructor
      · rintro ⟨s,hs,x,hx,rfl⟩
        exact ⟨(s,x),⟨hs,hx⟩,rfl⟩
      · rintro ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
        exact ⟨s,hs,x,hx,rfl⟩
    rw [he]
    exact (isCompact_Icc.prod ht.1).image joint
  have hs : currentSupport P ⊆ K := by
    intro z hz
    by_contra hn
    apply hz.2 ⟨Kᶜ,hk.isClosed.isOpen_compl⟩ hn
    intro α ha
    rw [hp,intervalPairing]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    intro t ht'
    rw [uIcc_of_le zero_le_one] at ht'
    rw [← map_zero T]
    apply congr_on ht.2.1
    intro x hx
    change timeComponent N m (α (timeSlice t x)) = 0
    rw [image_eq_zero_of_notMem_tsupport (show timeSlice t x ∉ tsupport α from
      fun h => ha h ⟨t,ht',x,hx,rfl⟩),map_zero]
  refine ⟨P,hp,⟨hk.of_isClosed_subset (closedSupport _) hs,?_,?_⟩,hs⟩
  · apply massFinite (‖timeComponent N m‖ * 1 * (currentMass T).toReal)
    intro α ha
    rw [hp]
    exact productBound ht α ha
  · exact finiteBoundary (i := m) rfl P _ (boundD ht hp)

end A056.SmoothPush
