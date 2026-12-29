import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiablePush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SurfaceArea
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace A056.RectifiablePush
open private A056.VarifoldTheory.cover from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_VARIFOLD
open private A056.GrassmannPush.deriv_inj A056.GrassmannPush.ext_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GrassmannPush
variable {N m : ℕ} {U W M S : Set (E N)} {T : E N → G N m}

private lemma loc {f : E N → E N} (hu : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    LocallyLipschitzOn U f := by
  intro x hx
  obtain ⟨K,s,hs,h⟩ := (hf.contDiffAt (hu.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,h⟩

private lemma subrect (hr : CountablyRectifiable m M) (hs : S ⊆ M) :
    CountablyRectifiable m S := by
  obtain ⟨A,p,h,hz⟩ := hr
  exact ⟨A,p,h,measure_mono_null (sdiff_subset_sdiff_left hs) hz⟩

private lemma charts (hm : 1 ≤ m) (hn : m ≤ N) (hr : CountablyRectifiable m M)
    (ht : HasChartTangents M T) (hs : S ⊆ M) (hb : MeasurableSet S)
    (hfin : H m S < ∞) (hu : IsOpen U) (hsu : S ⊆ U)
    {f : E N → E N} (hf : ContDiffOn ℝ 1 f U) :
    SurfaceAreaSpec.onCharts S f T (fderiv ℝ f) := by
  have : IsFiniteMeasure ((H m).restrict S) := isFiniteMeasure_restrict.mpr hfin.ne
  have hr' := subrect hr hs
  obtain ⟨Q,D,_,_,ha,hc⟩ := ChartDifferential.chartDifferential hm hn
    hb.nullMeasurableSet hr' inferInstance hu hsu (loc hu hf)
  have hq : HasChartTangents S Q := by
    refine ⟨fun _ => S,by rw [iUnion_const,sdiff_self,measure_empty], fun _ => ⟨Subset.rfl,hfin,?_⟩⟩
    have hz := ae_iff.mp (ha.mono fun _ h => h.1)
    rw [Measure.restrict_apply' hb] at hz
    apply measure_mono_null _ hz
    intro x h
    exact ⟨h.2,h.1⟩
  intro A p L K hp hl hk
  filter_upwards [hc hp hl hk, ChartDifferential.pull hk
    (VarifoldTheory.overlap hr' hr hq ht)] with a h he ha
  obtain ⟨h1,h2,h3⟩ := h ha
  refine ⟨h1,h2,?_⟩
  intro B C hB hC
  obtain ⟨hi,hrg,hd⟩ := h3 B C hB hC
  have df := (hf.differentiableOn one_ne_zero).differentiableAt (hu.mem_nhds (hsu (hp ha)))
  exact ⟨hi,hrg.trans (congrArg planeSubspace (he ha ⟨hp ha,hs (hp ha)⟩)),
    (h3 B _ hB (df.hasFDerivAt.comp_hasFDerivWithinAt a hB)).2.2.symm.trans hd⟩

private lemma partition (hm : 1 ≤ m) (hn : m ≤ N) (hu : IsOpen U)
    (hmu : M ⊆ U) (hs : NullMeasurableSet M (H m)) (hr : CountablyRectifiable m M)
    (F : C1Diffeomorphism U W) :
    ∃ s : ℕ → Set (E N), Pairwise (Disjoint on s) ∧ H m (M \ ⋃ i, s i) = 0 ∧
      ∀ i, s i ⊆ M ∧ MeasurableSet (s i) ∧ H m (s i) < ∞ ∧
        ∃ L K : ℝ≥0, LipschitzOnWith L F.val.1 (s i) ∧
          ∀ x ∈ s i, ∀ y ∈ s i, dist x y ≤ K * dist (F.val.1 x) (F.val.1 y) := by
  have := hu.locallyCompactSpace
  obtain ⟨B,hcov,hB⟩ := A056.VarifoldTheory.cover hm hn hr
  obtain ⟨A,ha,hA,he⟩ := hs.exists_measurable_subset_ae_eq
  let C := fun i => (Subtype.val : U → E N) '' compactCovering U i
  have hc (i) : IsCompact (C i) := (isCompact_compactCovering U i).image continuous_subtype_val
  let e := Denumerable.eqv (ℕ × ℕ)
  let D := fun i => (A ∩ B (e.symm i).1) ∩ C (e.symm i).2
  have hd i : MeasurableSet (D i) := (hA.inter (hB _).1).inter (hc _).measurableSet
  refine ⟨disjointed D,disjoint_disjointed _,?_,fun i => ?_⟩
  · rw [iUnion_disjointed]
    apply measure_mono_null _ (measure_union_null (ae_eq_set.mp he).2 hcov)
    intro x hx
    by_cases h : x ∈ A
    · right
      refine ⟨hx.1,fun hh => hx.2 ?_⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      obtain ⟨j,hj⟩ := exists_mem_compactCovering (⟨x,hmu hx.1⟩ : U)
      apply mem_iUnion.mpr
      use e (i,j)
      simp only [D,Equiv.symm_apply_apply]
      exact ⟨⟨h,hi⟩,_,hj,rfl⟩
    exact Or.inl ⟨hx.1,h⟩
  · have d := disjointed_le D i
    refine ⟨fun _ h => ha (d h).1.1,MeasurableSet.disjointed hd i,
      (measure_mono (fun _ h => (d h).1.2)).trans_lt (hB _).2,?_⟩
    obtain ⟨_,hw,hf,_,hi,df,dg⟩ := F.property
    have cu : C (e.symm i).2 ⊆ U := Subtype.coe_image_subset _ _
    obtain ⟨L,hl⟩ := ((loc hu df).mono cu).exists_lipschitzOnWith_of_compact (hc _)
    obtain ⟨K,hk⟩ := ((loc hw dg).mono (hf.mono_left cu).image_subset).exists_lipschitzOnWith_of_compact
      ((hc _).image_of_continuousOn hl.continuousOn)
    refine ⟨L,K,hl.mono (fun _ h => (d h).2),fun x hx y hy => ?_⟩
    have a := (d hx).2
    have b := (d hy).2
    simpa only [hi.1 (cu a),hi.1 (cu b)] using
      hk.dist_le_mul _ (mem_image_of_mem _ a) _ (mem_image_of_mem _ b)

private def pushed (F : C1Diffeomorphism U W) (T : E N → G N m) (y : E N) :=
  planeImage (fderiv ℝ F.val.1 (F.val.2 y)) (T (F.val.2 y))

private lemma space (F : C1Diffeomorphism U W) (T : E N → G N m) {x} (hx : x ∈ U) :
    planeSubspace (pushed F T (F.val.1 x)) =
      (planeSubspace (T x)).map (fderiv ℝ F.val.1 x).toLinearMap := by
  rw [pushed,F.property.2.2.2.2.1.1 hx]
  exact GrassmannPush.image_space _ _ (A056.GrassmannPush.deriv_inj F hx)

private lemma unionRect {s : ℕ → Set (E N)} (h : ∀ i, CountablyRectifiable m (s i))
    (hz : H m (M \ ⋃ i, s i) = 0) : CountablyRectifiable m M := by
  choose D p hp hc using h
  let e := Denumerable.eqv (ℕ × ℕ)
  refine ⟨fun i => D (e.symm i).1 (e.symm i).2, fun i => p (e.symm i).1 (e.symm i).2,
    fun _ => hp _ _,measure_mono_null ?_ (measure_union_null hz (measure_iUnion_null hc))⟩
  intro x hx
  by_cases a : x ∈ ⋃ i, s i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp a
    right
    refine mem_iUnion.mpr ⟨i,hi,fun hh => hx.2 ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact mem_iUnion.mpr ⟨e (i,j),by simpa using hj⟩
  exact Or.inl ⟨hx.1,a⟩

private lemma single {f : E N → E N} (hi : InjOn f S) (g : E N → ℝ≥0∞) :
    weightedMultiplicity S f (g ∘ f) = (f '' S).indicator g := by
  classical
  funext y
  rw [Area.weighted_tsum]
  by_cases h : y ∈ f '' S
  · rw [indicator_of_mem h]
    obtain ⟨x,hx,rfl⟩ := h
    rw [show fiber S f (f x) = {x} from Set.ext fun z =>
      ⟨fun hz => hi hz.1 hx hz.2,by rintro rfl; exact ⟨hx,rfl⟩⟩]
    simp
  · rw [indicator_of_notMem h,show fiber S f y = ∅ from
      eq_empty_of_forall_notMem fun x hx => h ⟨x,hx.1,hx.2⟩]
    simp

private lemma geometry (hm : 1 ≤ m) (hn : m ≤ N) (hmu : M ⊆ U)
    (hs : NullMeasurableSet M (H m)) (hr : CountablyRectifiable m M)
    (ht : HasChartTangents M T) (F : C1Diffeomorphism U W) :
    NullMeasurableSet (F.val.1 '' M) (H m) ∧ CountablyRectifiable m (F.val.1 '' M) ∧
    HasChartTangents (F.val.1 '' M) (pushed F T) ∧
    ∀ g : E N → ℝ≥0∞, Measurable g →
      (∫⁻ y in F.val.1 '' M, g y ∂H m) =
      ∫⁻ x in M, g (F.val.1 x) * SurfaceAreaSpec.jac T (fderiv ℝ F.val.1) x ∂H m := by
  obtain ⟨hu,_,_,_,hi,df,_⟩ := F.property
  have hl := loc hu df
  have inj := hi.1.injOn
  obtain ⟨s,hd,hz,h⟩ := partition hm hn hu hmu hs hr F
  let t := fun i => F.val.1 '' s i
  have su i := (h i).1.trans hmu
  have st i : t i ⊆ F.val.1 '' M := image_mono (h i).1
  have mt i : MeasurableSet (t i) := (h i).2.1.image_of_continuousOn_injOn
    (df.continuousOn.mono (su i)) (inj.mono (su i))
  have tz : H m (F.val.1 '' M \ ⋃ i, t i) = 0 := by
    apply measure_mono_null _ (SurfaceArea.nullImage hl (sdiff_subset.trans hmu) hz)
    rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
    refine ⟨x,⟨hx,fun e => hy ?_⟩,rfl⟩
    obtain ⟨i,hi'⟩ := mem_iUnion.mp e
    exact mem_iUnion.mpr ⟨i,x,hi',rfl⟩
  have hc i : SurfaceAreaSpec.onCharts (s i) F.val.1 T (fderiv ℝ F.val.1) := charts hm hn hr ht (h i).1 (h i).2.1 (h i).2.2.1 hu (su i) df
  refine ⟨?_,unionRect (s := t) (fun i => ?_) tz,⟨t,tz,fun i => ⟨st i,?_,?_⟩⟩,?_⟩
  · rw [← union_sdiff_cancel (iUnion_subset st)]
    exact (MeasurableSet.iUnion mt).nullMeasurableSet.union_null tz
  · obtain ⟨_,_,hf,_⟩ := (h i).2.2.2
    exact SurfaceArea.imageRect hf (h i).1 hr
  · obtain ⟨L,_,hf,_⟩ := (h i).2.2.2
    apply lt_of_le_of_lt (H_image_le_lipschitz hf (Nat.cast_nonneg m))
    rw [ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (by finiteness) (h i).2.2.1
  · obtain ⟨L,K,hf,hk⟩ := (h i).2.2.2
    have : IsFiniteMeasure ((H m).restrict (s i)) := isFiniteMeasure_restrict.mpr (h i).2.2.1.ne
    have a := SurfaceArea.imageTangent hm hn hn (subrect hr (h i).1) inferInstance
      (hc i) Subset.rfl (h i).2.1.nullMeasurableSet hf hk
    have z := ae_iff.mp a
    rw [Measure.restrict_apply' (h i).2.1] at z
    apply measure_mono_null _ (SurfaceArea.nullImage hl (inter_subset_right.trans (su i)) z)
    rintro _ ⟨⟨x,hx,rfl⟩,bad⟩
    refine ⟨x,⟨?_,hx⟩,rfl⟩
    rintro ⟨Q,hQ,e⟩
    have eq : Q = pushed F T (F.val.1 x) :=
      A056.GrassmannPush.ext_plane (e.trans (space F T (su i hx)).symm)
    exact bad (eq ▸ hQ)
  · intro g hg
    have es : (⋃ i, s i) =ᵐ[H m] M := ae_eq_set.mpr
      ⟨by rw [sdiff_eq_empty.mpr (iUnion_subset fun i => (h i).1),measure_empty],hz⟩
    have et : (⋃ i, t i) =ᵐ[H m] F.val.1 '' M := ae_eq_set.mpr
      ⟨by rw [sdiff_eq_empty.mpr (iUnion_subset st),measure_empty],tz⟩
    have dt : Pairwise (Disjoint on t) := fun i j hij =>
      Disjoint.image (hd hij) inj (su i) (su j)
    rw [← Measure.restrict_congr_set et,← Measure.restrict_congr_set es,
      lintegral_iUnion mt dt,lintegral_iUnion (fun i => (h i).2.1) hd]
    apply tsum_congr
    intro i
    have : IsFiniteMeasure ((H m).restrict (s i)) := isFiniteMeasure_restrict.mpr (h i).2.2.1.ne
    have a := (SurfaceArea.area hm hn hn (h i).2.1.nullMeasurableSet (subrect hr (h i).1)
      inferInstance hu (su i) hl (hc i)).2
      (hg.comp_aemeasurable ((df.continuousOn.mono (su i)).aemeasurable (h i).2.1))
    rw [single (inj.mono (su i)),lintegral_indicator (mt i)] at a
    exact a.2.symm

private def equiv (F : C1Diffeomorphism U W) : U ≃ᵐ W where
  toFun x := ⟨F.val.1 x,F.property.2.2.1 x.property⟩
  invFun y := ⟨F.val.2 y,F.property.2.2.2.1 y.property⟩
  left_inv x := Subtype.ext (F.property.2.2.2.2.1.1 x.property)
  right_inv y := Subtype.ext (F.property.2.2.2.2.1.2 y.property)
  measurable_toFun := F.property.2.2.2.2.2.1.continuousOn.domRestrict.measurable.subtype_mk
  measurable_invFun := F.property.2.2.2.2.2.2.continuousOn.domRestrict.measurable.subtype_mk

private def J (F : C1Diffeomorphism U W) (T : E N → G N m) (x : U) :=
  SurfaceAreaSpec.jac T (fderiv ℝ F.val.1) x.val

private lemma surfaceInt (hu : IsOpen U) (h : M ⊆ U) (g : E N → ℝ≥0∞) :
    (∫⁻ x : U, g x.val ∂surfaceMeasure U m M) = ∫⁻ x in M, g x ∂H m := by
  rw [surfaceMeasure,lintegral_subtype_comap hu.measurableSet,
    Measure.restrict_restrict hu.measurableSet,inter_eq_self_of_subset_right h]

private lemma mapSurface (F : C1Diffeomorphism U W) (h : M ⊆ U)
    (hj : AEMeasurable (J F T) (surfaceMeasure U m M))
    (a : ∀ g : E N → ℝ≥0∞, Measurable g →
      (∫⁻ y in F.val.1 '' M, g y ∂H m) =
      ∫⁻ x in M, g (F.val.1 x) * SurfaceAreaSpec.jac T (fderiv ℝ F.val.1) x ∂H m) :
    surfaceMeasure W m (F.val.1 '' M) =
      ((surfaceMeasure U m M).withDensity (J F T)).map (equiv F) := by
  apply Measure.ext_of_lintegral
  intro g hg
  obtain ⟨G,hG,rfl⟩ := (MeasurableEmbedding.subtype_coe F.property.2.1.measurableSet
    ).exists_measurable_extend hg (fun _ => inferInstance)
  rw [lintegral_map_equiv]
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul₀ (g := fun x => G ((equiv F) x).val) hj
    (hg.comp (equiv F).measurable).aemeasurable).symm
  have hw := (F.property.2.2.1.mono_left h).image_subset
  simp only [comp_apply,Pi.mul_apply]
  rw [surfaceInt F.property.2.1 hw,a G hG,← surfaceInt F.property.1 h]
  exact lintegral_congr fun _ => mul_comm _ _

private lemma test {V : Varifold U m} {θ : U → ℝ} (hV : V.Represents M θ T)
    (F : C1Diffeomorphism U W)
    (hj : AEMeasurable (J F T) (surfaceMeasure U m M))
    (he : surfaceMeasure W m (F.val.1 '' M) =
      ((surfaceMeasure U m M).withDensity (J F T)).map (equiv F))
    (φ : GrassmannBundle W m → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ z, φ z ∂V.push F) =
      ∫⁻ y, ENNReal.ofReal (θ ((equiv F).symm y)) * φ (y,pushed F T y.val)
        ∂surfaceMeasure W m (F.val.1 '' M) := by
  obtain ⟨hc,hj'⟩ := GrassmannPush.bundle_continuous (m := m) F
  let ψ := fun z : GrassmannBundle U m => φ (bundleMap F z) *
    ENNReal.ofReal (planeJacobian (fderiv ℝ F.val.1 z.1) z.2)
  have hψ : Measurable ψ := (hφ.comp hc.measurable).mul hj'.measurable.ennreal_ofReal
  let b := fun x : U => ENNReal.ofReal (θ x) * φ (bundleMap F (x,T x.val))
  have hb : AEMeasurable b (surfaceMeasure U m M) :=
    hV.1.2.2.2.2.2.1.ennreal_ofReal.mul ((hφ.comp hc.measurable).comp_aemeasurable
      (measurable_id.aemeasurable.prodMk hV.1.2.2.2.2.1))
  have eb (x : U) : ENNReal.ofReal (θ ((equiv F).symm (equiv F x))) *
      φ (equiv F x,pushed F T (equiv F x).val) = b x := by
    rw [MeasurableEquiv.symm_apply_apply]
    change _ * φ (_,pushed F T (F.val.1 x)) = _
    rw [pushed,F.property.2.2.2.2.1.1 x.property]
    rfl
  rw [GrassmannPush.push_test V F φ hφ,he,lintegral_map_equiv]
  simp_rw [eb]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hj hb]
  refine ((VarifoldTheory.representation hV).2.1 ψ hψ).trans ?_
  apply lintegral_congr
  intro x
  change φ (bundleMap F (x,T x.val)) * J F T x * ENNReal.ofReal (θ x) =
    J F T x * (ENNReal.ofReal (θ x) * φ (bundleMap F (x,T x.val)))
  ac_rfl

private lemma jacMeas (F : C1Diffeomorphism U W)
    (hT : AEMeasurable (fun x : U => T x.val) (surfaceMeasure U m M)) :
    AEMeasurable (J F T) (surfaceMeasure U m M) := by
  let j := fun z : GrassmannBundle U m => ENNReal.ofReal (planeJacobian (fderiv ℝ F.val.1 z.1) z.2)
  have hj : Measurable j := (GrassmannPush.bundle_continuous (m := m) F).2.measurable.ennreal_ofReal
  have eq : J F T = j ∘ (fun x : U => (x,T x.val)) := rfl
  rw [eq]
  exact hj.comp_aemeasurable (measurable_id.aemeasurable.prodMk hT)

private lemma weight {V : Varifold U m} {θ : U → ℝ}
    (hV : V.Represents M θ T) (F : C1Diffeomorphism U W)
    (P : Varifold W m) (hp : P.val = V.push F)
    (hj : AEMeasurable (J F T) (surfaceMeasure U m M))
    (he : surfaceMeasure W m (F.val.1 '' M) =
      ((surfaceMeasure U m M).withDensity (J F T)).map (equiv F))
    (hθ' : AEMeasurable (θ ∘ (equiv F).symm) (surfaceMeasure W m (F.val.1 '' M))) :
    P.weight = surfaceWeight m (F.val.1 '' M) (θ ∘ (equiv F).symm) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [Varifold.weight,hp,lintegral_map hg measurable_fst,surfaceWeight,
    lintegral_withDensity_eq_lintegral_mul₀ hθ'.ennreal_ofReal hg.aemeasurable]
  exact test hV F hj he (g ∘ Prod.fst) (hg.comp measurable_fst)

private lemma represent {V : Varifold U m} {θ : U → ℝ} (hm : 1 ≤ m)
    (hV : V.Represents M θ T) (F : C1Diffeomorphism U W)
    (P : Varifold W m) (hp : P.val = V.push F) :
    P.Represents (F.val.1 '' M) (θ ∘ (equiv F).symm) (pushed F T) ∧
    QuasiMeasurePreserving (equiv F).symm (surfaceMeasure W m (F.val.1 '' M))
      (surfaceMeasure U m M) := by
  obtain ⟨hu,hs,hr,ht,hT,hθ,hpos,_⟩ := hV.1
  have hn := V.property.2.1
  obtain ⟨hs',hr',ht',a⟩ := geometry hm hn hu hs hr ht F
  have hj := jacMeas F hT
  have he := mapSurface F hu hj a
  have hq : QuasiMeasurePreserving (equiv F).symm (surfaceMeasure W m (F.val.1 '' M))
      (surfaceMeasure U m M) := by
    refine ⟨(equiv F).symm.measurable,?_⟩
    rw [he,MeasurableEquiv.map_symm_map]
    exact withDensity_absolutelyContinuous _ _
  have hθ' := hθ.comp_quasiMeasurePreserving hq
  have hw := weight hV F P hp hj he hθ'
  have hf : IsLocallyFiniteMeasure (surfaceWeight m (F.val.1 '' M) (θ ∘ (equiv F).symm)) :=
    by rw [← hw]; exact (GrassmannPush.weight_radon P).2.1
  obtain ⟨Q,hQ⟩ := VarifoldTheory.realization F.property.2.1 hn
    (F.property.2.2.1.mono_left hu).image_subset hs' hr' ht' hθ' (hq.ae hpos) hf
  refine ⟨⟨hQ.1,?_⟩,hq⟩
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [hp,hQ.1.lintegral_graph hφ]
  exact test hV F hj he φ hφ

theorem push : RectifiablePushSpec.push := by
  intro N m U W M θ T V hm hv F
  let P : Varifold W m := ⟨V.push F,F.property.2.1,V.property.2.1,GrassmannPush.push_radon V F⟩
  refine ⟨P,rfl,(represent hm hv F P rfl).1,fun x hx => space F T (hv.1.1 hx),?_⟩
  rintro ⟨S,w,Q,hQ,hi⟩
  obtain ⟨h,hq⟩ := represent hm hQ F P rfl
  exact ⟨_,_,_,h,hq.ae hi⟩

end A056.RectifiablePush
