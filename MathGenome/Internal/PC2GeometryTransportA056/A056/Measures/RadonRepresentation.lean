import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonRepresentation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TestApproximation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LocalSignedRepresentation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.VectorPolar
import Mathlib.Analysis.Normed.Module.DoubleDual

noncomputable section
open MeasureTheory Filter Topology Set
open scoped CompactlySupported ContDiff ENNReal
namespace A056.RadonRepresentation
variable {d : ℕ} {Ω : Set (E d)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {k : WithTop ℕ∞}

private lemma approx (ho : IsOpen Ω) (hk : k ≤ (∞ : WithTop ℕ∞))
    (f : C_c(↥Ω,V)) {s : Set ↥Ω} (hs : IsOpen s) (hf : tsupport f ⊆ s)
    (ε : ℝ) (he : 0 < ε) :
    ∃ g : tests Ω V k, tsupport g.val ⊆ s ∧
      ((∀ x, ‖f x‖ ≤ 1) → ∀ x, ‖g.val x‖ ≤ 1) ∧ ∀ x, dist (g.val x) (f x) ≤ ε := by
  let F := Subtype.val.extend (⇑f) 0
  have eq (x : Ω) : F x = f x := Subtype.val_injective.extend_apply _ _ _
  have sub : tsupport F ⊆ Subtype.val '' tsupport f :=
    f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · have h : ContinuousOn F Ω := continuousOn_iff_continuous_domRestrict.mpr
        (show Continuous (fun y : Ω => F y) by simp_rw [eq]; exact f.continuous)
      exact h.continuousAt (ho.mem_nhds hx)
    · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp
        (fun h => hx (Subtype.coe_image_subset _ _ (sub h)))).symm
  obtain ⟨g,hg,hgc,hgs,hb,hd⟩ := TestApproximation.continuousApprox
    (ho.isOpenEmbedding_subtypeVal.isOpenMap _ hs) F hc
    (f.hasCompactSupport.extend_zero continuous_subtype_val) (sub.trans (image_mono hf)) ε he
  have hpre : IsCompact ((Subtype.val : Ω → E d) ⁻¹' tsupport g) := by
    rw [IsInducing.subtypeVal.isEmbedding.isCompact_iff, image_preimage_eq_of_subset
      (hgs.trans (image_subset_range _ _))]
    exact hgc
  have ht := tsupport_comp_subset_preimage g (continuous_subtype_val (p := (· ∈ Ω)))
  let G : C_c(↥Ω,V) := ⟨⟨_,hg.continuous.comp continuous_subtype_val⟩,
    hpre.of_isClosed_subset (isClosed_tsupport _) ht⟩
  refine ⟨⟨G,g,hg.of_le hk,fun _ => rfl⟩, fun x hx => ?_, fun h x => hb ?_ x.val,
    fun x => by rw [← eq]; exact (hd x.val).le⟩
  · obtain ⟨y,hy,hyx⟩ := hgs (ht hx)
    exact Subtype.val_injective hyx ▸ hy
  · intro y
    by_cases hy : y ∈ tsupport F
    · obtain ⟨z,_,rfl⟩ := sub hy
      rw [eq]
      exact h z
    · simp [image_eq_zero_of_notMem_tsupport hy]

private def joinU (U W : RCOpen ↥Ω) : RCOpen ↥Ω :=
  ⟨U.val ∪ W.val,U.property.1.union W.property.1,by
    rw [closure_union]; exact U.property.2.union W.property.2⟩

private def Lim (L : tests Ω V k →ₗ[ℝ] ℝ) (f : C_c(↥Ω,V)) (a : ℝ) : Prop :=
  ∃ (U : RCOpen ↥Ω) (g : ℕ → tests Ω V k) (e : ℕ → ℝ),
    (∀ n, tsupport (g n).val ⊆ U.val) ∧ (∀ n, 0 ≤ e n) ∧
    (∀ n x, dist ((g n).val x) (f x) ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
    Tendsto (fun n => L (g n)) atTop (𝓝 a)

variable {L : tests Ω V k →ₗ[ℝ] ℝ}
private lemma existsLim (ho : IsOpen Ω) (hk : k ≤ (∞ : WithTop ℕ∞))
    (hL : LocalBound L) (f : C_c(↥Ω,V)) : ∃ a, Lim L f a := by
  haveI := ho.locallyCompactSpace
  obtain ⟨s,hs,hfs,hc⟩ := exists_isOpen_superset_and_isCompact_closure f.hasCompactSupport.isCompact
  let U : RCOpen ↥Ω := ⟨s,hs,hc⟩
  obtain ⟨C,hC,h⟩ := hL U
  obtain ⟨e,hm,he,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg _ hd using fun n => approx ho hk f hs hfs _ (he n)
  have H : CauchySeq (fun n => L (g n)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := (((ht.add ht).const_mul C).eventually
      (gt_mem_nhds (show C * (0+0) < ε by simpa))).exists
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_eq_norm,Real.norm_eq_abs,← map_sub]
    refine lt_of_le_of_lt (h (g n - g N) ((tsupport_sub _ _).trans (union_subset (hg n) (hg N)))
      _ (add_nonneg (he N).le (he N).le) ?_) hN
    intro x
    change ‖(g n).val x - (g N).val x‖ ≤ _
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ (f x)).trans
      (add_le_add ((hd n x).trans (hm.antitone hn)) (hd N x))
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete H
  exact ⟨a,U,g,e,hg,fun n => (he n).le,hd,ht,ha⟩

private lemma limUnique (hL : LocalBound L) {f : C_c(↥Ω,V)} {a b : ℝ}
    (ha : Lim L f a) (hb : Lim L f b) : a = b := by
  obtain ⟨U,g,e,hg,he,hd,ht,ha⟩ := ha
  obtain ⟨W,j,r,hj,hr,hj',ht',hb⟩ := hb
  obtain ⟨D,_,h⟩ := hL (joinU U W)
  have H := le_of_tendsto_of_tendsto (ha.sub hb).abs ((ht.add ht').const_mul D)
    (Eventually.of_forall fun n => by
      simp only [Pi.sub_apply,Pi.add_apply,← map_sub]
      refine h (g n - j n) ((tsupport_sub _ _).trans (union_subset_union (hg n) (hj n)))
        _ (add_nonneg (he n) (hr n)) ?_
      intro x
      change ‖(g n).val x - (j n).val x‖ ≤ _
      rw [← dist_eq_norm]
      exact (dist_triangle_right _ _ (f x)).trans (add_le_add (hd n x) (hj' n x)))
  simpa [sub_eq_zero] using H

private def Bound (M : C_c(↥Ω,V) →ₗ[ℝ] ℝ) : Prop :=
  ∀ K : Set ↥Ω, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : C_c(↥Ω,V), tsupport f ⊆ K → ∀ r : ℝ, 0 ≤ r → (∀ x, ‖f x‖ ≤ r) → |M f| ≤ C*r

private lemma extension (ho : IsOpen Ω) (hk : k ≤ (∞ : WithTop ℕ∞))
    (hL : LocalBound L) : ∃ M : C_c(↥Ω,V) →ₗ[ℝ] ℝ, Bound M ∧ ∀ f : tests Ω V k, M f.val = L f := by
  haveI := ho.locallyCompactSpace
  choose A hA using existsLim ho hk hL
  let M : C_c(↥Ω,V) →ₗ[ℝ] ℝ := {
    toFun := A
    map_add' := by
      intro f b
      apply limUnique hL (hA _)
      obtain ⟨U,g,e,hg,he,hd,ht,ha⟩ := hA f
      obtain ⟨W,j,r,hj,hr,hj',ht',hb⟩ := hA b
      refine ⟨joinU U W,fun n => g n + j n,fun n => e n + r n,
        fun n => (tsupport_add _ _).trans (union_subset_union (hg n) (hj n)),
        fun n => add_nonneg (he n) (hr n),fun n x => ?_,by simpa using ht.add ht',
        by simpa only [map_add] using ha.add hb⟩
      exact (dist_add_add_le _ _ _ _).trans (add_le_add (hd n x) (hj' n x))
    map_smul' := by
      intro c f
      apply limUnique hL (hA _)
      obtain ⟨U,g,e,hg,he,hd,ht,ha⟩ := hA f
      refine ⟨U,fun n => c • g n,fun n => ‖c‖ * e n,
        fun n => (tsupport_smul_subset_right (fun _ => c) _).trans (hg n),
        fun n => mul_nonneg (norm_nonneg _) (he n),fun n x => ?_,
        by simpa using ht.const_mul ‖c‖,by simpa using ha.const_mul c⟩
      change dist (c • (g n).val x) (c • f x) ≤ _
      rw [dist_smul₀]
      exact mul_le_mul_of_nonneg_left (hd n x) (norm_nonneg _) }
  refine ⟨M,?_,fun f => limUnique hL (hA _) ?_⟩
  · intro K hc
    obtain ⟨s,hs,hks,hsc⟩ := exists_isOpen_superset_and_isCompact_closure hc
    let W : RCOpen ↥Ω := ⟨s,hs,hsc⟩
    obtain ⟨C,hC,h⟩ := hL W
    refine ⟨C,hC,fun f hf r hr hb => ?_⟩
    obtain ⟨U,g,e,hg,he,hd,ht,ha⟩ := hA f
    obtain ⟨D,_,h'⟩ := hL (joinU U W)
    obtain ⟨u,_,hu,htu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose j hj _ hj' using fun n => approx ho hk f hs (hf.trans hks) _ (hu n)
    have H := le_of_tendsto_of_tendsto ha.abs
      (((ht.add htu).const_mul D).add ((htu.const_add r).const_mul C))
      (Eventually.of_forall fun n => by
        have hh := h (j n) (hj n) _ (add_nonneg hr (hu n).le) (fun x => by
          exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans (by rw [← dist_eq_norm]; exact hj' n x))).trans (add_le_add (hb x) le_rfl))
        have hsub := h' (g n - j n)
          ((tsupport_sub _ _).trans (union_subset_union (hg n) (hj n)))
          _ (add_nonneg (he n) (hu n).le) (fun x => by
            change ‖(g n).val x - (j n).val x‖ ≤ _
            rw [← dist_eq_norm]
            exact (dist_triangle_right _ _ (f x)).trans (add_le_add (hd n x) (hj' n x)))
        rw [map_sub] at hsub
        exact (abs_sub_abs_le_abs_sub (L (g n)) (L (j n)) |>.trans hsub |>.trans
          le_rfl |> sub_le_iff_le_add.mp).trans (add_le_add le_rfl hh))
    change |A f| ≤ C*r
    simpa using H
  · obtain ⟨s,hs,hfs,hc⟩ := exists_isOpen_superset_and_isCompact_closure f.val.hasCompactSupport.isCompact
    exact ⟨⟨s,hs,hc⟩,fun _ => f,0,fun _ => hfs,fun _ => le_rfl,
      fun _ _ => (dist_self _).le,tendsto_const_nhds,tendsto_const_nhds⟩

section Pair
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [IsLocallyFiniteMeasure ν] {σ : X → Dual V}
  (hm : @Measurable _ _ _ (borel _) σ) (hu : ∀ᵐ x ∂ν, ‖σ x‖ = 1)
include hm hu

private lemma pairInt (f : C_c(X,V)) : Integrable (fun x => σ x (f x)) ν := by
  letI := borel (Dual V)
  haveI : BorelSpace (Dual V) := ⟨rfl⟩
  haveI := FiniteDimensional.proper ℝ (Dual V)
  refine (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport (μ := ν)).mono
    ?_ ?_
  · have h : Continuous (fun p : Dual V × V => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact h.comp_aestronglyMeasurable (hm.aestronglyMeasurable.prodMk f.continuous.aestronglyMeasurable)
  filter_upwards [hu] with x hx
  exact ((σ x).le_opNorm _).trans (by rw [hx,one_mul]; exact le_rfl)

private def pair (hm : @Measurable _ _ _ (borel _) σ) (hu : ∀ᵐ x ∂ν, ‖σ x‖ = 1) :
    C_c(X,V) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, σ x (f x) ∂ν
  map_add' f g := by
    rw [← integral_add (pairInt hm hu f) (pairInt hm hu g)]
    simp
  map_smul' c f := by simp [integral_const_mul]

private lemma pairEst {K : Set X} (hc : IsCompact K) (f : C_c(X,V))
    (hf : tsupport f ⊆ K) (r : ℝ) (hr : 0 ≤ r) (hb : ∀ x, ‖f x‖ ≤ r) :
    |pair hm hu f| ≤ ν.real K * r := by
  change |∫ x, σ x (f x) ∂ν| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← smul_eq_mul, ← integral_indicator_const r hc.measurableSet]
  apply integral_mono_ae (pairInt hm hu f).norm
    ((integrableOn_const hc.measure_lt_top.ne).integrable_indicator hc.measurableSet)
  filter_upwards [hu] with x hx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK]
    exact ((σ x).le_opNorm _).trans (by simpa [hx] using hb x)
  · simp [hxK,image_eq_zero_of_notMem_tsupport (mt (@hf x) hxK)]
end Pair

private lemma extBound (ho : IsOpen Ω) (hk : k ≤ (∞ : WithTop ℕ∞))
    {M N : C_c(↥Ω,V) →ₗ[ℝ] ℝ} (hM : Bound M) (hN : Bound N)
    (h : ∀ g : tests Ω V k, M g.val = N g.val) : M = N := by
  haveI := ho.locallyCompactSpace
  ext f
  obtain ⟨s,hs,hfs,hc⟩ := exists_isOpen_superset_and_isCompact_closure f.hasCompactSupport.isCompact
  obtain ⟨C,hC,hc'⟩ := hM _ hc
  obtain ⟨D,hD,hd'⟩ := hN _ hc
  obtain ⟨e,_,he,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg _ hd using fun n => approx ho hk f hs hfs _ (he n)
  have H := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := |M f - N f|) (f := atTop))
    ((ht.const_mul C).add (ht.const_mul D)) (Eventually.of_forall fun n => by
      have sub : tsupport (⇑((g n).val - f)) ⊆ closure s :=
        (tsupport_sub _ _).trans ((union_subset (hg n) hfs).trans subset_closure)
      have b (x) : ‖((g n).val - f) x‖ ≤ e n := by
        simpa [dist_eq_norm] using hd n x
      have a := hc' _ sub _ (he n).le b
      have c := hd' _ sub _ (he n).le b
      rw [map_sub,h,abs_sub_comm] at a
      rw [map_sub] at c
      exact (abs_sub_le _ (N (g n).val) _).trans (add_le_add a c))
  simpa [sub_eq_zero] using H

section Coordinates
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X]

private lemma scalarDensity {ν : Measure X} {a : X → ℝ} (ha : Measurable a)
    (hi : Integrable a ν) (f : C_c(X,ℝ)) :
    (∫ᵛ x, f x ∂•(ν.withDensityᵥ a)) = ∫ x, f x * a x ∂ν := by
  have hp := isFiniteMeasure_withDensity_ofReal hi.2
  have hn := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have h (b : X → ℝ) (hb : Measurable b)
      [IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (b x))] :
      Integrable (fun x => (ENNReal.ofReal (b x)).toReal • f x) ν :=
    (integrable_withDensity_iff_integrable_smul' hb.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  have hb : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => mul_comm x y
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi,hb,
    VectorMeasure.integral_sub_vectorMeasure (LocalSigned.integrable _ f) (LocalSigned.integrable _ f),
    VectorMeasure.integral_toSignedMeasure,VectorMeasure.integral_toSignedMeasure,
    integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul ha.fun_neg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_sub (h a ha) (h (fun x => -a x) ha.fun_neg)]
  congr 1
  funext x
  simp only [Pi.neg_apply,smul_eq_mul,← sub_mul,ENNReal.toReal_ofReal']
  rcases le_total (a x) 0 with hx | hx
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]; ring

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
private def post (l : V →L[ℝ] W) : C_c(X,V) →ₗ[ℝ] C_c(X,W) where
  toFun f := ⟨⟨_,l.continuous.comp f.continuous⟩,
    f.hasCompactSupport.comp_left (map_zero l)⟩
  map_add' f g := by ext x; exact map_add l _ _
  map_smul' c f := by ext x; exact map_smul l _ _

private lemma postSub (l : V →L[ℝ] W) (f : C_c(X,V)) :
    tsupport (post l f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx hz
  exact hx (show l (f x) = 0 by rw [show f x = 0 from hz,map_zero])

private abbrev ev (v : V) : Dual (Dual V) := NormedSpace.inclusionInDoubleDual ℝ V v
private abbrev line (v : V) : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v

private lemma coordPair (μ : LocalVectorMeasure X (Dual V))
    [IsLocallyFiniteMeasure μ.variation] {σ : X → Dual V}
    (hm : @Measurable _ _ _ (borel _) σ) (hu : ∀ᵐ x ∂μ.variation, ‖σ x‖ = 1)
    (hp : ∀ U, μ.val U = (μ.variation.restrict U.val).withDensityᵥ σ)
    (v : V) (U : RCOpen X) (f : C_c(X,ℝ)) (hf : tsupport f ⊆ U.val) :
    (∫ᵛ x, f x ∂•(μ.coordinate U (ev v))) = pair hm hu (post (line v) f) := by
  letI := borel (Dual V)
  haveI : BorelSpace (Dual V) := ⟨rfl⟩
  haveI := FiniteDimensional.proper ℝ (Dual V)
  let ν := μ.variation.restrict U.val
  haveI : IsFiniteMeasure ν := by
    unfold ν
    rw [μ.variation_restrict]
    exact μ.property.1 U
  have hi : Integrable σ ν := by
    refine (integrable_const (μ := ν) (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hu] with x hx using hx.le
  have he : μ.coordinate U (ev v) = ν.withDensityᵥ (fun x => ev v (σ x)) := by
    ext s hs
    change ev v (μ.val U s) = _
    rw [hp,withDensityᵥ_apply hi hs,withDensityᵥ_apply ((ev v).integrable_comp hi) hs,
      (ev v).integral_comp_comm hi.integrableOn]
  erw [he,scalarDensity ((ev v).continuous.measurable.comp hm) ((ev v).integrable_comp hi),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hf x) hx),zero_mul])]
  change _ = ∫ x, σ x (f x • v) ∂μ.variation
  simp only [map_smul,smul_eq_mul]
  rfl
end Coordinates

private lemma assemble {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (m : ι → LocalVectorMeasure ↥Ω ℝ) :
    ∃ μ : LocalVectorMeasure ↥Ω (Dual V), ∀ i U, μ.coordinate U (ev (b i)) = (m i).val U := by
  classical
  let l := fun i => (b.coord i).toContinuousLinearMap
  let a := fun (U : RCOpen ↥Ω) i => VectorMeasure.mapRangeL (line (l i)) ((m i).val U)
  let r := fun U => ∑ i, a U i
  have app (U : RCOpen ↥Ω) (s : Set ↥Ω) :
      r U s = ∑ i, ((m i).val U s) • l i := by
    unfold r
    rw [FunLike.coe_sum,Finset.sum_apply]
    rfl
  have hc : CompatibleRestrictions r := by
    constructor
    · intro U
      have hi (i) : IsFiniteMeasure (a U i).variation := by
        haveI := (m i).property.1 U
        have h : (a U i).variation ≤ ‖l i‖ₑ • ((m i).val U).variation := by
          apply VectorMeasure.variation_le_of_forall_enorm_le
          intro s _
          change ‖((m i).val U s) • l i‖ₑ ≤ _
          rw [enorm_smul, mul_comm,Measure.smul_apply,smul_eq_mul]
          exact mul_le_mul_right ((m i).val U |>.enorm_measure_le_variation s) _
        haveI : IsFiniteMeasure (‖l i‖ₑ • ((m i).val U).variation) := ⟨by
          rw [Measure.smul_apply,smul_eq_mul]
          exact ENNReal.mul_lt_top enorm_lt_top (measure_lt_top _ _)⟩
        exact isFiniteMeasure_of_le _ h
      exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le Finset.univ (a U))
    intro U W h
    apply VectorMeasure.ext; intro s hs
    rw [VectorMeasure.restrict_apply _ U.property.1.measurableSet hs,app,app]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← (m i).property.2 U W h,VectorMeasure.restrict_apply _ U.property.1.measurableSet hs]
  refine ⟨⟨r,hc⟩,fun i U => ?_⟩
  ext s hs
  change r U s (b i) = _
  rw [app]
  simp [ContinuousLinearMap.sum_apply,l,Module.Basis.repr_self,Finsupp.single_apply]

private lemma existence (ho : IsOpen Ω) (hk : k ≤ (∞ : WithTop ℕ∞))
    (hL : LocalBound L) : ∃ μ, Represents L μ := by
  haveI := ho.locallyCompactSpace
  obtain ⟨M,hM,hML⟩ := extension ho hk hL
  let b := Module.finBasis ℝ V
  have H (v : V) := localSignedRepresentation (M.comp (post (line v))) (by
    intro K hc
    obtain ⟨C,hC,h⟩ := hM _ hc
    refine ⟨C * ‖v‖,mul_nonneg hC (norm_nonneg _),fun f hf r hr hb => ?_⟩
    rw [mul_assoc]
    apply h _ ((postSub _ _).trans hf) _ (mul_nonneg (norm_nonneg _) hr)
    intro x
    change ‖f x • v‖ ≤ _
    rw [norm_smul,mul_comm,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  choose m hm using fun i => (H (b i)).exists
  obtain ⟨μ,hμ⟩ := assemble b m
  obtain ⟨σ,hs,hu,hp⟩ := μ.polar
  haveI := μ.variation_radon.2.1
  refine ⟨μ,μ.variation_radon,σ,hs,hu,hp,fun f => ?_⟩
  rw [← hML]
  change M f.val = pair hs hu f.val
  let g := fun i => post (b.coord i).toContinuousLinearMap f.val
  have e : f.val = ∑ i, post (line (b i)) (g i) := by
    ext x
    rw [CompactlySupportedContinuousMap.sum_apply]
    exact (b.sum_repr (f.val x)).symm
  rw [e,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨s,hso,hgs,hc⟩ := exists_isOpen_superset_and_isCompact_closure (g i).hasCompactSupport.isCompact
  let U : RCOpen ↥Ω := ⟨s,hso,hc⟩
  rw [← coordPair μ hs hu hp (b i) U (g i) hgs,hμ]
  exact ((hm i).2 U (g i) hgs).symm

private lemma uniqueness (ho : IsOpen Ω) (hk : k ≤ (∞ : WithTop ℕ∞))
    {μ ν : LocalVectorMeasure ↥Ω (Dual V)} (hμ : Represents L μ) (hν : Represents L ν) :
    μ = ν := by
  haveI := ho.locallyCompactSpace
  obtain ⟨hr,σ,hs,hu,hp,he⟩ := hμ
  obtain ⟨hr',τ,hs',hu',hp',he'⟩ := hν
  haveI := hr.2.1
  haveI := hr'.2.1
  have h : pair hs hu = pair hs' hu' := by
    apply extBound ho hk
    · exact fun K hc => ⟨μ.variation.real K,ENNReal.toReal_nonneg,pairEst hs hu hc⟩
    · exact fun K hc => ⟨ν.variation.real K,ENNReal.toReal_nonneg,pairEst hs' hu' hc⟩
    exact fun f => (he f).symm.trans (he' f)
  refine Subtype.ext (funext fun U => ?_)
  ext s hms v
  have e := LocalSigned.restrict_eq (μ.coordinate U (ev v)) (ν.coordinate U (ev v)) U
    (fun f hf => by rw [coordPair μ hs hu hp v U f hf,coordPair ν hs' hu' hp' v U f hf,h])
  rw [μ.coordinate_restrict _ U U Subset.rfl,ν.coordinate_restrict _ U U Subset.rfl] at e
  exact congrArg (fun m : SignedMeasure ↥Ω => m s) e

private def reflexive (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃ₗᵢ[ℝ] Dual (Dual V) := by
  refine LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ) ?_
  intro l
  let b := Module.finBasis ℝ V
  let c := fun i => (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, l (c i) • b i,?_⟩
  ext w
  change w (∑ i, l (c i) • b i) = l w
  have e : w = ∑ i, w (b i) • c i := by
    ext x
    have h := congrArg w (b.sum_repr x)
    rw [map_sum] at h
    rw [sum_apply,← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact mul_comm _ _
  conv_rhs => rw [e]
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul]; exact mul_comm _ _

private lemma value_le (ho : IsOpen Ω) (hk : k ≤ (∞ : WithTop ℕ∞))
    {M : C_c(↥Ω,V) →ₗ[ℝ] ℝ} (hM : Bound M) (he : ∀ f : tests Ω V k, M f.val = L f)
    {s : Set ↥Ω} (hs : IsOpen s) (f : C_c(↥Ω,V)) (hf : tsupport f ⊆ s)
    (hb : ∀ x, ‖f x‖ ≤ 1) : ENNReal.ofReal (M f) ≤ unitSup L s := by
  haveI := ho.locallyCompactSpace
  obtain ⟨t,ht,hft,hc⟩ := exists_isOpen_superset_and_isCompact_closure f.hasCompactSupport.isCompact
  obtain ⟨C,_,h⟩ := hM _ hc
  obtain ⟨e,_,hp,he'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg hgb hd using fun n => approx ho hk f (hs.inter ht) (subset_inter hf hft) _ (hp n)
  have lim : Tendsto (fun n => M (g n).val) atTop (𝓝 (M f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      (show Tendsto (fun n => C * e n) atTop (𝓝 0) by simpa using he'.const_mul C)
    rw [dist_eq_norm,Real.norm_eq_abs,← map_sub]
    apply h _ ((tsupport_sub _ _).trans
      ((union_subset ((hg n).trans inter_subset_right) hft).trans subset_closure)) _ (hp n).le
    intro x
    simpa [dist_eq_norm] using hd n x
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim)
  refine Eventually.of_forall fun n => ?_
  change ENNReal.ofReal (M (g n).val) ≤ _
  rw [he]
  exact le_iSup_of_le (g n) (le_iSup_of_le ((hg n).trans inter_subset_left)
    (le_iSup_of_le (hgb n hb) le_rfl))

private lemma mass (ho : IsOpen Ω) (hk : k ≤ (∞ : WithTop ℕ∞))
    (μ : LocalVectorMeasure ↥Ω (Dual V)) (h : Represents L μ) :
    LocalBound L ∧ ∀ s : Set ↥Ω, IsOpen s → μ.variation s = unitSup L s := by
  haveI := ho.locallyCompactSpace
  obtain ⟨hr,σ,hm,hu,hp,he⟩ := h
  haveI := hr.2.1
  have hM : Bound (pair hm hu) :=
    fun K hc => ⟨μ.variation.real K,ENNReal.toReal_nonneg,pairEst hm hu hc⟩
  constructor
  · intro U
    obtain ⟨C,hC,hb⟩ := hM _ U.property.2
    refine ⟨C,hC,fun f hf => ?_⟩
    rw [he]
    exact hb _ (hf.trans subset_closure)
  intro s hs
  rw [μ.variation_dual σ hm hu hp s hs]
  let e := reflexive V
  apply le_antisymm
  · refine iSup_le fun f => iSup_le fun hf => iSup_le fun hb => ?_
    let g := post e.symm.toContinuousLinearEquiv.toContinuousLinearMap f
    have hg : tsupport g ⊆ s := (postSub _ _).trans hf
    have hgb (x) : ‖g x‖ ≤ 1 := (e.symm.norm_map (f x)).le.trans (hb x)
    have eq : (∫ x, f x (σ x) ∂μ.variation) = pair hm hu g := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      exact congrArg (fun l : Dual (Dual V) => l (σ x)) (e.apply_symm_apply (f x)).symm
    rw [eq]
    exact value_le ho hk hM (fun f => (he f).symm) hs g hg hgb
  · refine iSup_le fun f => iSup_le fun hf => iSup_le fun hb => ?_
    let g := post e.toContinuousLinearEquiv.toContinuousLinearMap f.val
    have hg : tsupport g ⊆ s := (postSub _ _).trans hf
    have hgb (x) : ‖g x‖ ≤ 1 := (e.norm_map (f.val x)).le.trans (hb x)
    rw [he]
    exact le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hgb le_rfl))

theorem representation : Spec := by
  intro d Ω ho V _ _ _ k hk L
  refine ⟨⟨fun h => ?_,fun h => ?_⟩,mass ho hk⟩
  · obtain ⟨μ,hμ⟩ := existence ho hk h
    exact ⟨μ,hμ,fun _ hν => uniqueness ho hk hν hμ⟩
  · obtain ⟨μ,hμ⟩ := h.exists
    exact (mass ho hk μ hμ).1

/-- Every local dual-valued measure induces a unique test functional.
Its bounds and open-set masses follow from the second part of representation. -/
theorem functional (ho : IsOpen Ω) (k : WithTop ℕ∞)
    (μ : LocalVectorMeasure ↥Ω (Dual V)) : ∃! L : tests Ω V k →ₗ[ℝ] ℝ, Represents L μ := by
  haveI := ho.locallyCompactSpace
  haveI := μ.variation_radon.2.1
  obtain ⟨σ,hm,hu,hp⟩ := μ.polar
  refine ⟨(pair hm hu).comp (tests Ω V k).subtype,
    ⟨μ.variation_radon,σ,hm,hu,hp,fun _ => rfl⟩,?_⟩
  rintro L ⟨_,τ,hm',hu',hp',he⟩
  apply LinearMap.ext
  intro f
  obtain ⟨s,hs,hfs,hc⟩ := exists_isOpen_superset_and_isCompact_closure f.val.hasCompactSupport.isCompact
  let U : RCOpen ↥Ω := ⟨s,hs,hc⟩
  let ν := μ.variation.restrict U.val
  haveI : IsFiniteMeasure ν := by
    unfold ν
    rw [μ.variation_restrict]
    exact μ.property.1 U
  letI := borel (Dual V)
  haveI : BorelSpace (Dual V) := ⟨rfl⟩
  haveI := FiniteDimensional.proper ℝ (Dual V)
  have hi {a : Ω → Dual V} (h : Measurable a) (ha : ∀ᵐ x ∂μ.variation, ‖a x‖ = 1) :
      Integrable a ν := by
    refine (integrable_const (μ := ν) (1 : ℝ)).mono' h.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae ha] with x hx using hx.le
  have ha := (hi hm' hu').ae_eq_of_withDensityᵥ_eq (hi hm hu) ((hp' U).symm.trans (hp U))
  rw [he]
  change _ = ∫ x, σ x (f.val x) ∂μ.variation
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hs.measurableSet).mp ha] with x hx
  by_cases h : x ∈ s
  · rw [hx h]
  · simp [image_eq_zero_of_notMem_tsupport (mt (@hfs x) h)]

end A056.RadonRepresentation
