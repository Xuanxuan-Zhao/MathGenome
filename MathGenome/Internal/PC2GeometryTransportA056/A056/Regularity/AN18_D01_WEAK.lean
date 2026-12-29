import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_WEAK
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonRepresentation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported InnerProductSpace
namespace A056.Varifold
open RadonRepresentation
variable {N m : ℕ} {U : Set (E N)}

open private pair pairEst from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonRepresentation

private lemma integratePolar {ρ : Measure U} [IsFiniteMeasure ρ]
    {a : U → E N} (ha : Measurable a) (hu : ∀ᵐ x ∂ρ, ‖a x‖ = 1)
    (μ : VectorMeasure U (E N)) [IsFiniteMeasure μ.variation]
    (hp : μ = ρ.withDensityᵥ a) (f : C_c(↥U,E N)) :
    (∫ᵛ x, f x ∂[innerSL ℝ; μ]) = ∫ x, ⟪f x, a x⟫_ℝ ∂ρ := by
  have hi : Integrable a ρ := (integrable_const (1 : ℝ)).mono' ha.aestronglyMeasurable
    (hu.mono fun _ h => h.le)
  have est (g : U → E N) (hg : Integrable g ρ) :
      Integrable (fun x => ⟪g x, a x⟫_ℝ) ρ := by
    refine hg.mono ((continuous_fst.inner continuous_snd).comp_aestronglyMeasurable (hg.aestronglyMeasurable.prodMk hi.aestronglyMeasurable)) ?_
    filter_upwards [hu] with x hx
    simpa [hx] using norm_inner_le_norm (𝕜 := ℝ) (g x) (a x)
  have hs (g : SimpleFunc U (E N)) :
      (∫ᵛ x, g x ∂[innerSL ℝ; μ]) = ∫ x, ⟪g x, a x⟫_ℝ ∂ρ := by
    induction g using SimpleFunc.induction with
    | @const c s hs =>
      have e : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const U c)
          (SimpleFunc.const U (0 : E N))) = s.indicator (fun _ => c) := by
        funext x
        by_cases h : x ∈ s <;> simp [h]
      rw [e, VectorMeasure.integral_indicator_const c hs, hp, withDensityᵥ_apply hi hs,
        ← (innerSL ℝ c).integral_comp_comm hi.integrableOn, ← integral_indicator hs]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by by_cases h : x ∈ s <;> simp [h]
    | @add g h _ ig ih =>
      change (∫ᵛ x, g x + h x ∂[innerSL ℝ; μ]) = ∫ x, ⟪g x + h x, a x⟫_ℝ ∂ρ
      simp_rw [inner_add_left]
      rw [VectorMeasure.integral_fun_add g.integrable_of_isFiniteMeasure
        h.integrable_of_isFiniteMeasure, ig, ih, integral_add
          (est g g.integrable_of_isFiniteMeasure) (est h h.integrable_of_isFiniteMeasure)]
  let g := SimpleFunc.approxOn f f.continuous.measurable univ 0 (mem_univ _)
  have ht (x : U) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn f.continuous.measurable (mem_univ _) (subset_closure (mem_univ _))
  have hb (n) (x : U) : ‖g n x‖ ≤ ‖f x‖ + ‖f x‖ :=
    SimpleFunc.norm_approxOn_zero_le f.continuous.measurable (mem_univ _) x n
  have bi (ν : Measure U) [IsFiniteMeasure ν] : Integrable (fun x => ‖f x‖ + ‖f x‖) ν := by
    have h := (f.continuous.integrable_of_hasCompactSupport (μ := ν) f.hasCompactSupport).norm
    exact h.add h
  have hv := VectorMeasure.tendsto_integral_of_dominated_convergence (μ := μ)
    (B := innerSL ℝ) (f := ⇑f) _ (fun n => (g n).aestronglyMeasurable)
    (bi _) (fun n => ae_of_all _ (hb n)) (ae_of_all _ ht)
  simp_rw [hs] at hv
  apply tendsto_nhds_unique hv
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (est (g n) (g n).integrable_of_isFiniteMeasure).aestronglyMeasurable) (bi _) ?_ ?_
  · intro n
    filter_upwards [hu] with x hx
    exact (norm_inner_le_norm _ _).trans (by rw [hx,mul_one]; exact hb n x)
  · exact ae_of_all _ fun x => (ht x).inner tendsto_const_nhds

private lemma localPair {ρ : Measure U} [IsLocallyFiniteMeasure ρ]
    {a : U → E N} (ha : Measurable a) (hu : ∀ᵐ x ∂ρ, ‖a x‖ = 1)
    (μ : LocalVectorMeasure U (E N))
    (hp : ∀ W, μ.val W = (ρ.restrict W.val).withDensityᵥ a)
    (W : RCOpen U) (f : C_c(↥U,E N)) (hf : tsupport f ⊆ W.val) :
    (∫ᵛ x, f x ∂[innerSL ℝ; μ.val W]) = ∫ x, ⟪a x, f x⟫_ℝ ∂ρ := by
  have : IsFiniteMeasure (ρ.restrict W.val) :=
    ⟨by simpa using (measure_mono (subset_closure (s := W.val)) (μ := ρ)).trans_lt W.property.2.measure_lt_top⟩
  have := μ.property.1 W
  rw [integratePolar ha (ae_restrict_of_ae hu) _ (hp W),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hf x) hx),inner_zero_left])]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

private abbrev Tests (U : Set (E N)) := tests U (E N) 1

private lemma action (ho : IsOpen U) (μ : LocalVectorMeasure U (E N)) :
    ∃ L : Tests U →ₗ[ℝ] ℝ,
      (∀ (W : RCOpen U) (f : Tests U), tsupport f.val ⊆ W.val →
        (∫ᵛ x, f.val x ∂[innerSL ℝ; μ.val W]) = L f) ∧
      ∀ (f : Tests U) (r : ℝ), 0 ≤ r → (∀ x, ‖f.val x‖ ≤ r) →
        |L f| ≤ μ.variation.real (tsupport f.val) * r := by
  have := ho.locallyCompactSpace
  have := μ.variation_radon.2.1
  obtain ⟨a,ha,hu,hp⟩ := μ.polar
  rw [← BorelSpace.measurable_eq (α := E N)] at ha
  let e := InnerProductSpace.toDual ℝ (E N)
  have hm : @Measurable _ _ _ (borel _) (fun x => e (a x)) :=
    e.continuous.measurable.comp ha
  have hb : ∀ᵐ x ∂μ.variation, ‖e (a x)‖ = 1 := by simpa using hu
  refine ⟨(pair hm hb).comp (Tests U).subtype, fun W f hf => ?_, fun f r hr h => ?_⟩
  · exact localPair ha hu μ hp W f.val hf
  · exact pairEst hm hb f.val.hasCompactSupport.isCompact f.val Subset.rfl r hr h

private lemma realize (ho : IsOpen U) (L : Tests U →ₗ[ℝ] ℝ) (hL : LocalBound L) :
    ∃ μ : LocalVectorMeasure U (E N),
      (∀ (W : RCOpen U) (f : Tests U), tsupport f.val ⊆ W.val →
        (∫ᵛ x, f.val x ∂[innerSL ℝ; μ.val W]) = L f) ∧
      ∀ O : Set U, IsOpen O → μ.variation O = unitSup L O := by
  have := ho.locallyCompactSpace
  obtain ⟨hex,hmass⟩ := representation ho (k := 1) (by simp) L
  obtain ⟨ν,hν⟩ := (hex.mp hL).exists
  have he := (hmass ν hν).2
  obtain ⟨hr,σ,hm,hu,hp,hl⟩ := hν
  have := hr.2.1
  let := borel (Dual (E N))
  have : BorelSpace (Dual (E N)) := ⟨rfl⟩
  let e := InnerProductSpace.toDual ℝ (E N)
  let a := fun x => e.symm (σ x)
  have ha : Measurable a := e.symm.continuous.measurable.comp hm
  have hu' : ∀ᵐ x ∂ν.variation, ‖a x‖ = 1 := by simpa [a] using hu
  have hi : LocallyIntegrable a ν.variation := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    refine (integrableOn_const hK.measure_lt_top.ne (C := (1 : ℝ))).mono'
      ha.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hu'] with x hx using hx.le
  obtain ⟨⟨μ,hμ⟩,hv⟩ := LocalVectorMeasure.density _ hr a hi
  refine ⟨μ,fun W f hf => ?_,fun O hO => ?_⟩
  · rw [localPair ha hu' μ hμ W f.val hf,hl]
    apply integral_congr_ae
    exact ae_of_all _ fun x => congrArg (fun l : Dual (E N) => l (f.val x))
      (e.apply_symm_apply (σ x))
  · have h : (fun x => ‖a x‖ₑ) =ᵐ[ν.variation] (1 : U → ℝ≥0∞) := by
      filter_upwards [hu'] with x hx
      rw [← ofReal_norm,hx, ENNReal.ofReal_one]; rfl
    rw [hv μ hμ,withDensity_congr_ae h,withDensity_one,he O hO]

private lemma extendTest (ho : IsOpen U) (f : Tests U) :
    ∃ X : VariationTest U, ∀ x : U, X.val x = f.val x := by
  obtain ⟨g,hg,eg⟩ := f.property
  let F := Subtype.val.extend (⇑f.val) 0
  have eq (x : U) : F x = f.val x := Subtype.val_injective.extend_apply _ _ _
  have sub : tsupport F ⊆ Subtype.val '' tsupport f.val :=
    f.val.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
  have hs := sub.trans (Subtype.coe_image_subset _ _)
  refine ⟨⟨F,?_,f.val.hasCompactSupport.extend_zero continuous_subtype_val,hs⟩,eq⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (eq ⟨y,hy⟩).trans (eg ⟨y,hy⟩).symm
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx))

private lemma compactField (X : VariationTest U) :
    IsCompact ((Subtype.val : U → E N) ⁻¹' tsupport X.val) := by
  rw [IsInducing.subtypeVal.isEmbedding.isCompact_iff, image_preimage_eq_of_subset
    (X.property.2.2.trans (by simp))]
  exact X.property.2.1

private def asTest (X : VariationTest U) : Tests U :=
  ⟨⟨⟨_,X.property.1.continuous.comp continuous_subtype_val⟩,
    (compactField X).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage X.val continuous_subtype_val)⟩,
    X.val,X.property.1,fun _ => rfl⟩

open private bundleCompact from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau

theorem firstVariation_tendsto {v : ℕ → Varifold U m} {V : Varifold U m}
    (hv : WeaklyConverges atTop v V) (X : VariationTest U) :
    Tendsto (fun i => (v i).firstVariation X) atTop (𝓝 (V.firstVariation X)) := by
  have : CompactSpace (G N m) := plane_compact N m
  let f := fun z : GrassmannBundle U m => tangentialDiv z.2 X.val z.1.val
  let T : (E N →L[ℝ] E N) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ (E N) A.toLinearMap
      map_add' := fun A B => map_add (LinearMap.trace ℝ (E N)) A.toLinearMap B.toLinearMap
      map_smul' := fun c A => map_smul (LinearMap.trace ℝ (E N)) c A.toLinearMap }
  have hc : Continuous f := T.continuous_of_finiteDimensional.comp
    ((continuous_subtype_val.comp continuous_snd).clm_comp
      ((X.property.1.continuous_fderiv one_ne_zero).comp
        (continuous_subtype_val.comp continuous_fst)))
  have hk : HasCompactSupport f := by
    refine (bundleCompact (m := m) (compactField X)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ (bundleCompact (m := m) (compactField X)).isClosed)
    intro z hz
    by_contra hn
    have h : z.1.val ∉ tsupport X.val := hn
    apply hz
    unfold f tangentialDiv
    have hd : z.1.val ∉ tsupport (fderiv ℝ X.val) := fun h1 => h (tsupport_fderiv_subset ℝ h1)
    rw [image_eq_zero_of_notMem_tsupport hd]
    rw [ContinuousLinearMap.comp_zero]
    exact map_zero T
  exact hv ⟨⟨f,hc⟩,hk⟩

private lemma action_eq (V : Varifold U m) (μ : LocalVectorMeasure U (E N))
    (hμ : V.HasFirstVariation μ) (L : Tests U →ₗ[ℝ] ℝ)
    (he : ∀ (W : RCOpen U) (f : Tests U), tsupport f.val ⊆ W.val →
        (∫ᵛ x, f.val x ∂[innerSL ℝ; μ.val W]) = L f)
    (X : VariationTest U) : V.firstVariation X = L (asTest X) := by
  have := V.property.1.locallyCompactSpace
  obtain ⟨s,hs,hsub,hc⟩ := exists_isOpen_superset_and_isCompact_closure (compactField X)
  let W : RCOpen U := ⟨s,hs,hc⟩
  exact (hμ X W hsub).trans (he W (asTest X)
    ((tsupport_comp_subset_preimage X.val continuous_subtype_val).trans hsub))

theorem firstVariation_limit {v : ℕ → Varifold U m} {V : Varifold U m}
    (hv : WeaklyConverges atTop v V) (ν : ℕ → LocalVectorMeasure U (E N))
    (hν : ∀ i, (v i).HasFirstVariation (ν i))
    (hb : ∀ K : Set U, IsCompact K → (⨆ i, (ν i).variation K) < ∞) :
    ∃ μ : LocalVectorMeasure U (E N), V.HasFirstVariation μ ∧
      ∀ O : Set U, IsOpen O → μ.variation O ≤ liminf (fun i => (ν i).variation O) atTop := by
  have ho := V.property.1
  have := ho.locallyCompactSpace
  choose A he hest using fun i => action ho (ν i)
  have ht (X : VariationTest U) :
      Tendsto (fun i => A i (asTest X)) atTop (𝓝 (V.firstVariation X)) := by
    simp_rw [← fun i => action_eq (v i) (ν i) (hν i) (A i) (he i) X]
    exact firstVariation_tendsto hv X
  have converges (f : Tests U) : ∃ l, Tendsto (fun i => A i f) atTop (𝓝 l) := by
    obtain ⟨X,hX⟩ := extendTest ho f
    have e : asTest X = f := Subtype.ext (CompactlySupportedContinuousMap.ext hX)
    exact ⟨V.firstVariation X, e ▸ ht X⟩
  choose l hl using converges
  let L : Tests U →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun f g => tendsto_nhds_unique (hl (f+g))
        (by simpa only [map_add] using (hl f).add (hl g))
      map_smul' := fun c f => tendsto_nhds_unique (hl (c • f))
        (by simpa only [map_smul, RingHom.id_apply] using (hl f).const_smul c) }
  have hL : LocalBound L := by
    intro W
    let M := ⨆ i, (ν i).variation (closure W.val)
    refine ⟨M.toReal, ENNReal.toReal_nonneg, ?_⟩
    intro f hf r hr h
    apply le_of_tendsto (hl f).abs
    refine Eventually.of_forall fun i => (hest i f r hr h).trans ?_
    apply mul_le_mul_of_nonneg_right _ hr
    apply ENNReal.toReal_mono (hb _ W.property.2).ne
    exact (measure_mono (hf.trans subset_closure)).trans (le_iSup (fun j =>
      (ν j).variation (closure W.val)) i)
  obtain ⟨μ,hμ,hm⟩ := realize ho L hL
  refine ⟨μ,?_,?_⟩
  · intro X W hX
    exact (tendsto_nhds_unique (ht X) (hl (asTest X))).trans
      (hμ W (asTest X) ((tsupport_comp_subset_preimage X.val continuous_subtype_val).trans hX)).symm
  · intro O hO
    rw [hm O hO]
    refine iSup_le fun f => iSup_le fun hf => iSup_le fun h => ?_
    apply (ENNReal.tendsto_ofReal (hl f)).liminf_eq.ge.trans
    refine liminf_le_liminf ?_
    refine Eventually.of_forall fun i => ?_
    have b := (le_abs_self _).trans (hest i f 1 zero_le_one h)
    rw [mul_one] at b
    exact (ENNReal.ofReal_le_ofReal b).trans
      (ENNReal.ofReal_toReal_le.trans (measure_mono hf))

theorem weakCompactness : weakCompactnessSpec := by
  intro N m U _ hm ho v hb
  have := ho.locallyCompactSpace
  have : CompactSpace (G N m) := plane_compact N m
  have hb' (K : Set (GrassmannBundle U m)) (hK : IsCompact K) :
      (⨆ i, (v i).val K) < ∞ := by
    refine lt_of_le_of_lt (iSup_mono fun i => ?_) (hb _ (hK.image continuous_fst))
    rw [weight, Measure.map_apply measurable_fst (hK.image continuous_fst).measurableSet]
    exact measure_mono (subset_preimage_image _ _)
  obtain ⟨φ,ρ,hφ,hr,hv,_⟩ := positiveRadonCompactness (fun i => (v i).val)
    (fun i => (v i).property.2.2) hb'
  let V : Varifold U m := ⟨ρ,ho,hm,hr⟩
  have hw : WeaklyConverges atTop (v ∘ φ) V := hv
  exact ⟨φ,V,hφ,hw,(WeightPortmanteau.fixed _ V hw).2.1,firstVariation_limit hw⟩

end A056.Varifold
