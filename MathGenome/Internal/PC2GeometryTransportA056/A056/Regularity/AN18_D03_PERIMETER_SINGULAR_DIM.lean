import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_PERIMETER_SINGULAR_DIM
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_PERIMETER_SPLITTING
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmallMinimizingCones
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.UnitPlaneRegularPoint
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_MINIMIZER_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_STRATA
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.BVProduct
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_PERIMETER_SPLITTING
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SmallMinimizingCones
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.UnitPlaneRegularPoint
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal CompactlySupported

namespace A056.PerimeterSingularDim
open private mass_eq from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
variable {m : ℕ} {U s : Set (E (m+1))} {V : Varifold U m}

private lemma weight_eq {n : ℕ} {Ω t : Set (E n)} {μ ρ : Measure Ω}
    (ho : IsOpen Ω) (hμ : IsPerimeterMeasure t μ) (hρ : IsPerimeterMeasure t ρ) :
    μ = ρ := by
  obtain ⟨D, hd, rfl⟩ := hμ
  obtain ⟨F, hf, rfl⟩ := hρ
  rw [Reduced.gradientUnique ho hd hf]

private lemma mass_ne (hv : V.IsUnitBoundary s) (hne : V.val ≠ 0) :
    V.weight ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,he⟩ := hv
  intro h
  exact hne (by rw [he,h,Measure.map_zero])

private lemma per_ne {t : Set (E (m+1))}
    {B : Varifold (univ : Set (E (m+1))) m} (hb : B.IsUnitBoundary t)
    (hne : B.val ≠ 0) : perimeter t univ ≠ 0 := by
  rw [mass_eq hb isOpen_univ (subset_univ _), preimage_univ]
  exact mt Measure.measure_univ_eq_zero.mp (mass_ne hb hne)

variable {C : Varifold (univ : Set (E (m+1))) m}

/-- Identify both the weight and tangent projection of the original boundary.
The constant half-space polar and the given polar have the same reduced normal. -/
private lemma halfPlane (hc : C.IsUnitBoundary s) (hne : C.val ≠ 0)
    (e : E (m+1)) (he : ‖e‖ = 1)
    (ha : characteristic s =ᵐ[volume] characteristic {x | ⟪x,e⟫ < 0}) :
    ∃ P : G (m+1) m, C.val.map (Prod.map Subtype.val id) =
      ((H m).restrict (planeSubspace P : Set (E (m+1)))).map (fun y => (y,P)) := by
  have hn := mass_ne hc hne
  obtain ⟨_,ν,T,hp,ht,hT,hv⟩ := hc
  obtain ⟨_,μ,hμ,_,hconst⟩ := PerimeterScaling.halfSpace e he
  have hp' : IsOutwardPolar s μ (fun _ => e) := by
    obtain ⟨hm,hu,D,hD,hd,hpD⟩ := hconst
    refine ⟨hm,hu,D,⟨hp.2.2.choose_spec.1.1,?_⟩,hd,hpD⟩
    intro X hX W hw
    rw [hD.2 X hX W hw]
    unfold distributionalGradient
    rw [setIntegral_univ,setIntegral_univ]
    congr 1
    apply integral_congr_ae
    filter_upwards [ha] with x hx using congrArg (· * divergence X x) hx.symm
  have eq : μ = C.weight := weight_eq isOpen_univ (t := s)
    ⟨_,hp'.2.2.choose_spec.1,hp'.2.2.choose_spec.2.1⟩
    ⟨_,hp.2.2.choose_spec.1,hp.2.2.choose_spec.2.1⟩
  subst μ
  obtain ⟨_,_,_,_,_,h1⟩ := PerimeterTransport.boundaryPresentation deGiorgi isOpen_univ rfl hp
  obtain ⟨_,_,_,_,_,h2⟩ := PerimeterTransport.boundaryPresentation deGiorgi isOpen_univ rfl hp'
  have hr := (Reduced.independence isOpen_univ hp _ hp').2
  have hproj : ∀ᵐ x ∂C.weight, ∀ v, (T x).val v = v - ⟪e,v⟫ • e := by
    filter_upwards [hT,h1,h2] with x hx hx₁ hx₂ v
    rw [hx, hx₁.2.1, hr, ← hx₂.2.1]
  have : NeZero C.weight := ⟨hn⟩
  obtain ⟨x,hx⟩ := hproj.exists
  let P := T x
  have hplane : (planeSubspace P : Set (E (m+1))) = {z | ⟪z,e⟫ = 0} := by
    ext z
    change (∃ y, (T x).val y = z) ↔ ⟪z,e⟫ = 0
    constructor
    · rintro ⟨y,rfl⟩
      rw [hx,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,
        real_inner_comm e y]
      ring
    · intro hz
      exact ⟨z, by rw [hx,real_inner_comm z e,hz,zero_smul,sub_zero]⟩
  have val : C.val = C.weight.map (fun y => (y,P)) := by
    rw [hv]
    apply Measure.map_congr
    filter_upwards [hproj] with y hy
    exact Prod.ext rfl (Subtype.ext (ContinuousLinearMap.ext fun v => (hy v).trans (hx v).symm))
  simp only [Nat.add_sub_cancel] at hμ
  refine ⟨P,?_⟩
  rw [hplane,← hμ,val,Measure.map_map (measurable_subtype_coe.prodMap measurable_id)
    (show Measurable (fun y : ↥(univ : Set (E (m+1))) => (y,P)) by fun_prop),
    Measure.map_map (show Measurable (fun y : E (m+1) => (y,P)) by fun_prop)
    measurable_subtype_coe]
  rfl

open BVProduct in
private lemma splitPlane (split : PerimeterSplittingSpec.split)
    (small : smallMinimizingConesSpec) (hm : 1 ≤ m)
    (hs : GloballyMinimizesPerimeter s) (hs' : IsSetCone s)
    (hc : C.IsUnitBoundary s) (hne : C.val ≠ 0) (hcone : C.IsCone)
    (hd : m - 7 < Module.finrank ℝ (Submodule.span ℝ C.spine)) :
    ∃ P : G (m+1) m, C.val.map (Prod.map Subtype.val id) =
      ((H m).restrict (planeSubspace P : Set (E (m+1)))).map (fun y => (y,P)) := by
  obtain ⟨hθ,L,hL,_,hle⟩ := Varifold.translation_spine C hm hne
    (PerimeterStationarity.stationary hs hc) (PerimeterTransport.structureLaw hc).1 hcone
  rw [← hL,Submodule.span_eq] at hd
  let k := m - Module.finrank ℝ L
  have dim : Module.finrank ℝ ↥Lᗮ = k+1 := by
    have h := L.finrank_add_finrank_orthogonal
    rw [show Module.finrank ℝ (E (m+1)) = m+1 by simp [E]] at h
    omega
  let J : E (k+1) ≃ₗᵢ[ℝ] ↥Lᗮ :=
    ((stdOrthonormalBasis ℝ ↥Lᗮ).reindex (finCongr dim)).repr.symm
  have inv : ∀ v ∈ L, C.TranslationInvariant v := by
    intro v hv
    have h : v ∈ C.spine := hL ▸ (show v ∈ (L : Set _) from hv)
    exact (hθ v).2.2.2.mp h.2.2
  obtain ⟨t,ht,ha,htc,μ,ν,hprod⟩ := split hm hs C hc hcone L J inv
  obtain ⟨hp,hq,_,_⟩ := hprod
  -- A null section would give a null product perimeter by the product polar identity.
  have hμ : μ ≠ 0 := by
    intro hz
    have hw := weight_eq isOpen_univ (PerimeterTransport.structureLaw hc).2.1
      (show IsPerimeterMeasure s ((volume.prod μ).map (liftPoint L J)) from
        ⟨_,hq.2.2.choose_spec.1,hq.2.2.choose_spec.2.1⟩)
    exact mass_ne hc hne (by rw [hw,hz,Measure.prod_zero,Measure.map_zero])
  have hper : perimeter t univ ≠ 0 := by
    obtain ⟨_,_,D,hD,rfl,_⟩ := hp
    have h := (bvVariation_theorem isOpen_univ hD.1).2.1 D hD |>.2.2 univ isOpen_univ
      (subset_univ _)
    rw [perimeter,h,preimage_univ]
    exact mt Measure.measure_univ_eq_zero.mp hμ
  -- Here k is the boundary dimension of the section and can be zero.
  obtain ⟨e,_,he,het,_⟩ := small (show k ≤ 6 by omega) ht (htc hs') hper
  refine halfPlane hc hne (J e).val ((J.norm_map e).trans he) (ha.trans ?_)
  have emb : MeasurableEmbedding (assemble L J) := (coords L J).measurableEmbedding
  rw [← (mp L J).map_eq]
  apply emb.ae_map_iff.mpr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae het] with p h
  change (p.2 ∈ t) = (⟪p.2,e⟫ < 0) at h
  have hi : ⟪assemble L J p,(J e).val⟫ = ⟪p.2,e⟫ := by
    rw [← pr_inner]
    change ⟪projection L J (assemble L J (p.1,p.2)),e⟫ = _
    rw [proj_add]
  simp only [Function.comp_apply,characteristic,show projection L J (assemble L J p) = p.2
    from proj_add L J p.1 p.2,indicator,mem_ofPred_eq,hi,h]

private lemma decreasing {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Antitone (r ∘ ψ) := by
  have h (i : ℕ) : ∃ j, i < j ∧ r j < r i :=
    ((eventually_gt_atTop i).and (ht.eventually (gt_mem_nhds (hr i)))).exists
  choose f hf hg using h
  let ψ : ℕ → ℕ := Nat.rec 0 (fun _ j => f j)
  exact ⟨ψ,strictMono_nat_of_lt_succ (fun i => hf (ψ i)),
    (strictAnti_nat_of_succ_lt (f := r ∘ ψ) (fun i => hg (ψ i))).antitone⟩

/-- Extract inside the radii defining C. Uniqueness on compact bundle tests
identifies the minimizing blow-up with that particular tangent. -/
private lemma tangentBoundary (hm : 1 ≤ m) (hs : MinimizesPerimeter U s)
    (hv : V.IsUnitBoundary s) (x : U) (hx : x ∈ V.M)
    {r : ℕ → ℝ} {hr : ∀ i, 0 < r i} (ht : Tendsto r atTop (𝓝 0))
    (hl : V.RescalesTo x.val r hr C) :
    ∃ F, GloballyMinimizesPerimeter F ∧ IsSetCone F ∧ C.IsUnitBoundary F ∧ C.val ≠ 0 := by
  obtain ⟨ψ,hψ,ha⟩ := decreasing hr ht
  obtain ⟨φ,F,B,hφ,hF,hcone,hB,hne,_,_,hlim⟩ := minimizerBlowup hm hs V hv x hx
    (r ∘ ψ) (fun i => hr (ψ i)) ha (ht.comp hψ.tendsto_atTop)
  have eq : B = C := by
    have : LocallyCompactSpace (univ : Set (E (m+1))) := isOpen_univ.locallyCompactSpace
    have : CompactSpace (G (m+1) m) := plane_compact _ _
    have : B.val.Regular := B.property.2.2.2.2.1
    have : C.val.Regular := C.property.2.2.2.2.1
    apply Subtype.ext
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let e := Homeomorph.prodCongr (Homeomorph.Set.univ (E (m+1))) (Homeomorph.refl (G (m+1) m))
    let g : C_c(E (m+1) × G (m+1) m, ℝ) :=
      ⟨⟨f ∘ e.symm,f.continuous.comp e.symm.continuous⟩,f.hasCompactSupport.comp_homeomorph e.symm⟩
    apply tendsto_nhds_unique (hlim g)
    have H := (hl.2 f).comp (hψ.comp hφ).tendsto_atTop
    apply H.congr'
    filter_upwards with i
    simp only [Function.comp_apply,Varifold.ambientRescale]
    rw [integral_map (f := ⇑f) (by fun_prop) f.continuous.aestronglyMeasurable]
    rfl
  subst B
  exact ⟨F,hF,hcone,hB,hne⟩

private lemma smooth (small : smallMinimizingConesSpec)
    (split : PerimeterSplittingSpec.split) (regular : UnitPlaneRegularPointSpec.regular)
    (hm : 1 ≤ m) (hs : MinimizesPerimeter U s) (hv : V.IsUnitBoundary s)
    (x : U) (hx : x ∈ V.M) (hc : V.IsTangentCone x.val C)
    (hd : m ≤ 6 ∨ m - 7 < Module.finrank ℝ (Submodule.span ℝ C.spine)) :
    IsSmoothSupportPoint m V.weight x := by
  obtain ⟨⟨_,r,hr,ht,hl⟩,hcone⟩ := hc
  obtain ⟨F,hF,hfc,hb,hne⟩ := tangentBoundary hm hs hv x hx ht hl
  have hplane : ∃ P : G (m+1) m, C.val.map (Prod.map Subtype.val id) =
      ((H m).restrict (planeSubspace P : Set (E (m+1)))).map (fun y => (y,P)) := by
    rcases hd with h | h
    · obtain ⟨_,P,_,_,_,hp⟩ := small h hF hfc (per_ne hb hne)
      exact ⟨P,hp C hb⟩
    · exact splitPlane split small hm hF hfc hb hne hcone h
  obtain ⟨P,hP⟩ := hplane
  apply regular hm hs hv x hx P r hr ht
  rw [← hP]
  intro f
  let e := Homeomorph.prodCongr (Homeomorph.Set.univ (E (m+1))) (Homeomorph.refl (G (m+1) m))
  let g : C_c(GrassmannBundle (univ : Set (E (m+1))) m, ℝ) :=
    ⟨⟨f ∘ e,f.continuous.comp e.continuous⟩,f.hasCompactSupport.comp_homeomorph e⟩
  rw [integral_map (f := ⇑f) (measurable_subtype_coe.prodMap measurable_id).aemeasurable
    f.continuous.aestronglyMeasurable]
  apply (hl.2 g).congr'
  filter_upwards with i
  rw [Varifold.ambientRescale,integral_map (f := ⇑g) (by fun_prop) g.continuous.aestronglyMeasurable,
    integral_map (f := ⇑f) (measurable_subtype_coe.prodMap measurable_id).aemeasurable
      f.continuous.aestronglyMeasurable]
  rfl

/-- Theorem 9.11 conditional on small cone classification, splitting and
the regularity criterion for a single multiplicity-one tangent plane. -/
theorem bound_conditional (small : smallMinimizingConesSpec)
    (split : PerimeterSplittingSpec.split) (regular : UnitPlaneRegularPointSpec.regular) :
    PerimeterSingularDimSpec.statement := by
  intro m hm U s hs μ hμ
  obtain ⟨V,hv⟩ := PerimeterTransport.existence hs.1 hs.2.1 hs.2.2.1
  obtain ⟨hi,hweight,_⟩ := PerimeterTransport.structureLaw hv
  have h := weight_eq hs.1 hμ hweight
  subst μ
  have stat := PerimeterStationarity.stationary hs hv
  have hH : V.HasGeneralizedMeanCurvature (fun _ => 0) := by
    let lam : LocalVectorMeasure U (E (m+1)) :=
      ⟨fun _ => 0, fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩
    refine ⟨locallyIntegrable_zero,lam,?_,?_⟩
    · intro X W _
      simp [stat X,lam]
    · intro W A _
      simp [lam]
  have loc : ∀ K : Set U, IsCompact K → MemLp (fun _ : U => (0 : E (m+1))) ∞
      (V.weight.restrict K) := fun _ _ => MemLp.zero'
  constructor
  · intro hlow x hx
    obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    obtain ⟨φ,C,hφ,hl,_,_,_,hc,_⟩ := (Varifold.tangentCone V hm hi _ hH ∞
      (ENNReal.natCast_lt_top m) loc x hx r hr ht).1
    exact smooth small split regular hm hs hv x hx
      (C := C) ⟨⟨x.property,r ∘ φ,fun i => hr (φ i),ht.comp hφ.tendsto_atTop,hl⟩,hc⟩ (.inl hlow)
  · intro _
    refine (dimH_mono ?_).trans ((Varifold.strata V hm hi _ hH ∞
      (ENNReal.natCast_lt_top m) loc).1 (m-7) (Nat.sub_le _ _))
    rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,fun C hc => le_of_not_gt fun hd => ?_⟩
    exact hn (smooth small split regular hm hs hv x hx hc (.inr hd))

end A056.PerimeterSingularDim

theorem _root_.«A056».«PerimeterSingularDim».«bound» : _root_.«A056».«PerimeterSingularDimSpec».«statement» :=
  @_root_.«A056».«PerimeterSingularDim».«bound_conditional» (@_root_.«A056».«smallMinimizingCones») (@_root_.«A056».«PerimeterSplitting».«split») (@_root_.«A056».«Varifold».«unitPlaneRegularPoint»)
