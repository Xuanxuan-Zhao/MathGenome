import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.CirclePeriod
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ImmersedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.IrrationalLine
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.OpenSubgroup

open scoped ContDiff Manifold Topology
open Set Function Filter

namespace GeoEleven.IrrationalLine

open _root_.Specs.GeoEleven.IrrationalLine
open scoped _root_.Specs.GeoEleven.IrrationalLine

noncomputable section

abbrev lineMap : lineMapType := lineMapValue

private theorem period_surjective : Surjective circleParameter := by
  intro z
  obtain ⟨t, ht⟩ := CirclePeriod.periodMapProperties.1 (Additive.ofMul z)
  exact ⟨t, congrArg Additive.toMul ht⟩

private theorem period_eq_one (t : ℝ) :
    circleParameter t = 1 ↔ ∃ n : ℤ, (n : ℝ) = t := by
  change t ∈ Specs.GeoEleven.CirclePeriod.periodMapValue.ker ↔ _
  rw [CirclePeriod.periodMapProperties.2.1, AddSubgroup.mem_zmultiples_iff]
  simp [zsmul_eq_mul]

private theorem period_add (s t : ℝ) :
    circleParameter (s + t) = circleParameter s * circleParameter t :=
  congrArg Additive.toMul (map_add Specs.GeoEleven.CirclePeriod.periodMapValue s t)

private theorem period_fiber (s t : ℝ) :
    circleParameter s = circleParameter t ↔ ∃ n : ℤ, s = t + (n : ℝ) := by
  have h : circleParameter (s - t) = 1 ↔ circleParameter s = circleParameter t := by
    rw [← mul_left_inj (circleParameter t), one_mul, ← period_add, sub_add_cancel]
  rw [← h, period_eq_one]
  exact exists_congr fun n => by rw [eq_sub_iff_add_eq, add_comm, eq_comm]

private theorem line_injective (α : ℝ) (hα : Irrational α) : Injective (lineMap α) := by
  apply (injective_iff_map_eq_one (lineMap α)).mpr
  intro t ht
  obtain ⟨n, hn⟩ := (period_eq_one t.toAdd).mp (congrArg Prod.fst ht)
  obtain ⟨m, hm⟩ := (period_eq_one (α * t.toAdd)).mp (congrArg Prod.snd ht)
  by_cases h : n = 0
  · change t.toAdd = (0 : ℝ)
    simpa [h] using hn.symm
  · exact (hα.ne_rational m n
      ((eq_div_iff (by exact_mod_cast h : (n : ℝ) ≠ 0)).mpr (by rw [hn, ← hm]))).elim

private theorem period_smooth :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ circleParameter :=
  CirclePeriod.periodMapProperties.2.2.1

private theorem period_derivative_bijective (t : ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParameter t) :=
  ((CirclePeriod.periodMapProperties.2.2.2 t).mfderivToContinuousLinearEquiv (by simp)).bijective

private theorem torus_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TorusModel) ∞ torusParameter := by
  rw [modelWithCornersSelf_prod (E := EuclideanSpace ℝ (Fin 1))]
  exact (period_smooth.comp contDiff_fst.contMDiff).prodMk
    (period_smooth.comp contDiff_snd.contMDiff)

private theorem torus_derivative_bijective (p : ℝ × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TorusModel) torusParameter p) := by
  rw [modelWithCornersSelf_prod (E := EuclideanSpace ℝ (Fin 1))]
  have h₁ := (period_smooth.mdifferentiableAt (x := p.1) (by simp)).hasMFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).hasMFDerivAt
  have h₂ := (period_smooth.mdifferentiableAt (x := p.2) (by simp)).hasMFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).hasMFDerivAt
  have hd := (h₁.prodMk h₂).mfderiv
  change Bijective (mfderiv _ _ (fun x : ℝ × ℝ =>
    ((circleParameter ∘ Prod.fst) x, (circleParameter ∘ Prod.snd) x)) p)
  rw [hd]
  exact (period_derivative_bijective p.1).prodMap (period_derivative_bijective p.2)

private def slopeMap (α : ℝ) : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod (α • ContinuousLinearMap.id ℝ ℝ)

private theorem line_smooth (α : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TorusModel) ∞ (lineMap α) := by
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TorusModel) ∞ (torusParameter ∘ slopeMap α)
  exact torus_smooth.comp (slopeMap α).contDiff.contMDiff

private theorem line_derivative (α : ℝ) (x : RealLine)
    (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TorusModel) (lineMap α) x v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TorusModel) torusParameter (slopeMap α x.toAdd)
        (slopeMap α v) := by
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TorusModel)
    (torusParameter ∘ slopeMap α) x.toAdd v = _
  rw [mfderiv_comp _ (torus_smooth.mdifferentiableAt (by simp))
    (slopeMap α).hasFDerivAt.hasMFDerivAt.mdifferentiableAt]
  rw [mfderiv_eq_fderiv, (slopeMap α).fderiv]
  rfl

theorem immersed : immersedType := by
  intro α hα
  refine ⟨inferInstanceAs (ConnectedSpace ℝ), ⟨⟨lineMap α, line_injective α hα,
    line_smooth α, ?_⟩, rfl⟩⟩
  intro x u v h
  rw [line_derivative, line_derivative] at h
  exact congrArg Prod.fst ((torus_derivative_bijective (slopeMap α x.toAdd)).1 h)

theorem angularTangent : angularTangentType :=
  torus_derivative_bijective 0

theorem tangentSlope : tangentSlopeType := by
  intro α
  let D := groupHomDifferential (E := ℝ) (F := TorusModel) (lineMap α)
  let P := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TorusModel) torusParameter (0 : ℝ × ℝ)
  let q : TangentSpace 𝓘(ℝ, ℝ × ℝ) (0 : ℝ × ℝ) := (1, α)
  let e : TangentSpace 𝓘(ℝ, ℝ) (1 : RealLine) :=
    (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : RealLine)).symm (1 : ℝ)
  let w₀ : TangentSpace 𝓘(ℝ, TorusModel) (1 : Torus) := P q
  change D.toLinearMap.range = Submodule.span ℝ {w₀}
  have hD : D e = w₀ := by
    rw [show D e = _ from groupHomDifferential_apply (lineMap α) e]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TorusModel) (lineMap α) (1 : RealLine) e = w₀
    rw [line_derivative]
    have hzero : slopeMap α ((1 : RealLine).toAdd) = 0 := map_zero _
    have hone : slopeMap α e = (1, α) := by
      change slopeMap α 1 = (1, α)
      simp [slopeMap]
    rw [hzero, hone]
  ext w
  rw [Submodule.mem_span_singleton, LinearMap.mem_range]
  change (∃ v : ℝ, D v = w) ↔ ∃ v : ℝ, v • w₀ = w
  refine exists_congr fun v => ?_
  have hv : D v = v • D e := by
    have hve : (v • e : TangentSpace 𝓘(ℝ, ℝ) (1 : RealLine)) = v := mul_one v
    exact (congrArg D hve.symm).trans (map_smul D v e)
  have heq : D v = v • w₀ := hv.trans (congrArg (v • ·) hD)
  exact ⟨heq.symm.trans, heq.trans⟩

theorem vertical : verticalType := by
  intro α hα z
  obtain ⟨u, rfl⟩ := period_surjective z
  have hs : {w : Circle | (circleParameter u, w) ∈ range (lineMap α)} =
      range (fun n : ℤ => circleParameter (α * (u + (n : ℝ)))) := by
    ext w
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := (period_fiber t.toAdd u).mp (congrArg Prod.fst ht)
      refine ⟨n, ?_⟩
      change circleParameter (α * (u + (n : ℝ))) = w
      rw [← hn]
      exact congrArg Prod.snd ht
    · rintro ⟨n, rfl⟩
      exact ⟨Multiplicative.ofAdd (u + (n : ℝ)),
        Prod.ext ((period_fiber _ _).mpr ⟨n, rfl⟩) rfl⟩
  rw [hs]
  refine ⟨?_, countable_range _⟩
  have hd : DenseRange (· • α : ℤ → UnitAddCircle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hα)
  let e := CirclePeriod.quotientHomeomorph.trans (Homeomorph.mulLeft (circleParameter (α * u)))
  have hd' := e.surjective.denseRange.comp hd e.continuous
  have he : (fun n : ℤ => circleParameter (α * (u + (n : ℝ)))) =
      e ∘ (· • α : ℤ → UnitAddCircle) := by
    funext n
    change circleParameter (α * (u + (n : ℝ))) =
      circleParameter (α * u) * CirclePeriod.quotientHomeomorph (n • (α : UnitAddCircle))
    rw [← AddCircle.coe_zsmul, CirclePeriod.quotientHomeomorph_mk]
    change _ = circleParameter (α * u) * circleParameter (n • α)
    rw [mul_add, period_add, zsmul_eq_mul, mul_comm α (n : ℝ)]
  rw [he]
  exact hd'

private theorem circle_uncountable : ¬ (univ : Set Circle).Countable := by
  intro hc
  have hi : InjOn circleParameter (Ioo (0 : ℝ) 1) := by
    intro s hs t ht h
    obtain ⟨n, hn⟩ := (period_fiber s t).mp h
    have hlo : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
    have hhi : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
    have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
    have hhi' : n < (1 : ℤ) := by exact_mod_cast hhi
    have hn0 : n = 0 := by omega
    simpa [hn0] using hn
  have hr : (Ioo (0 : ℝ) 1).Countable :=
    (show MapsTo circleParameter (Ioo (0 : ℝ) 1) univ from fun _ _ => mem_univ _).countable_of_injOn hi hc
  exact (not_le_of_gt zero_lt_one) (Cardinal.Real.Ioo_countable_iff.mp hr)

theorem denseProper : denseProperType := by
  intro α hα
  constructor
  · intro p
    let f : Circle → Torus := fun w => (p.1, w)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    have hp := (vertical α hα p.1).1 p.2
    exact closure_mono
      (show f '' {w : Circle | (p.1, w) ∈ range (lineMap α)} ⊆ range (lineMap α)
        from fun _ ⟨_, hw, he⟩ => he ▸ hw)
      (image_closure_subset_closure_image hf ⟨p.2, hp, Prod.eta _⟩)
  · intro h
    have hc := (vertical α hα 1).2
    rw [h] at hc
    exact circle_uncountable (by simpa using hc)

theorem notEmbedded : notEmbeddedType := by
  intro α hα he
  let f := lineMap α
  let H := f.range
  have h1 : (1 : Torus) ∈ H := H.one_mem
  have ho : IsOpen {t : RealLine | t.toAdd ∈ Ioo (-1 : ℝ) 1} :=
    (isOpen_Ioo : IsOpen (Ioo (-1 : ℝ) 1))
  obtain ⟨U, hU, hpre⟩ := he.isInducing.isOpen_iff.mp ho
  have hmem : (1 : Torus) ∈ U := by
    rw [← f.map_one]
    change (1 : RealLine) ∈ f ⁻¹' U
    rw [hpre]
    change (0 : ℝ) ∈ Ioo (-1 : ℝ) 1
    exact ⟨by norm_num, by norm_num⟩
  let K : Set RealLine := {t | t.toAdd ∈ Icc (-1 : ℝ) 1}
  have hK : IsCompact K := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))
  have hclosed : IsClosed (f '' K) := (hK.image he.continuous).isClosed
  have hlocal : IsLocallyClosedAt (H : Set Torus) 1 := by
    refine isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mpr
      ⟨f '' K, hclosed, ?_⟩
    filter_upwards [hU.mem_nhds hmem] with y hy
    apply propext
    change y ∈ range f ↔ y ∈ f '' K
    constructor
    · rintro ⟨t, rfl⟩
      have ht : t ∈ f ⁻¹' U := hy
      rw [hpre] at ht
      exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    · rintro ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
  have hH : IsClosed (range f) := H.isClosed_of_isLocallyClosedAt h1 hlocal
  obtain ⟨hd, hp⟩ := denseProper α hα
  exact hp (hH.closure_eq.symm.trans hd.closure_range)

end
end GeoEleven.IrrationalLine
