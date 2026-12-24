import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHaar
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTorsion
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ENNReal

namespace YeChenII

private theorem flatArea_isHaar (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier) :
    (flatArea Λ b hb).IsAddHaarMeasure := by
  unfold flatArea ClFlatSpec.flatArea
  infer_instance

theorem flatArea_eq_haar : ClHaarSpec.flatArea_eq_haar_type := by
  intro Λ b hb
  let : CompactSpace (FlatTorus Λ) := ⟨flatTorus_compact Λ⟩
  let := flatArea_isHaar Λ b hb
  let : IsProbabilityMeasure (flatArea Λ b hb) := ⟨flatArea_univ Λ b hb⟩
  refine ⟨⊤, rfl, ((Measure.addHaarMeasure_eq_iff ⊤ (flatArea Λ b hb)).2 ?_).symm⟩
  exact flatArea_univ Λ b hb

theorem flatArea_basis_independent : ClHaarSpec.flatArea_basis_independent_type := by
  intro Λ b c hb hc
  obtain ⟨K, hK, h⟩ := flatArea_eq_haar Λ b hb
  obtain ⟨L, hL, h'⟩ := flatArea_eq_haar Λ c hc
  rw [h, h', SetLike.coe_injective (hK.trans hL.symm)]

theorem flatAffine_measurePreserving : ClHaarSpec.flatAffine_measurePreserving_type := by
  intro Λ b hb m hm β
  let : CompactSpace (FlatTorus Λ) := ⟨flatTorus_compact Λ⟩
  let μ := flatArea Λ b hb
  let : μ.IsAddHaarMeasure := flatArea_isHaar Λ b hb
  let f := nsmulAddMonoidHom (α := FlatTorus Λ) m
  have hf : Function.Surjective f := by
    intro u
    obtain ⟨v, hv⟩ := flatAffine_surjective Λ m (by omega) 0 u
    refine ⟨v, ?_⟩
    change m • v = u
    change m • v + 0 = u at hv
    simpa only [add_zero] using hv
  have hp : MeasurePreserving f μ μ :=
    AddMonoidHom.measurePreserving (continuous_id.nsmul m) hf rfl
  exact (measurePreserving_add_right μ β).comp hp

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle (T := 1)⟩

private theorem torusVolume_eq_haar :
    (volume : Measure (UnitAddTorus (Fin 2))) = Measure.addHaarMeasure ⊤ := by
  let : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
    inferInstanceAs (AddCircle.haarAddCircle (T := 1)).IsAddHaarMeasure
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1)))
  apply ((Measure.addHaarMeasure_eq_iff ⊤ _).2 ?_).symm
  exact measure_univ

private theorem flatArea_box (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier) (U : Set (FlatTorus Λ))
    (hU : MeasurableSet U) (a : Fin 2 → ℝ) :
    flatArea Λ b hb U = (volume : Measure (Fin 2 → ℝ))
      ({x | ∀ i, x i ∈ Ioc (a i) (a i + 1)} ∩
        (flatProjection Λ ∘ b.equivFunL.symm) ⁻¹' U) := by
  classical
  let E := flatBasisEquiv Λ b hb
  have hB : Measurable (flatProjection Λ ∘ b.equivFunL.symm) :=
    ((flatProjection_covering Λ).continuous.comp b.equivFunL.symm.continuous).measurable
  have hq (x : Fin 2 → ℝ) : E.symm (fun i => (x i : UnitAddCircle)) =
      flatProjection Λ (b.equivFunL.symm x) := by
    apply E.injective
    rw [E.apply_symm_apply]
    funext i
    rw [flatBasisEquiv_projection]
    change (x i : UnitAddCircle) = (b.equivFunL (b.equivFunL.symm x) i : UnitAddCircle)
    rw [ContinuousLinearEquiv.apply_symm_apply]
  change Measure.map E.symm (Measure.addHaarMeasure ⊤) U = _
  have hE : Measurable E.symm := E.symm.continuous.measurable
  rw [← torusVolume_eq_haar, Measure.map_apply hE hU]
  have h := UnitAddTorus.lintegral_preimage
    ((E.symm ⁻¹' U).indicator 1) a
  rw [lintegral_indicator_one (hE hU)] at h
  rw [h]
  have hr (x : Fin 2 → ℝ) :
      (E.symm ⁻¹' U).indicator (1 : UnitAddTorus (Fin 2) → ℝ≥0∞)
        (fun i => (x i : UnitAddCircle)) =
      ((flatProjection Λ ∘ b.equivFunL.symm) ⁻¹' U).indicator 1 x := by
    rw [Set.indicator, Set.indicator]
    change (if E.symm (fun i => (x i : UnitAddCircle)) ∈ U then 1 else 0) =
      (if flatProjection Λ (b.equivFunL.symm x) ∈ U then 1 else 0)
    rw [hq]
  simp_rw [hr]
  rw [lintegral_indicator_one (hB hU), Measure.restrict_apply (hB hU), inter_comm]

private theorem flatCoordinates_null_iff (b : Module.Basis (Fin 2) ℝ ℂ)
    (A : Set ℂ) (hA : MeasurableSet A) :
    (volume : Measure (Fin 2 → ℝ)) (b.equivFunL.symm ⁻¹' A) = 0 ↔ volume A = 0 := by
  let L := Complex.basisOneI.equivFun.trans b.equivFun.symm
  have hdet : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) ≠ 0 := L.isUnit_det'.ne_zero
  have hmeas : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have hmap : Measure.map b.equivFunL.symm volume =
      ENNReal.ofReal |(LinearMap.det (L : ℂ →ₗ[ℝ] ℂ))⁻¹| • (volume : Measure ℂ) := by
    have hcomp : (b.equivFunL.symm : (Fin 2 → ℝ) → ℂ) =
        L ∘ Complex.measurableEquivPi.symm := by
      funext x
      change b.equivFun.symm x =
        b.equivFun.symm (Complex.basisOneI.equivFun (Complex.basisOneI.equivFun.symm x))
      rw [LinearEquiv.apply_symm_apply]
    rw [hcomp]
    rw [← Measure.map_map hmeas Complex.measurableEquivPi.symm.measurable,
      Complex.volume_preserving_equiv_pi.symm.map_eq]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hc : ENNReal.ofReal |(LinearMap.det (L : ℂ →ₗ[ℝ] ℂ))⁻¹| ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet)))
  rw [← Measure.map_apply b.equivFunL.symm.continuous.measurable hA, hmap,
    Measure.smul_apply, smul_eq_mul, mul_eq_zero]
  exact or_iff_right hc

private theorem flatArea_projection_null_iff (Λ : FullLattice)
    (b : Module.Basis (Fin 2) ℝ ℂ) (hb : Submodule.span ℤ (Set.range b) = Λ.carrier)
    (U : Set (FlatTorus Λ)) (hU : MeasurableSet U) :
    flatArea Λ b hb U = 0 ↔ (volume : Measure ℂ) (flatProjection Λ ⁻¹' U) = 0 := by
  rw [← flatCoordinates_null_iff b _ ((flatProjection_covering Λ).continuous.measurable hU)]
  let V := (flatProjection Λ ∘ b.equivFunL.symm) ⁻¹' U
  change flatArea Λ b hb U = 0 ↔ (volume : Measure (Fin 2 → ℝ)) V = 0
  constructor
  · intro h
    let box (k : Fin 2 → ℤ) : Set (Fin 2 → ℝ) :=
      {x | ∀ i, x i ∈ Ioc ((k i : ℝ) - 1) ((k i : ℝ) - 1 + 1)} ∩ V
    have hcover : V ⊆ ⋃ k, box k := by
      intro x hx
      refine mem_iUnion.mpr ⟨fun i => ⌈x i⌉, ?_, hx⟩
      intro i
      simp only [mem_Ioc, sub_add_cancel]
      exact ⟨sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _), Int.le_ceil _⟩
    apply measure_mono_null hcover
    exact measure_iUnion_null fun k => (flatArea_box Λ b hb U hU _).symm.trans h
  · intro h
    rw [flatArea_box Λ b hb U hU 0]
    exact measure_mono_null inter_subset_right h

theorem flatArea_chart_null_iff : ClHaarSpec.flatArea_chart_null_iff_type := by
  intro Λ b hb e he U hU hsub
  rw [flatArea_projection_null_iff Λ b hb U hU]
  have hproj (u : FlatTorus Λ) (hu : u ∈ U) : flatProjection Λ (e u) = u :=
    (he (e.map_source (hsub hu))).symm.trans (e.left_inv (hsub hu))
  constructor
  · intro h
    apply measure_mono_null _ h
    rintro _ ⟨u, hu, rfl⟩
    change flatProjection Λ (e u) ∈ U
    rwa [hproj u hu]
  · intro h
    let : Countable Λ.carrier := countable_of_Lindelof_of_discrete
    let A := e '' U
    have hcover : flatProjection Λ ⁻¹' U ⊆
        ⋃ v : Λ.carrier, (fun z : ℂ => (v : ℂ) + z) ⁻¹' A := by
      intro x hx
      let u := flatProjection Λ x
      have hu : u ∈ U := hx
      have hl : e u - x ∈ Λ.carrier := QuotientAddGroup.eq_iff_sub_mem.mp (hproj u hu)
      refine mem_iUnion.mpr ⟨⟨e u - x, hl⟩, ?_⟩
      change e u - x + x ∈ A
      rw [sub_add_cancel]
      exact mem_image_of_mem e hu
    apply measure_mono_null hcover
    exact measure_iUnion_null fun v => (measure_preimage_add (G := ℂ)
      (μ := volume) (v : ℂ) A).trans h

end YeChenII
