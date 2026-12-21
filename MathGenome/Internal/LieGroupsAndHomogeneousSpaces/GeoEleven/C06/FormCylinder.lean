import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.FormCylinder
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.FormIntegrals
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ExteriorDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GeoEleven.Forms

open Specs.GeoEleven.FormCylinder
open Specs.GeoEleven.FormIntegrals (FormTime)

noncomputable section

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

abbrev timeContraction := @timeContractionValue
abbrev homotopyOperator := @homotopyOperatorValue
abbrev homotopyOperatorZero := @homotopyOperatorZeroValue

section CoordinateCalculation

variable {X E V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℕ}

private abbrev spatialInclusion : E →L[ℝ] X × E := ContinuousLinearMap.inr ℝ X E

private def contractSpatialCLM (a : X) :
    ((X × E) [⋀^Fin (q + 1)]→L[ℝ] V) →L[ℝ] (E [⋀^Fin q]→L[ℝ] V) :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM spatialInclusion) ∘L
    (ContinuousLinearMap.apply ℝ ((X × E) [⋀^Fin q]→L[ℝ] V) (a, 0)) ∘L
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap

private theorem contractSpatialCLM_apply (a : X)
    (b : (X × E) [⋀^Fin (q + 1)]→L[ℝ] V) (v : Fin q → E) :
    contractSpatialCLM a b v = b (Fin.cons (a, 0) (fun i => (0, v i))) := rfl

private theorem fderiv_spatial {b : X × E → V} (p : X × E)
    (hb : DifferentiableAt ℝ b p) (v : E) :
    fderiv ℝ (fun z : E => b (p.1, z)) p.2 v = fderiv ℝ b p (0, v) := by
  have hi : HasFDerivAt (fun z : E => (p.1, z)) (spatialInclusion (X := X)) p.2 := by
    exact hasFDerivAt_prodMk_right p.1 p.2
  exact congrArg (fun f : E →L[ℝ] V => f v) (hb.hasFDerivAt.comp p.2 hi).fderiv

/-- The terms indexed by spatial slots have opposite signs in the two exterior
derivatives. The remaining term differentiates the spatial coefficients in time. -/
private theorem exteriorDerivative_spatialContraction
    {b : X × E → (X × E) [⋀^Fin (q + 1)]→L[ℝ] V} {p : X × E}
    (hb : DifferentiableAt ℝ b p) (a : X) (v : Fin (q + 1) → E) :
    extDeriv (fun z : E => contractSpatialCLM a (b (p.1, z))) p.2 v +
      contractSpatialCLM a (extDeriv b p) v =
      fderiv ℝ (fun w => b w (fun i => (0, v i))) p (a, 0) := by
  have hs : DifferentiableAt ℝ (fun z : E => contractSpatialCLM a (b (p.1, z))) p.2 :=
    show DifferentiableAt ℝ ((contractSpatialCLM a) ∘ b ∘ fun z => (p.1, z)) p.2 from
      (contractSpatialCLM a).differentiableAt.comp p.2
        (hb.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt)
  rw [extDeriv_apply hs, contractSpatialCLM_apply, extDeriv_apply hb]
  conv_lhs =>
    congr
    · skip
    · rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero,
    Fin.val_succ, Fin.cons_succ, pow_succ, mul_neg, mul_one, neg_smul]
  have he (i : Fin (q + 1)) :
      fderiv ℝ (fun z : E => contractSpatialCLM a (b (p.1, z)) (i.removeNth v)) p.2 (v i) =
        fderiv ℝ (fun w => b w (i.succ.removeNth (α := fun _ => X × E) (Fin.cons (a, 0) (fun j => (0, v j)))))
          p (0, v i) := by
    simp only [contractSpatialCLM_apply]
    rw [show i.succ.removeNth (α := fun _ => X × E) (Fin.cons (a, 0) (fun j => (0, v j))) =
        Fin.cons (a, 0) (fun j => (0, (i.removeNth v) j)) from
      Fin.cons_comp_succ_succAbove _ _ _]
    exact fderiv_spatial p (hb.continuousAlternatingMap_apply_const _) (v i)
  simp only [he, Finset.sum_neg_distrib]
  abel

private theorem exteriorDerivative_spatialContraction_zero
    {b : X × E → (X × E) [⋀^Fin 0]→L[ℝ] V} {p : X × E}
    (hb : DifferentiableAt ℝ b p) (a : X) :
    contractSpatialCLM a (extDeriv b p) Fin.elim0 =
      fderiv ℝ (fun w => b w Fin.elim0) p (a, 0) := by
  rw [contractSpatialCLM_apply, extDeriv_apply hb, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
  apply congrArg (fun f : X × E → V => fderiv ℝ f p (a, 0))
  funext w
  exact congrArg (b w) (Subsingleton.elim _ _)

end CoordinateCalculation

private abbrev timeModel := (𝓡∂ 1)
private abbrev TimeVector := EuclideanSpace ℝ (Fin 1)

private def timeAxis : TimeVector := WithLp.toLp 2 (fun _ => 1)

private def timeCoordinate (r : FormTime) (u : ℝ) : TimeVector :=
  if (r : ℝ) < 1 then u • timeAxis else (1 - u) • timeAxis

private def timeVelocity (r : FormTime) : TimeVector :=
  if (r : ℝ) < 1 then timeAxis else -timeAxis

private theorem timeCoordinate_eq (r t : FormTime) :
    extChartAt timeModel r t = timeCoordinate r t := by
  unfold timeCoordinate
  by_cases h : (r : ℝ) < 1
  · simp only [h, ite_true, extChartAt, Icc_chartedSpaceChartAt_of_le_top h]
    apply PiLp.ext
    intro i
    change (t : ℝ) - 0 = (t : ℝ) * 1
    ring
  · simp only [h, ite_false, extChartAt, Icc_chartedSpaceChartAt_of_top_le (le_of_not_gt h)]
    apply PiLp.ext
    intro i
    change 1 - (t : ℝ) = (1 - (t : ℝ)) * 1
    ring

private theorem hasDerivAt_timeCoordinate (r : FormTime) (u : ℝ) :
    HasDerivAt (timeCoordinate r) (timeVelocity r) u := by
  by_cases h : (r : ℝ) < 1
  · have he : timeCoordinate r = fun s => s • timeAxis :=
      funext fun s => by simp [timeCoordinate, h]
    rw [he]
    simp only [timeVelocity, h, ite_true]
    simpa using (hasDerivAt_id' (x := u)).smul_const timeAxis
  · have he : timeCoordinate r = fun s => (1 - s) • timeAxis :=
      funext fun s => by simp [timeCoordinate, h]
    rw [he]
    simp only [timeVelocity, h, ite_false]
    simpa using ((hasDerivAt_id' (x := u)).const_sub 1).smul_const timeAxis

private theorem contDiff_timeCoordinate (r : FormTime) : ContDiff ℝ ∞ (timeCoordinate r) := by
  unfold timeCoordinate
  split <;> fun_prop

private theorem mfderiv_timeChart_one (r t : FormTime) :
    mvfderiv timeModel (extChartAt timeModel r) t 1 = timeVelocity r := by
  have h : (extChartAt timeModel r : FormTime → TimeVector) =
      timeCoordinate r ∘ (Subtype.val : FormTime → ℝ) := funext (timeCoordinate_eq r)
  rw [h, mvfderiv_comp_apply t (hasDerivAt_timeCoordinate r t).differentiableAt.mdifferentiableAt
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)),
    mfderiv_subtypeVal_Icc_one, mvfderiv_eq_fderiv]
  rw [(hasDerivAt_timeCoordinate r t).hasFDerivAt.fderiv]
  change (1 : ℝ) • timeVelocity r = timeVelocity r
  exact one_smul ℝ _

section ProductCharts

variable {X E H K P M : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace H P] [ChartedSpace K M]
  {D : ModelWithCorners ℝ X H} {I : ModelWithCorners ℝ E K}
  [IsManifold D ∞ P] [IsManifold I ∞ M]

private theorem mfderivWithin_productChart_symm (r : P) (x : M) {u : X} {z : E}
    (hu : u ∈ (extChartAt D r).target) (hz : z ∈ (extChartAt I x).target) :
    mfderivWithin 𝓘(ℝ, X × E) (D.prod I) (extChartAt (D.prod I) (r, x)).symm
      (range (D.prod I)) (u, z) =
    (mfderivWithin 𝓘(ℝ, X) D (extChartAt D r).symm (range D) u).prodMap
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) z) := by
  rw [extChartAt_prod, PartialEquiv.prod_coe_symm, ModelWithCorners.range_prod,
    modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact mfderivWithin_prodMap (p := (u, z)) (I := 𝓘(ℝ, X)) (I' := 𝓘(ℝ, E))
    (J := D) (J' := I) (mdifferentiableWithinAt_extChartAt_symm (I := D) hu)
    (mdifferentiableWithinAt_extChartAt_symm (I := I) hz)
    ((D.uniqueDiffOn _ (extChartAt_target_subset_range r hu)).uniqueMDiffWithinAt)
    ((I.uniqueDiffOn _ (extChartAt_target_subset_range x hz)).uniqueMDiffWithinAt)

private theorem coefficients_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : ℕ} (b : Form (M := P × M) (D.prod I) q V)
    (r t : P) (x : M) {z : E}
    (ht : t ∈ (extChartAt D r).source) (hz : z ∈ (extChartAt I x).target) :
    coefficients I (pullback I (D.prod I) (fun y : M => (t, y)) b) x z =
      (coefficients (D.prod I) b (r, x) (extChartAt D r t, z)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ X E) := by
  let c := extChartAt D r
  let d := extChartAt I x
  let C := extChartAt (D.prod I) (r, x)
  let u := c t
  have ht' := c.map_source ht
  apply ContinuousAlternatingMap.ext
  intro v
  change b (t, d.symm z) (fun i => mfderiv I (D.prod I) (fun y : M => (t, y)) (d.symm z)
      (mfderivWithin 𝓘(ℝ, E) I d.symm (range I) z (v i))) =
    b (C.symm (u, z)) (fun i => mfderivWithin 𝓘(ℝ, X × E) (D.prod I) C.symm
      (range (D.prod I)) (u, z) (0, v i))
  rw [show mfderivWithin 𝓘(ℝ, X × E) (D.prod I) C.symm (range (D.prod I)) (u, z) = _ from
    mfderivWithin_productChart_symm r x ht' hz]
  have hC : C.symm (u, z) = (t, d.symm z) := by
    change (extChartAt (D.prod I) (r, x)).symm (c t, z) = _
    rw [extChartAt_prod, PartialEquiv.prod_coe_symm]
    exact Prod.ext (c.left_inv ht) rfl
  rw [hC, mfderiv_prod_right]
  congr 1
  funext i
  change (0, _) = ((mfderivWithin 𝓘(ℝ, X) D c.symm (range D) u) 0, _)
  rw [map_zero]
  rfl

end ProductCharts

section SliceCoordinates

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {q : ℕ}

set_option backward.isDefEq.respectTransparency false in
private theorem coefficients_timeContraction
    (b : Form (M := FormTime × M) (timeModel.prod I) (q + 1) V)
    (r t : FormTime) (x : M) {z : E}
    (ht : t ∈ (extChartAt timeModel r).source) (hz : z ∈ (extChartAt I x).target) :
    coefficients I (timeContraction I b t) x z =
      contractSpatialCLM (timeVelocity r)
        (coefficients (timeModel.prod I) b (r, x) (timeCoordinate r t, z)) := by
  have ht' := (extChartAt timeModel r).map_source ht
  rw [← timeCoordinate_eq]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [contractSpatialCLM_apply]
  let c := extChartAt timeModel r
  let d := extChartAt I x
  let C := extChartAt (timeModel.prod I) (r, x)
  let u := c t
  change timeContraction I b t (d.symm z) (fun i =>
      mfderivWithin 𝓘(ℝ, E) I d.symm (range I) z (v i)) =
    b (C.symm (u, z)) (fun i => mfderivWithin 𝓘(ℝ, TimeVector × E)
      (timeModel.prod I) C.symm (range (timeModel.prod I)) (u, z)
      (Fin.cons (α := fun _ => TimeVector × E) (timeVelocity r, 0) (fun j => (0, v j)) i))
  rw [show mfderivWithin 𝓘(ℝ, TimeVector × E) (timeModel.prod I) C.symm
      (range (timeModel.prod I)) (u, z) = _ from
    mfderivWithin_productChart_symm r x ht' hz]
  have hC : C.symm (u, z) = (t, d.symm z) := by
    change (extChartAt (timeModel.prod I) (r, x)).symm (c t, z) = _
    rw [extChartAt_prod, PartialEquiv.prod_coe_symm]
    exact Prod.ext (c.left_inv ht) rfl
  rw [hC]
  simp only [timeContraction, timeContractionValue, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, mfderiv_prod_left, mfderiv_prod_right]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Matrix.cons_val_zero, Fin.cons_zero]
    change ((1 : TangentSpace timeModel t), (0 : TangentSpace I (d.symm z))) = ((mfderivWithin 𝓘(ℝ, TimeVector) timeModel c.symm (range timeModel) u)
      (timeVelocity r), (mfderivWithin 𝓘(ℝ, E) I d.symm (range I) z) 0)
    rw [map_zero, ← mfderiv_timeChart_one r t]
    exact Prod.ext (DFunLike.congr_fun
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' ht) 1).symm rfl
  · simp only [Matrix.cons_val_succ, Fin.cons_succ]
    change (0, _) = ((mfderivWithin 𝓘(ℝ, TimeVector) timeModel c.symm (range timeModel) u) 0, _)
    rw [map_zero]
    rfl

end SliceCoordinates

section AmbientAtlases

variable {X E H K P M : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace H P] [ChartedSpace K M]
  {D : ModelWithCorners ℝ X H} {I : ModelWithCorners ℝ E K}

private theorem hasAmbientSmoothAtlas_prod (hD : HasAmbientSmoothAtlas D P)
    (hI : HasAmbientSmoothAtlas I M) : HasAmbientSmoothAtlas (D.prod I) (P × M) := by
  rintro _ _ ⟨e, he, f, hf, rfl⟩ ⟨e', he', f', hf', rfl⟩ ⟨u, z⟩ huz
  rw [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans,
    ModelWithCorners.range_prod] at huz ⊢
  have hu : u ∈ D.symm ⁻¹' (e.symm ≫ₕ e').source ∩ range D := ⟨huz.1.1, huz.2.1⟩
  have hz : z ∈ I.symm ⁻¹' (f.symm ≫ₕ f').source ∩ range I := ⟨huz.1.2, huz.2.2⟩
  obtain ⟨U, g, hU, huU, hg, heqg, hgu⟩ := hD e e' he he' u hu
  obtain ⟨W, k, hW, hzW, hk, heqk, hkz⟩ := hI f f' hf hf' z hz
  refine ⟨U ×ˢ W, Prod.map g k, hU.prod hW, ⟨huU, hzW⟩, hg.prodMap hk, ?_, ?_⟩
  · intro w hw
    exact Prod.ext (heqg ⟨⟨hw.1.1.1, hw.1.2.1⟩, hw.2.1⟩)
      (heqk ⟨⟨hw.1.1.2, hw.1.2.2⟩, hw.2.2⟩)
  · exact Prod.ext hgu hkz

end AmbientAtlases

private theorem timeAtlasTransition_eq {e d : OpenPartialHomeomorph FormTime (EuclideanHalfSpace 1)}
    {z : TimeVector} (hz : z ∈ timeModel.symm ⁻¹' (e.symm ≫ₕ d).source ∩ range timeModel) :
    z = (e.extend timeModel) (e.symm (timeModel.symm z)) := by
  have he : z ∈ (e.extend timeModel).target := by
    rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hz.1.1, hz.2⟩
  exact ((e.extend timeModel).right_inv he).symm

private theorem hasAmbientSmoothAtlas_time : HasAmbientSmoothAtlas timeModel FormTime := by
  intro e d he hd z hz
  change e ∈ ({IccLeftChart 0 1, IccRightChart 0 1} :
    Set (OpenPartialHomeomorph FormTime (EuclideanHalfSpace 1))) at he
  change d ∈ ({IccLeftChart 0 1, IccRightChart 0 1} :
    Set (OpenPartialHomeomorph FormTime (EuclideanHalfSpace 1))) at hd
  by_cases h : e = d
  · subst d
    have heq : ∀ w ∈ timeModel.symm ⁻¹' (e.symm ≫ₕ e).source ∩ range timeModel,
        w = (timeModel ∘ (e.symm ≫ₕ e) ∘ timeModel.symm) w :=
      fun w hw => timeAtlasTransition_eq hw
    exact ⟨univ, id, isOpen_univ, mem_univ _, contDiff_id.contDiffOn,
      fun w hw => heq w hw.1, heq z hz⟩
  · have heq : ∀ w ∈ timeModel.symm ⁻¹' (e.symm ≫ₕ d).source ∩ range timeModel,
        timeAxis - w = (timeModel ∘ (e.symm ≫ₕ d) ∘ timeModel.symm) w := by
      intro w hw
      have hw' := timeAtlasTransition_eq hw
      rcases he with (rfl | rfl) <;> rcases hd with (rfl | rfl)
      · exact (h rfl).elim
      · conv_lhs => rw [hw']
        apply PiLp.ext
        intro i
        change 1 - (((IccLeftChart 0 1).symm (timeModel.symm w) : ℝ) - 0) =
          1 - ((IccLeftChart 0 1).symm (timeModel.symm w) : ℝ)
        ring
      · conv_lhs => rw [hw']
        apply PiLp.ext
        intro i
        change 1 - (1 - ((IccRightChart 0 1).symm (timeModel.symm w) : ℝ)) =
          ((IccRightChart 0 1).symm (timeModel.symm w) : ℝ) - 0
        ring
      · exact (h rfl).elim
    refine ⟨univ, (fun w => timeAxis - w), isOpen_univ, mem_univ _, ?_,
      fun w hw => heq w hw.1, heq z hz⟩
    exact (contDiff_const.sub contDiff_id).contDiffOn


section CylinderForms

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {q : ℕ}

private theorem partialSmooth_timeContraction
    {b : Form (M := FormTime × M) (timeModel.prod I) (q + 1) V}
    (hb : IsSmooth (timeModel.prod I) b) :
    HasPartialSmoothFormFamily I (timeContraction I b) := by
  intro x
  apply partialSmooth_of_jointExtensions (A := ℝ)
  intro t z hz
  let C := extChartAt (timeModel.prod I) (t, x)
  let j : ℝ × E → TimeVector × E := Prod.map (timeCoordinate t) id
  have hj : ContDiff ℝ ∞ j := (contDiff_timeCoordinate t).prodMap contDiff_id
  have hzC : j (t, z) ∈ C.target := by
    change (timeCoordinate t t, z) ∈ (extChartAt (timeModel.prod I) (t, x)).target
    rw [← timeCoordinate_eq, extChartAt_prod, PartialEquiv.prod_target]
    exact ⟨mem_extChartAt_target t, hz⟩
  obtain ⟨U, g, hU, hzU, hg, heq, _⟩ := hb (t, x) (j (t, z)) hzC
  let L := contractSpatialCLM (E := E) (V := V) (q := q) (timeVelocity t)
  refine ⟨(extChartAt timeModel t).source, Subtype.val, j ⁻¹' U, L ∘ g ∘ j,
    isOpen_extChartAt_source t, mem_extChartAt_source t, continuous_subtype_val.continuousOn,
    hU.preimage hj.continuous, hzU, ?_, ?_⟩
  · exact L.contDiff.comp_contDiffOn (hg.comp hj.contDiffOn (mapsTo_preimage _ _))
  · intro r hr y hy hry
    have hyC : j (r, y) ∈ C.target := by
      change (timeCoordinate t r, y) ∈ (extChartAt (timeModel.prod I) (t, x)).target
      rw [← timeCoordinate_eq, extChartAt_prod, PartialEquiv.prod_target]
      exact ⟨(extChartAt timeModel t).map_source hr, hy⟩
    change L (g (j (r, y))) = coefficients I (timeContraction I b r) x y
    rw [heq ⟨hyC, hry⟩]
    exact (coefficients_timeContraction b t r x hr hy).symm

private abbrev spatialSlice (b : Form (M := FormTime × M) (timeModel.prod I) q V)
    (t : FormTime) : Form (M := M) I q V :=
  pullback I (timeModel.prod I) (fun x : M => (t, x)) b

private theorem coefficients_center_evaluation (b : Form (M := M) I q V) (x : M)
    (v : Fin q → E) :
    coefficients I b x (extChartAt I x x) v = b x v := by
  let c := extChartAt I x
  change b (c.symm (c x))
    (fun i => mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (c x) (v i)) = b x v
  rw [c.left_inv (mem_extChartAt_source x), mfderivWithin_range_extChartAt_symm]
  rfl


private abbrev unitProjection := Set.projIcc (0 : ℝ) 1 zero_le_one

private theorem unitProjection_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    unitProjection u = ⟨u, hu⟩ := projIcc_of_mem _ hu

private theorem chart_target_pair (t : FormTime) (x : M) {w : TimeVector × E}
    (hw₁ : w.1 ∈ (extChartAt timeModel t).target) (hw₂ : w.2 ∈ (extChartAt I x).target) :
    w ∈ (extChartAt (timeModel.prod I) (t, x)).target := by
  rw [extChartAt_prod, PartialEquiv.prod_target]
  exact ⟨hw₁, hw₂⟩

private theorem chart_center_pair (t : FormTime) (x : M) :
    extChartAt (timeModel.prod I) (t, x) (t, x) =
      (timeCoordinate t t, extChartAt I x x) := by
  rw [extChartAt_prod, ← timeCoordinate_eq]
  rfl

private theorem chart_spatial_evaluation_eventuallyEq
    (b : Form (M := FormTime × M) (timeModel.prod I) q V)
    (t : FormTime) (x : M) (v : Fin q → E)
    {U : Set (TimeVector × E)} {g : TimeVector × E → (TimeVector × E) [⋀^Fin q]→L[ℝ] V}
    (hU : IsOpen U) (htU : (timeCoordinate t t, extChartAt I x x) ∈ U)
    (heq : EqOn g (coefficients (timeModel.prod I) b (t, x))
      ((extChartAt (timeModel.prod I) (t, x)).target ∩ U)) :
    (fun u : ℝ => g (timeCoordinate t u, extChartAt I x x) (fun j => (0, v j))) =ᶠ[
      𝓝[Icc (0 : ℝ) 1] (t : ℝ)] (fun u : ℝ => spatialSlice b (unitProjection u) x v) := by
  have hproj : unitProjection (t : ℝ) = t := unitProjection_of_mem t.property
  have hn : (extChartAt timeModel t).source ∈ 𝓝 (unitProjection (t : ℝ)) := by
    rw [hproj]
    exact extChartAt_source_mem_nhds t
  have hs : ∀ᶠ u in 𝓝 (t : ℝ), unitProjection u ∈ (extChartAt timeModel t).source :=
    continuous_projIcc.continuousAt.eventually_mem hn
  have hpath : Continuous (fun u : ℝ => (timeCoordinate t u, extChartAt I x x)) :=
    (contDiff_timeCoordinate t).continuous.prodMk continuous_const
  have hnear : ∀ᶠ u in 𝓝 (t : ℝ), (timeCoordinate t u, extChartAt I x x) ∈ U :=
    hpath.continuousAt.eventually_mem (hU.mem_nhds htU)
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, hnear.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u hu huU hum
  have he : timeCoordinate t u = extChartAt timeModel t (unitProjection u) := by
    rw [timeCoordinate_eq, unitProjection_of_mem hum]
  have htarget := chart_target_pair (I := I) t x
    (w := (extChartAt timeModel t (unitProjection u), extChartAt I x x))
    ((extChartAt timeModel t).map_source hu) (mem_extChartAt_target x)
  rw [← he] at htarget
  rw [heq ⟨htarget, huU⟩, he]
  rw [← coefficients_center_evaluation (spatialSlice b (unitProjection u)) x v,
    coefficients_slice b t (unitProjection u) x hu (mem_extChartAt_target x)]
  rfl

private theorem spatialSlice_hasDerivAt_of_extension
    (b : Form (M := FormTime × M) (timeModel.prod I) q V)
    (t : FormTime) (x : M) (v : Fin q → E)
    {U : Set (TimeVector × E)} {g : TimeVector × E → (TimeVector × E) [⋀^Fin q]→L[ℝ] V}
    (hU : IsOpen U) (htU : (timeCoordinate t t, extChartAt I x x) ∈ U)
    (hg : DifferentiableAt ℝ g (timeCoordinate t t, extChartAt I x x))
    (heq : EqOn g (coefficients (timeModel.prod I) b (t, x))
      ((extChartAt (timeModel.prod I) (t, x)).target ∩ U))
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => spatialSlice b (unitProjection u) x v)
      (fderiv ℝ (fun w => g w (fun i => (0, v i))) (timeCoordinate t t, extChartAt I x x)
        (timeVelocity t, 0)) t := by
  let z := extChartAt I x x
  have hpath : HasDerivAt (fun u : ℝ => (timeCoordinate t u, z)) (timeVelocity t, 0) t :=
    (hasDerivAt_timeCoordinate t t).prodMk (hasDerivAt_const (t : ℝ) z)
  have hev := (hg.continuousAlternatingMap_apply_const (fun i => (0, v i))).hasFDerivAt
  have hderiv := hev.comp_hasDerivAt (t : ℝ) hpath
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 (t : ℝ) :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have he := chart_spatial_evaluation_eventuallyEq b t x v hU htU heq
  rw [nhdsWithin_eq_nhds.2 hnhds] at he
  exact hderiv.congr_of_eventuallyEq he.symm

private theorem continuousOn_spatialSlice (b : Form (M := FormTime × M) (timeModel.prod I) q V)
    (hb : IsSmooth (timeModel.prod I) b) (x : M) (v : Fin q → E) :
    ContinuousOn (fun u : ℝ => spatialSlice b (unitProjection u) x v) (Icc 0 1) := by
  intro u hu
  let t : FormTime := ⟨u, hu⟩
  let p := (timeCoordinate t t, extChartAt I x x)
  have hp := mem_extChartAt_target (I := timeModel.prod I) (t, x)
  rw [chart_center_pair] at hp
  obtain ⟨U, g, hU, hpU, hg, heq, _⟩ := hb (t, x) p hp
  have hpath : Continuous (fun s : ℝ => (timeCoordinate t s, extChartAt I x x)) :=
    (contDiff_timeCoordinate t).continuous.prodMk continuous_const
  have he := chart_spatial_evaluation_eventuallyEq b t x v hU hpU heq
  let L := ContinuousAlternatingMap.apply ℝ (TimeVector × E) V (fun i : Fin q => (0, v i))
  have hg' : ContinuousAt g p := hg.continuousOn.continuousAt (hU.mem_nhds hpU)
  have hc₁ : ContinuousAt (fun s : ℝ => g (timeCoordinate t s, extChartAt I x x)) u :=
    hg'.comp (x := u) hpath.continuousAt
  have hc : ContinuousAt (fun s : ℝ => g (timeCoordinate t s, extChartAt I x x)
      (fun i => (0, v i))) u :=
    L.continuous.continuousAt.comp (x := u) hc₁
  exact hc.continuousWithinAt.congr_of_eventuallyEq_of_mem he.symm hu


private theorem spatialSlice_hasDerivAt
    (b : Form (M := FormTime × M) (timeModel.prod I) (q + 1) V)
    (hb : IsSmooth (timeModel.prod I) b) (t : FormTime)
    (ht : (t : ℝ) ∈ Ioo 0 1) (x : M) (v : Fin (q + 1) → E) :
    HasDerivAt (fun u : ℝ => spatialSlice b (unitProjection u) x v)
      (exteriorDerivative I (timeContraction I b t) x v +
        timeContraction I (exteriorDerivative (timeModel.prod I) b) t x v) (t : ℝ) := by
  let z := extChartAt I x x
  let p := (timeCoordinate t t, z)
  let a := timeVelocity t
  let C := extChartAt (timeModel.prod I) (t, x)
  have hp : p ∈ C.target := by
    change (timeCoordinate t t, extChartAt I x x) ∈ (extChartAt (timeModel.prod I) (t, x)).target
    rw [← chart_center_pair]
    exact mem_extChartAt_target (t, x)
  obtain ⟨U, g, hU, hpU, hg, heq, _⟩ := hb (t, x) p hp
  have hg' := (hg.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have h := spatialSlice_hasDerivAt_of_extension b t x v hU hpU hg' heq ht
  let G : E → E [⋀^Fin q]→L[ℝ] V := fun y => contractSpatialCLM a (g (p.1, y))
  have hG : DifferentiableAt ℝ G z := by
    change DifferentiableAt ℝ ((contractSpatialCLM a) ∘ g ∘ fun y => (p.1, y)) z
    exact (contractSpatialCLM a).differentiableAt.comp z
      (hg'.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 z).differentiableAt)
  have hG_eq : G =ᶠ[𝓝[(extChartAt I x).target] z] coefficients I (timeContraction I b t) x := by
    have hopen : IsOpen ((fun y : E => (p.1, y)) ⁻¹' U) :=
      hU.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hpU)] with y hy hyU
    have htarg : (p.1, y) ∈ C.target := by
      apply chart_target_pair _ _ _ hy
      change timeCoordinate t t ∈ (extChartAt timeModel t).target
      rw [← timeCoordinate_eq]
      exact mem_extChartAt_target t
    rw [coefficients_timeContraction b t t x (mem_extChartAt_source t) hy]
    exact congrArg (contractSpatialCLM a) (heq ⟨htarg, hyU⟩)
  have hg_eq : g =ᶠ[𝓝[C.target] p] coefficients (timeModel.prod I) b (t, x) :=
    Filter.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU))) heq
  have hβ : exteriorDerivative I (timeContraction I b t) x v = extDeriv G z v := by
    calc
      _ = extDeriv G z (fun i => mvfderiv I (extChartAt I x) x (v i)) :=
        DFunLike.congr_fun (exteriorDerivative_extension I (timeContraction I b t) x hG hG_eq)
          (show Fin (q + 1) → TangentSpace I x from v)
      _ = _ := by
        have hself (w : E) : mvfderiv I (extChartAt I x) x w = w :=
          DFunLike.congr_fun (mfderiv_extChartAt_self (I := I) (x := x)) w
        simp only [hself]
  have hd : timeContraction I (exteriorDerivative (timeModel.prod I) b) t x v =
      contractSpatialCLM a (extDeriv g p) v := by
    erw [← coefficients_center_evaluation
      (timeContraction I (exteriorDerivative (timeModel.prod I) b) t) x v,
      coefficients_timeContraction _ t t x (mem_extChartAt_source t) (mem_extChartAt_target x)]
    exact congrArg (fun value => contractSpatialCLM a value v)
      (coefficients_exteriorDerivative_extension (t, x) p hb hp hg' hg_eq)
  rw [hβ, hd, exteriorDerivative_spatialContraction hg' a v]
  exact h

private theorem spatialSlice_hasDerivAt_zero
    (b : Form (M := FormTime × M) (timeModel.prod I) 0 V)
    (hb : IsSmooth (timeModel.prod I) b) (t : FormTime)
    (ht : (t : ℝ) ∈ Ioo 0 1) (x : M) :
    HasDerivAt (fun u : ℝ => spatialSlice b (unitProjection u) x Fin.elim0)
      (timeContraction I (exteriorDerivative (timeModel.prod I) b) t x Fin.elim0) (t : ℝ) := by
  let p := (timeCoordinate t t, extChartAt I x x)
  let C := extChartAt (timeModel.prod I) (t, x)
  have hp : p ∈ C.target := by
    change (timeCoordinate t t, extChartAt I x x) ∈ (extChartAt (timeModel.prod I) (t, x)).target
    rw [← chart_center_pair]
    exact mem_extChartAt_target (t, x)
  obtain ⟨U, g, hU, hpU, hg, heq, _⟩ := hb (t, x) p hp
  have hg' := (hg.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hg_eq : g =ᶠ[𝓝[C.target] p] coefficients (timeModel.prod I) b (t, x) :=
    Filter.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU))) heq
  have hd : timeContraction I (exteriorDerivative (timeModel.prod I) b) t x Fin.elim0 =
      contractSpatialCLM (timeVelocity t) (extDeriv g p) Fin.elim0 := by
    erw [← coefficients_center_evaluation
      (timeContraction I (exteriorDerivative (timeModel.prod I) b) t) x Fin.elim0,
      coefficients_timeContraction _ t t x (mem_extChartAt_source t) (mem_extChartAt_target x)]
    exact congrArg (fun value => contractSpatialCLM (timeVelocity t) value Fin.elim0)
      (coefficients_exteriorDerivative_extension (t, x) p hb hp hg' hg_eq)
  rw [hd, exteriorDerivative_spatialContraction_zero hg' (timeVelocity t)]
  have h := spatialSlice_hasDerivAt_of_extension b t x Fin.elim0 hU hpU hg' heq ht
  have hv : (fun i : Fin 0 => ((0 : TimeVector), (Fin.elim0 i : E))) = Fin.elim0 :=
    Subsingleton.elim _ _
  simp only [hv] at h
  exact h


private abbrev startTime : FormTime := ⟨0, left_mem_Icc.mpr zero_le_one⟩
private abbrev endTime : FormTime := ⟨1, right_mem_Icc.mpr zero_le_one⟩

private theorem integral_time_eq_endpoint_sub [CompleteSpace V]
    {f : ℝ → V} {g : FormTime → V} (hf : ContinuousOn f (Icc 0 1))
    (hg : Integrable g formTimeMeasure)
    (hderiv : ∀ t : FormTime, (t : ℝ) ∈ Ioo 0 1 → HasDerivAt f (g t) (t : ℝ)) :
    ∫ t, g t ∂formTimeMeasure = f 1 - f 0 := by
  let g' : ℝ → V := g ∘ unitProjection
  have hg' : (fun t : FormTime => g' (t : ℝ)) = g := by
    funext t
    change g (unitProjection (t : ℝ)) = g t
    rw [unitProjection_of_mem t.property]
  have hint : IntervalIntegrable g' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one,
      integrableOn_iff_comap_subtypeVal measurableSet_Icc]
    change Integrable (fun t : FormTime => g' (t : ℝ)) formTimeMeasure
    rwa [hg']
  have heq : ∫ t, g t ∂formTimeMeasure = ∫ t in (0 : ℝ)..1, g' t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have h := integral_subtype_comap (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc g'
    change (∫ t : FormTime, g' (t : ℝ) ∂formTimeMeasure) = _ at h
    rwa [hg'] at h
  rw [heq]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf (fun t ht => ?_) hint
  have hi := hderiv ⟨t, Ioo_subset_Icc_self ht⟩ ht
  change HasDerivAt f (g (unitProjection t)) t
  rwa [unitProjection_of_mem (Ioo_subset_Icc_self ht)]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

private theorem integralTimeForm_evaluation
    (d : FormTime → Form (M := M) I q V) (x : M) (v : Fin q → E)
    (hd : Integrable (fun t => fiberCoordinates I (d t) x) formTimeMeasure) :
    integralTimeForm I d x v = ∫ t, d t x v ∂formTimeMeasure :=
  integralForm_apply (μ := formTimeMeasure) d x v hd

private theorem integrable_evaluation
    (d : FormTime → Form (M := M) I q V) (x : M) (v : Fin q → E)
    (hd : Integrable (fun t => fiberCoordinates I (d t) x) formTimeMeasure) :
    Integrable (fun t => d t x v) formTimeMeasure := by
  let L := ContinuousAlternatingMap.apply ℝ E V v
  exact L.integrable_comp hd

private theorem cylinder_formula
    (b : Form (M := FormTime × M) (timeModel.prod I) (q + 1) V)
    (hb : IsSmooth (timeModel.prod I) b) :
    IsSmooth I (integralTimeForm I (timeContraction I b)) ∧
      exteriorDerivative I (integralTimeForm I (timeContraction I b)) +
        integralTimeForm I (timeContraction I (exteriorDerivative (timeModel.prod I) b)) =
      spatialSlice b endTime - spatialSlice b startTime := by
  let β := timeContraction I b
  let γ := timeContraction I (exteriorDerivative (timeModel.prod I) b)
  have hβ := partialSmooth_timeContraction hb
  have hγ := partialSmooth_timeContraction (isSmooth_exteriorDerivative hb)
  have hd := exteriorDerivative_integralForm (μ := formTimeMeasure) hβ
  have hint := integrable_formFamily (μ := formTimeMeasure) hγ
  refine ⟨(integralTimeForm_smooth_and_exteriorDerivative hβ).1, ?_⟩
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change Fin (q + 1) → E at v
  letI := FiniteDimensional.complete ℝ V
  have h₁ := integrable_evaluation _ x v (hd.1 x)
  have h₂ := integrable_evaluation _ x v (hint x)
  change exteriorDerivative I (integralTimeForm I β) x v + integralTimeForm I γ x v =
    spatialSlice b endTime x v - spatialSlice b startTime x v
  have hd' : exteriorDerivative I (integralTimeForm I β) =
      integralTimeForm I (fun t => exteriorDerivative I (β t)) := hd.2
  rw [hd']
  calc
    _ = (∫ t, exteriorDerivative I (β t) x v ∂formTimeMeasure) +
        (∫ t, γ t x v ∂formTimeMeasure) :=
      congrArg₂ (· + ·) (integralTimeForm_evaluation _ x v (hd.1 x))
        (integralTimeForm_evaluation _ x v (hint x))
    _ = _ := ?_
  rw [← integral_add h₁ h₂]
  have h := integral_time_eq_endpoint_sub (continuousOn_spatialSlice b hb x v)
    (h₁.add h₂) (fun t ht => spatialSlice_hasDerivAt b hb t ht x v)
  simp only [unitProjection_of_mem startTime.property, unitProjection_of_mem endTime.property] at h
  exact h

private theorem cylinder_formula_zero
    (b : Form (M := FormTime × M) (timeModel.prod I) 0 V)
    (hb : IsSmooth (timeModel.prod I) b) :
    integralTimeForm I (timeContraction I (exteriorDerivative (timeModel.prod I) b)) =
      spatialSlice b endTime - spatialSlice b startTime := by
  let γ := timeContraction I (exteriorDerivative (timeModel.prod I) b)
  have hγ := partialSmooth_timeContraction (isSmooth_exteriorDerivative hb)
  have hint := integrable_formFamily (μ := formTimeMeasure) hγ
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  subst v
  letI := FiniteDimensional.complete ℝ V
  change integralTimeForm I γ x Fin.elim0 =
    spatialSlice b endTime x Fin.elim0 - spatialSlice b startTime x Fin.elim0
  calc
    _ = ∫ t, γ t x Fin.elim0 ∂formTimeMeasure :=
      integralTimeForm_evaluation _ x (Fin.elim0 : Fin 0 → E) (hint x)
    _ = _ := ?_
  have h := integral_time_eq_endpoint_sub (continuousOn_spatialSlice b hb x Fin.elim0)
    (integrable_evaluation _ x Fin.elim0 (hint x))
    (fun t ht => spatialSlice_hasDerivAt_zero b hb t ht x)
  simp only [unitProjection_of_mem startTime.property, unitProjection_of_mem endTime.property] at h
  exact h

end CylinderForms

section Homotopy

variable {E F H L M N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace L N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F L}
  [IsManifold I ∞ M] [IsManifold J ∞ N] {q : ℕ}

private theorem spatialSlice_pullback {f : FormTime × M → N}
    (hf : MDifferentiable (timeModel.prod I) J f) (t : FormTime) (b : Form (M := N) J q V) :
    spatialSlice (pullback (timeModel.prod I) J f b) t =
      pullback I J (fun x => f (t, x)) b := by
  exact (pullback_comp b (fun _ => mdifferentiableAt_const.prodMk mdifferentiableAt_id) hf).symm

theorem homotopyFormula : homotopyFormulaStatement (M := M) (N := N) (q := q) (V := V) I J := by
  intro f b hI hf hb
  have hf' : ContMDiff (timeModel.prod I) J ∞ f :=
    contMDiffOn_univ.mp (ambientSmoothOn_contMDiffOn hf)
  have hmd := hf'.mdifferentiable (by simp)
  have hpb := isSmooth_pullback_ambient (hasAmbientSmoothAtlas_prod hasAmbientSmoothAtlas_time hI)
    hf hb
  obtain ⟨hs, h⟩ := cylinder_formula (pullback (timeModel.prod I) J f b) hpb
  rw [exteriorDerivative_pullback hf' hb, spatialSlice_pullback hmd, spatialSlice_pullback hmd] at h
  exact ⟨hs, h⟩

theorem homotopyFormulaZero : homotopyFormulaZeroStatement (M := M) (N := N) (V := V) I J := by
  intro f b hI hf hb
  have hf' : ContMDiff (timeModel.prod I) J ∞ f :=
    contMDiffOn_univ.mp (ambientSmoothOn_contMDiffOn hf)
  have hmd := hf'.mdifferentiable (by simp)
  have hpb := isSmooth_pullback_ambient (hasAmbientSmoothAtlas_prod hasAmbientSmoothAtlas_time hI)
    hf hb
  have h := cylinder_formula_zero (pullback (timeModel.prod I) J f b) hpb
  rw [exteriorDerivative_pullback hf' hb, spatialSlice_pullback hmd, spatialSlice_pullback hmd] at h
  exact h

variable {A K P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
  {D : ModelWithCorners ℝ A K} [IsManifold D ∞ P]

private theorem parameterSlice_pullback {f : P × (FormTime × M) → N}
    (hf : MDifferentiable (D.prod (timeModel.prod I)) J f)
    (p : P) (b : Form (M := N) J q V) :
    pullback (timeModel.prod I) (D.prod (timeModel.prod I)) (fun w : FormTime × M => (p, w))
      (pullback (D.prod (timeModel.prod I)) J f b) =
    pullback (timeModel.prod I) J (fun w => f (p, w)) b := by
  exact (pullback_comp b (fun _ => mdifferentiableAt_const.prodMk mdifferentiableAt_id) hf).symm


private abbrev parameterRestriction
    (b : Form (M := P × (FormTime × M)) (D.prod (timeModel.prod I)) (q + 1) V)
    (p : P) : Form (M := FormTime × M) (timeModel.prod I) (q + 1) V :=
  pullback (timeModel.prod I) (D.prod (timeModel.prod I)) (fun w : FormTime × M => (p, w)) b

private theorem joint_timeContraction_partialSmooth
    (b : Form (M := P × (FormTime × M)) (D.prod (timeModel.prod I)) (q + 1) V)
    (hb : IsSmooth (D.prod (timeModel.prod I)) b) (p : P) (x : M) :
    HasLocalPartialSmoothExtensions
      (fun t (w : A × E) => coefficients I (timeContraction I
        (parameterRestriction b ((extChartAt D p).symm w.1)) t) x w.2)
      ((extChartAt D p).target ×ˢ (extChartAt I x).target) := by
  apply partialSmooth_of_jointExtensions (A := ℝ)
  intro t w hw
  let B := D.prod (timeModel.prod I)
  let c := extChartAt D p
  let j : ℝ × (A × E) → A × (TimeVector × E) :=
    fun s => (s.2.1, (timeCoordinate t s.1, s.2.2))
  have hj : ContDiff ℝ ∞ j :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_timeCoordinate t).comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))
  have hjt (r : FormTime) (hr : r ∈ (extChartAt timeModel t).source)
      (y : A × E) (hy : y ∈ c.target ×ˢ (extChartAt I x).target) :
      j (r, y) ∈ (extChartAt B (p, (t, x))).target := by
    change (y.1, (timeCoordinate t r, y.2)) ∈ (extChartAt B (p, (t, x))).target
    rw [extChartAt_prod, PartialEquiv.prod_target, ← timeCoordinate_eq]
    exact ⟨hy.1, chart_target_pair t x
      (w := (extChartAt timeModel t r, y.2)) ((extChartAt timeModel t).map_source hr) hy.2⟩
  obtain ⟨U, g, hU, hwU, hg, heq, _⟩ := hb (p, (t, x)) (j (t, w))
    (hjt t (mem_extChartAt_source t) w hw)
  let L : ((A × (TimeVector × E)) [⋀^Fin (q + 1)]→L[ℝ] V) →L[ℝ] (E [⋀^Fin q]→L[ℝ] V) :=
    contractSpatialCLM (timeVelocity t) ∘L
      ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ A (TimeVector × E))
  refine ⟨(extChartAt timeModel t).source, Subtype.val, j ⁻¹' U, L ∘ g ∘ j,
    isOpen_extChartAt_source t, mem_extChartAt_source t, continuous_subtype_val.continuousOn,
    hU.preimage hj.continuous, hwU, ?_, ?_⟩
  · exact L.contDiff.comp_contDiffOn (hg.comp hj.contDiffOn (mapsTo_preimage _ _))
  · intro r hr y hy hry
    change L (g (j (r, y))) =
      coefficients I (timeContraction I (parameterRestriction b (c.symm y.1)) r) x y.2
    rw [heq ⟨hjt r hr y hy, hry⟩, coefficients_timeContraction _ t r x hr hy.2]
    have hrt : (timeCoordinate t r, y.2) ∈ (extChartAt (timeModel.prod I) (t, x)).target := by
      rw [← timeCoordinate_eq]
      exact chart_target_pair t x (w := (extChartAt timeModel t r, y.2))
        ((extChartAt timeModel t).map_source hr) hy.2
    rw [parameterRestriction, coefficients_slice b p (c.symm y.1) (t, x) (c.map_target hy.1) hrt]
    change L (coefficients B b (p, (t, x)) (j (r, y))) =
      L (coefficients B b (p, (t, x)) (c (c.symm y.1), timeCoordinate t r, y.2))
    rw [c.right_inv hy.1]

theorem homotopyOperator_smoothFamily : homotopyOperator_smoothFamilyStatement (M := M) (N := N) (P := P) (q := q) (V := V)
    I J D := by
  intro f b hD hI hf hb
  have hf' : ContMDiff (D.prod (timeModel.prod I)) J ∞ f :=
    contMDiffOn_univ.mp (ambientSmoothOn_contMDiffOn hf)
  have hpb := isSmooth_pullback_ambient
    (hasAmbientSmoothAtlas_prod hD (hasAmbientSmoothAtlas_prod hasAmbientSmoothAtlas_time hI)) hf hb
  let η := pullback (D.prod (timeModel.prod I)) J f b
  have h := isSmoothFamily_integralForm (I := I) (D := D) (μ := formTimeMeasure)
    (η := fun t p => timeContraction I (parameterRestriction η p) t)
    (fun p x => joint_timeContraction_partialSmooth η hpb p x)
  have he (p : P) : parameterRestriction η p =
      pullback (timeModel.prod I) J (fun w => f (p, w)) b :=
    parameterSlice_pullback (hf'.mdifferentiable (by simp)) p b
  have hfamily : (fun p => integralTimeForm I (timeContraction I (parameterRestriction η p))) =
      fun p => homotopyOperator I J (fun w => f (p, w)) b := by
    funext p
    unfold homotopyOperator homotopyOperatorValue
    rw [he]
  change IsSmoothFormFamily D I (fun p => homotopyOperator I J (fun w => f (p, w)) b)
  rw [← hfamily]
  exact h

end Homotopy
end
end GeoEleven.Forms
