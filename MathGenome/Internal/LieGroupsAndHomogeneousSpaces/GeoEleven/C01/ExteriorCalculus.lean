import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ExteriorDerivative
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.FieldBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ExteriorCalculus
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField

open Set Filter VectorField
open scoped ContDiff Manifold Topology

namespace GeoEleven.Forms

open Specs.GeoEleven.ExteriorCalculus

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {s : Set M} {x : M} {q : ℕ}

private abbrev chartField (x : M) (X : (y : M) → TangentSpace I y) : E → E :=
  mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm X (range I)

private theorem chartField_smooth {X : (y : M) → TangentSpace I y}
    (hs : IsOpen s) (hx : x ∈ s) (hX : SmoothFieldOn I X s) :
    ContDiffWithinAt ℝ ∞ (chartField x X) (range I) (extChartAt I x x) := by
  have hAt : ContMDiffAt I I.tangent ∞
      (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x :=
    (hX x hx).contMDiffAt (hs.mem_nhds hx)
  have h := contMDiffWithinAt_mpullbackWithin_extChartAt_symm
    (contMDiffWithinAt_univ.mpr hAt) uniqueMDiffOn_univ (mem_univ x)
    (show ∞ + 1 ≤ ∞ by simp)
  have h' := contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.mp h
  apply (h'.congr_set _)
  simpa only [preimage_univ, inter_univ] using
    (extChartAt_target_eventuallyEqSet (I := I) (x := x))

omit [FiniteDimensional ℝ E] in
private theorem chartField_center (X : (y : M) → TangentSpace I y) :
    chartField x X (extChartAt I x x) = X x := by
  rw [chartField, mpullbackWithin_apply]
  have hX := congrArg (fun y => (X y : E)) (extChartAt_to_inv (I := I) x)
  change (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
    (extChartAt I x x) : E →L[ℝ] E).inverse (X ((extChartAt I x).symm (extChartAt I x x))) = _
  rw [hX]
  exact mfderivWithin_extChartAt_symm_inverse_apply (I := I) (X x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coefficients_smooth_at_center {η : Form (M := M) I q V}
    (hη : IsSmooth I η) :
    ContDiffWithinAt ℝ ∞ (coefficients I η x) (range I) (extChartAt I x x) :=
  (smoothExtensionAt_contDiffWithinAt (hη x _ (mem_extChartAt_target x))).congr_set
    extChartAt_target_eventuallyEqSet

omit [FiniteDimensional ℝ E] in
private theorem chart_evaluation_eq {η : Form (M := M) I q V}
    (X : Fin q → (y : M) → TangentSpace I y) :
    (fun z => coefficients I η x z (fun i => chartField x (X i) z)) =ᶠ[
      𝓝[range I] (extChartAt I x x)]
      (fun z => η ((extChartAt I x).symm z) (fun i => X i ((extChartAt I x).symm z))) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
  simp only [coefficients, Specs.GeoEleven.Forms.coefficientsValue,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact ((isInvertible_mfderivWithin_extChartAt_symm hz).inverse_apply_eq).mp rfl |>.symm

omit [FiniteDimensional ℝ E] in
private theorem contDiffWithinAt_eval {form : E → E [⋀^Fin q]→L[ℝ] V}
    {Y : Fin q → E → E} {t : Set E} {z : E}
    (hω : ContDiffWithinAt ℝ ∞ form t z) (hY : ∀ i, ContDiffWithinAt ℝ ∞ (Y i) t z) :
    ContDiffWithinAt ℝ ∞ (fun y => form y (fun i => Y i y)) t z := by
  let ev := (ContinuousLinearMap.id ℝ (E [⋀^Fin q]→L[ℝ] V)).flipAlternating
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) ((E [⋀^Fin q]→L[ℝ] V) →L[ℝ] V) :=
    ev.toContinuousMultilinearMap
  have hev := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (E := fun _ : Fin q => E)
    (F := (E [⋀^Fin q]→L[ℝ] V) →L[ℝ] V) (n := ∞) L
  have he := hev.contDiffAt.comp_contDiffWithinAt z (contDiffWithinAt_pi.mpr hY)
  exact he.clm_apply hω

theorem smooth_evaluate_fields : smooth_evaluate_fieldsType := by
  intro E H M V _ _ _ _ _ _ _ _ I _ q s η X hs hη hX x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff_source.mpr
  apply contMDiffWithinAt_iff_contDiffWithinAt.mpr
  exact (contDiffWithinAt_eval (coefficients_smooth_at_center hη)
    (fun i => chartField_smooth hs hx (hX i))).congr_of_eventuallyEq_of_mem
    (chart_evaluation_eq X).symm (mem_range_self _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem action_in_chart {f : M → V} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (v : TangentSpace I x) :
    mvfderiv I f x v =
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) v := by
  rw [mvfderiv, mfderiv, ite_eq_left hf]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem bracket_in_chart {X Y : (y : M) → TangentSpace I y}
    (hs : IsOpen s) (hx : x ∈ s) :
    fieldBracketWithin I X Y s x =
      lieBracketWithin ℝ (chartField x X) (chartField x Y) (range I) (extChartAt I x x) := by
  change mlieBracketWithin I X Y s x = _
  rw [mlieBracketWithin_of_isOpen hs hx, ← mlieBracketWithin_univ, mlieBracketWithin_apply,
    mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
  simp only [preimage_univ, univ_inter]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem exteriorDerivative_center {η : Form (M := M) I q V}
    (v : Fin (q + 1) → TangentSpace I x) :
    exteriorDerivative I η x v =
      extDerivWithin (coefficients I η x) (range I) (extChartAt I x x) v := by
  change extDerivWithin (coefficients I η x) (extChartAt I x).target (extChartAt I x x)
    (fun i => mvfderiv I (extChartAt I x) x (v i)) = _
  have hv (i : Fin (q + 1)) : mvfderiv I (extChartAt I x) x (v i) = v i := by
    rw [mvfderiv, mfderiv_extChartAt_self]
    rfl
  simp only [hv, extDerivWithin, fderivWithin_congr_set extChartAt_target_eventuallyEqSet]

omit [FiniteDimensional ℝ E] in
private theorem coefficients_at_center {η : Form (M := M) I q V}
    (v : Fin q → E) : coefficients I η x (extChartAt I x x) v = η x v := by
  simp only [coefficients, Specs.GeoEleven.Forms.coefficientsValue,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    mfderivWithin_range_extChartAt_symm]
  exact congrArg (fun y => η y v) (extChartAt_to_inv (I := I) x)

private theorem omitted_action {η : Form (M := M) I q V}
    {X : Fin (q + 1) → (y : M) → TangentSpace I y}
    (hs : IsOpen s) (hx : x ∈ s) (hη : IsSmooth I η) (hX : ∀ i, SmoothFieldOn I (X i) s)
    (i : Fin (q + 1)) :
    mvfderiv I (fun y => η y (i.removeNth (fun j => X j y))) x (X i x) =
      fderivWithin ℝ (fun z => coefficients I η x z
        (i.removeNth (fun j => chartField x (X j) z))) (range I) (extChartAt I x x)
        (chartField x (X i) (extChartAt I x x)) := by
  have h := smooth_evaluate_fields (X := fun j => X (i.succAbove j)) hs hη
    (fun j => hX (i.succAbove j)) x hx
  have hf := (h.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt (by simp)
  have he := chart_evaluation_eq (η := η) (x := x) (fun j => X (i.succAbove j))
  calc
    _ = fderivWithin ℝ ((fun y => η y (fun j => X (i.succAbove j) y)) ∘
        (extChartAt I x).symm) (range I) (extChartAt I x x) (X i x) :=
      action_in_chart hf (X i x)
    _ = _ := by
      rw [chartField_center]
      exact congrArg (fun A : E →L[ℝ] V => A (X i x))
        (he.fderivWithin_eq (he.self_of_nhdsWithin (mem_range_self _))).symm

theorem exteriorDerivative_apply_fields : exteriorDerivative_apply_fieldsType := by
  intro E H M V _ _ _ _ _ _ _ _ I _ q s η X hs hη hX x hx
  let Y : Fin (q + 1) → E → E := fun i => chartField x (X i)
  let c := extChartAt I x
  have hform := (coefficients_smooth_at_center (x := x) hη).differentiableWithinAt (by simp)
  have hfield (i : Fin (q + 1)) : DifferentiableWithinAt ℝ (Y i) (range I) (c x) :=
    (chartField_smooth hs hx (hX i)).differentiableWithinAt (by simp)
  have huniq : UniqueDiffWithinAt ℝ (range I) (c x) :=
    I.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self _)
  have hv (i : Fin (q + 1)) : Y i (c x) = X i x := chartField_center (X i)
  have hact := omitted_action hs hx hη hX
  rw [exteriorDerivative_center]
  change extDerivWithin (coefficients I η x) (range I) (c x) (fun i => X i x) = _
  simp only [← hv]
  cases q with
  | zero =>
    have hcomm : Pairwise fun i j : Fin 1 => lieBracketWithin ℝ (Y i) (Y j) (range I) (c x) = 0 :=
      fun i j hij => (hij (Subsingleton.elim i j)).elim
    rw [extDerivWithin_apply_vectorField_of_pairwise_commute hform hfield huniq hcomm]
    simp only [invariantEvaluation, bracketTerms, add_zero, hact]
    rfl
  | succ q =>
    rw [extDerivWithin_apply_vectorField hform hfield huniq, sub_eq_add_neg]
    simp only [invariantEvaluation, bracketTerms, hact]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [coefficients_at_center]
    have hb := bracket_in_chart (I := I) (X := X i.castSucc) (Y := X j.succ) hs hx
    change Specs.GeoEleven.Fields.fieldBracketWithinValue I (X i.castSucc) (X j.succ) s x =
      lieBracketWithin ℝ (Y i.castSucc) (Y j.succ) (range I) (c x) at hb
    rw [hb]
    let evaluate : (Fin (q + 1) → E) → V := fun v => η x v
    exact congrArg
      (fun v : Fin (q + 2) → E =>
        (-1 : ℤ) ^ (i.val + j.val) •
          evaluate (Matrix.vecCons (lieBracketWithin ℝ (Y i.castSucc) (Y j.succ) (range I) (c x))
            (j.removeNth (i.castSucc.removeNth v))))
      (funext hv)

theorem invariantEvaluation_update_linear : invariantEvaluation_update_linearType := by
  classical
  intro E H M V _ _ _ _ _ _ _ _ I _ q s η X Y Z W hs hη hX hY hZ hW x hx i a b hw
  have hup {T : (y : M) → TangentSpace I y} (hT : Specs.GeoEleven.Fields.SmoothFieldOnValue I T s)
      (j : Fin (q + 1)) : Specs.GeoEleven.Fields.SmoothFieldOnValue I (Function.update X i T j) s := by
    by_cases hj : j = i
    · subst j
      simpa using hT
    · simpa [Function.update_of_ne hj] using hX j
  rw [← exteriorDerivative_apply_fields hs hη (hup hW) x hx,
    ← exteriorDerivative_apply_fields hs hη (hup hY) x hx,
    ← exteriorDerivative_apply_fields hs hη (hup hZ) x hx]
  have heval (T : (y : M) → TangentSpace I y) :
      (fun j => Function.update X i T j x) = Function.update (fun j => X j x) i (T x) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  simp only [heval, hw, ContinuousAlternatingMap.map_update_add, ContinuousAlternatingMap.map_update_smul]

end

end GeoEleven.Forms
