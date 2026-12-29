import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.VolumeFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C03_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.TopologicalFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_03
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set D13Unified MeasureTheory
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02
universe u v
open private sliceUnique from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_07

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem detVariation (I : TimeInterval) (A Y : ℝ → E →L[ℝ] E)
    (ha : ContinuousOn A I.carrier)
    (hy : ∀ r ∈ I.carrier, HasDerivAt Y ((A r).comp (Y r)) r)
    {s t : ℝ} (hs : s ∈ I.carrier) (ht : t ∈ I.carrier)
    (hi : Y s = ContinuousLinearMap.id ℝ E) :
    (Y t).det = Real.exp (∫ r in s..t, LinearMap.trace ℝ E (A r).toLinearMap) := by
  let b := Module.finBasis ℝ E
  let M : (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have cy : ContinuousOn Y I.carrier := fun r hr => (hy r hr).continuousAt.continuousWithinAt
  have dm (r) (hr : r ∈ I.carrier) :
      HasDerivWithinAt (M ∘ Y) (M (A r) * M (Y r)) I.carrier r := by
    rw [← show M ((A r).comp (Y r)) = M (A r) * M (Y r) from
      LinearMap.toMatrix_comp b b b (A r).toLinearMap (Y r).toLinearMap]
    exact (M.hasFDerivAt.comp_hasDerivAt r (hy r hr)).hasDerivWithinAt
  have h := C04_03.abelLiouville I (M ∘ A) (M ∘ Y)
    (M.continuous.comp_continuousOn ha) (M.continuous.comp_continuousOn cy) dm s hs t ht
  have d (L : E →L[ℝ] E) : (M L).det = L.det := LinearMap.det_toMatrix b L.toLinearMap
  have tr (L : E →L[ℝ] E) : (M L).trace = LinearMap.trace ℝ E L.toLinearMap :=
    (LinearMap.trace_eq_matrix_trace ℝ b L.toLinearMap).symm
  simp only [Function.comp_apply, d, tr, hi, ← Real.exp_eq_exp_ℝ] at h
  have one : (ContinuousLinearMap.id ℝ E).det = 1 := by
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    simp
  rwa [one, one_mul] at h

set_option maxHeartbeats 800000 in
theorem volumeFlow : Specs.FourVolumes.EQ02.volumeFlowType.{u,v} := by
  intro E _ _ _ P _ _ _ F D hc hd p s t div φ U
  have cf : ContinuousOn (fun z : (ℝ × E) × P => F.eval z.1.1 z.1.2 z.2) F.domain := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact F.continuous_field.congr fun z => (Canonical.parameter_eval_mem F _ _ _ z.property).symm
  have hl := C01_05.derivativeBound _ _ F.isOpen_domain cf D hc hd
  have sol := (C02_07.openDomain F hl).2.2.2.2
  have var := (stateVariation F D hc hd).2
  have graph (ξ : E) (hξ : ξ ∈ U) (r : ℝ) (hr : r ∈ uIcc s t) :
      r ∈ lifespan F s ξ p ∧ ((r,timeMap F r s p ξ),p) ∈ F.domain := by
    have base := sol s ξ p hξ.1
    have hi := base.1.1.1.1.uIcc_subset base.2.1.1 hξ.2 hr
    refine ⟨hi, ?_⟩
    unfold timeMap
    rw [(Canonical.parameter_eval F s ξ p r ⟨hξ.1,hi⟩).1]
    exact base.1.1.2.1 r hi
  have jac (ξ : E) (hξ : ξ ∈ U) : (fderiv ℝ φ ξ).det =
      Real.exp (∫ r in s..t, div r (timeMap F r s p ξ)) := by
    have base := sol s ξ p hξ.1
    let A := fun r => D ((r,F.solutionCurve s ξ p r),p)
    let Y := fun r => fderiv ℝ (timeMap F r s p) ξ
    have ca : ContinuousOn A (lifespan F s ξ p) :=
      hc.comp ((continuousOn_id.prodMk base.1.1.2.2.1).prodMk continuousOn_const)
        (fun r hr => base.1.1.2.1 r hr)
    have hv := var s ξ p hξ.1
    refine (detVariation (F.maximalInterval s ξ p).toTimeInterval A Y ca
      (fun r hr => (hv.2 r hr).2) base.2.1.1 hξ.2 hv.1).trans ?_
    apply congrArg Real.exp
    apply intervalIntegral.integral_congr
    intro r hr
    unfold timeMap
    dsimp only
    rw [(Canonical.parameter_eval F s ξ p r ⟨hξ.1,(graph ξ hξ r hr).1⟩).1]
  refine ⟨fun ξ hξ => ⟨jac ξ hξ, (jac ξ hξ).symm ▸ Real.exp_pos _⟩, ?_⟩
  intro hz _ _ μ _ S sub hS
  have inj : InjOn φ S := by
    obtain ⟨e,he,_⟩ := (TopologicalFlow.flow (F.atParameter p) (sliceUnique F hl p) t s).2.1
    intro x hx y hy eq
    let a : odeSurvivingStates (F.atParameter p) t s := ⟨x,sub hx⟩
    let b : odeSurvivingStates (F.atParameter p) t s := ⟨y,sub hy⟩
    have hab : e a = e b := Subtype.ext ((he a).trans (eq.trans (he b).symm))
    exact congrArg Subtype.val (e.injective hab)
  have der (x : E) (hx : x ∈ S) : HasFDerivWithinAt φ (fderiv ℝ φ x) S x :=
    ((var s x p (sub hx).1).2 t (sub hx).2).1.hasFDerivWithinAt
  refine ⟨nullMeasurable_image_of_fderivWithin μ hS der inj, ?_⟩
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image₀ μ hS der inj]
  have eq : EqOn (fun x => ENNReal.ofReal |(fderiv ℝ φ x).det|) (fun _ => 1) S := by
    intro x hx
    have zero : EqOn (fun r => div r (timeMap F r s p x)) (fun _ => 0) (uIcc s t) :=
      fun r hr => hz r _ (graph x (sub hx) r hr).2
    simp [jac x (sub hx), intervalIntegral.integral_congr zero]
  rw [setLIntegral_congr_fun₀ hS eq, setLIntegral_const, one_mul]

end FourVolumes.EQ02
