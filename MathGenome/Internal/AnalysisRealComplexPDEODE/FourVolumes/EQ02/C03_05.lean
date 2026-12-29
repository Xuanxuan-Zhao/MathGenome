import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PathLift
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_05

open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace FourVolumes.EQ02
namespace Trajectory

variable {l r : ℝ} (h : l < r)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "B" => C(Icc l r,E)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem extCont (z : B) :
    Continuous (fun x => z (projIcc l r h.le x)) :=
  z.continuous.comp continuous_projIcc

private theorem primitiveDeriv (z : B) (t : ℝ) :
    HasDerivAt (fun u => ∫ x in l..u, z (projIcc l r h.le x))
      (z (projIcc l r h.le t)) t :=
  intervalIntegral.integral_hasDerivAt_right ((extCont h z).intervalIntegrable _ _)
    (extCont h z).aestronglyMeasurable.stronglyMeasurableAtFilter (extCont h z).continuousAt

private def primitive (z : B) : B :=
  ⟨fun t => ∫ x in l..t.val, z (projIcc l r h.le x),
    (continuous_iff_continuousAt.mpr fun t => (primitiveDeriv h z t).continuousAt).comp
      continuous_subtype_val⟩

private def integrate : B →L[ℝ] B :=
  LinearMap.mkContinuous
    { toFun := primitive h
      map_add' := by
        intro z w
        ext t
        exact intervalIntegral.integral_add ((extCont h z).intervalIntegrable _ _)
          ((extCont h w).intervalIntegrable _ _)
      map_smul' := by
        intro c z
        ext t
        exact intervalIntegral.integral_smul c (fun x => z (projIcc l r h.le x)) }
    (r - l) (by
      intro z
      apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr h.le) (norm_nonneg z))).mpr
      intro t
      change ‖∫ x in l..t.val, z (projIcc l r h.le x)‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ‖z‖) (fun x _ => z.norm_coe_le_norm _)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr t.property.1), mul_comm]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right t.property.2 _) (norm_nonneg _))

private def project : B × B →L[ℝ] B × B :=
  let L : B →L[ℝ] B := ContinuousMap.compCLM ℝ E
    (ContinuousMap.const _ (⟨l, le_rfl, h.le⟩ : Icc l r))
  let fst := ContinuousLinearMap.fst ℝ B B
  let snd := ContinuousLinearMap.snd ℝ B B
  (L.comp fst + (integrate h).comp snd).prod snd

private theorem fixed_iff (p : B × B) : project h p = p ↔
    ∀ t : Icc l r, p.1 t - p.1 ⟨l, le_rfl, h.le⟩ =
      ∫ x in l..t.val, p.2 (projIcc l r h.le x) := by
  constructor
  · intro hp t
    apply sub_eq_iff_eq_add'.mpr
    exact congrArg (fun q : B × B => q.1 t) hp.symm
  · intro hp
    exact Prod.ext (ContinuousMap.ext fun t => (sub_eq_iff_eq_add'.mp (hp t)).symm) rfl

private theorem project_deriv (p : B × B) :
    Specs.timeDerivative h (project h p).1 (project h p).2 := by
  intro t
  have d := (primitiveDeriv h p.2 t.val).const_add (p.1 ⟨l, le_rfl, h.le⟩)
  rw [projIcc_val] at d
  apply d.hasDerivWithinAt.congr
  · intro x hx
    rw [Function.comp_apply, projIcc_of_mem _ hx]
    rfl
  · rw [Function.comp_apply, projIcc_val]
    rfl

private theorem fixed_deriv (p : B × B) :
    project h p = p ↔ Specs.timeDerivative h p.1 p.2 := by
  constructor
  · intro hp
    simpa only [hp] using project_deriv h p
  · intro hd
    apply (fixed_iff h p).mpr
    intro t
    have hi : ∀ x ∈ Ioo l t.val, HasDerivAt (p.1 ∘ projIcc l r h.le)
        (p.2 (projIcc l r h.le x)) x := by
      intro x hx
      have hx' : x ∈ Ioo l r := ⟨hx.1, hx.2.trans_le t.property.2⟩
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hx')]
      exact (hd ⟨x, Ioo_subset_Icc_self hx'⟩).hasDerivAt
        (Icc_mem_nhds hx'.1 hx'.2)
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      (p.1.continuous.comp (continuous_projIcc (h := h.le))).continuousOn hi
      ((extCont h p.2).intervalIntegrable _ _)
    simpa only [Function.comp_apply, projIcc_val, projIcc_left] using eq.symm

omit [CompleteSpace E] in
private theorem evalIter {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {V : Set A} (ho : IsOpen V)
    {k : ℕ∞} {F : A → D} (hf : ContDiffOn ℝ k F V)
    (L : D →L[ℝ] E) (g : A → E) (he : ∀ a ∈ V, L (F a) = g a)
    (n : ℕ) (hn : n ≤ k) (a : A) (ha : a ∈ V) (v : Fin n → A) :
    L (iteratedFDeriv ℝ n F a v) = iteratedFDeriv ℝ n g a v := by
  have hfg : L ∘ F =ᶠ[𝓝 a] g := by
    filter_upwards [ho.mem_nhds ha] with b hb using he b hb
  have eq := (hfg.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  rw [L.iteratedFDeriv_comp_left (hf.contDiffAt (ho.mem_nhds ha)) (by exact_mod_cast hn)] at eq
  exact DFunLike.congr_fun eq v

end Trajectory
open Trajectory

theorem trajectoryLift : Specs.trajectoryLift := by
  intro A E _ _ _ _ _ l r h
  let B := C(Icc l r,E)
  let P : B × B →L[ℝ] B × B := project h
  let T := P - ContinuousLinearMap.id ℝ (B × B)
  let S := T.ker
  have mem (p : B × B) : p ∈ S ↔ P p = p := by
    change P p - p = 0 ↔ _
    exact sub_eq_zero
  have char (p : B × B) := (mem p).trans (fixed_deriv h p)
  refine ⟨S, T.isClosed_ker, char, fun p => (mem p).trans (fixed_iff h p),
    fun p => rfl, ?_⟩
  intro V ho k y z hy hz hd
  obtain ⟨Y, ey, cy, _⟩ := pathLift V ho k y hy.1 hy.2.1 hy.2.2
  obtain ⟨Z, ez, cz, _⟩ := pathLift V ho k z hz.1 hz.2.1 hz.2.2
  let H : A → B × B := fun a => (Y a, Z a)
  let R : B × B →L[ℝ] S := P.codRestrict S fun p =>
    (char (P p)).mpr (project_deriv h p)
  let F := R ∘ H
  have cf : ContDiffOn ℝ k F V := by
    exact @ContDiffOn.continuousLinearMap_comp ℝ A (B × B) (↥S) _ _ _ _ _ _ _ V H k
      (by exact R) (cy.prodMk cz)
  have he (a : A) (ha : a ∈ V) : (F a).val = H a := by
    apply (mem (H a)).mp
    apply (char (H a)).mpr
    change Specs.timeDerivative h (Y a) (Z a)
    rw [show ⇑(Y a) = fun t => y t a from funext (ey a ha),
        show ⇑(Z a) = fun t => z t a from funext (ez a ha)]
    exact hd a ha
  refine ⟨F, fun a ha t => by rw [he a ha]; exact ⟨ey a ha t, ez a ha t⟩, cf, ?_⟩
  intro n hn a ha v t
  let ev : B →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  let L := ev.comp ((ContinuousLinearMap.fst ℝ B B).comp S.subtypeL)
  let M := ev.comp ((ContinuousLinearMap.snd ℝ B B).comp S.subtypeL)
  constructor
  · exact evalIter ho cf L (y t) (fun b hb => by
      change (F b).val.1 t = _
      rw [he b hb]
      exact ey b hb t) n hn a ha v
  · exact evalIter ho cf M (z t) (fun b hb => by
      change (F b).val.2 t = _
      rw [he b hb]
      exact ez b hb t) n hn a ha v

end FourVolumes.EQ02
