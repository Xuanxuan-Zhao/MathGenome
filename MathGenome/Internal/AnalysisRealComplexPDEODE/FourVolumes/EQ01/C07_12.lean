import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_12

namespace FourVolumes.EQ01.C07_12
open FourVolumes.EQ01.Forms.Spec Spec
universe u v

theorem fortin : Spec.fortin.{u,v} := by
  intro V Q _ _ _ _ _ _ b β C _ hC lower X Y _ _ P hP preserve q
  let f := transpose (discrete b X Y) q
  have factor : transpose b (q : Q) = f.comp P :=
    ContinuousLinearMap.ext fun x => (preserve x q).symm
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  calc
    β * ‖q‖ ≤ ‖transpose b (q : Q)‖ := lower q
    _ = ‖f.comp P‖ := congrArg norm factor
    _ ≤ ‖f‖ * ‖P‖ := f.opNorm_comp_le P
    _ ≤ ‖f‖ * C := mul_le_mul_of_nonneg_left hP (norm_nonneg _)

theorem kernelExample : Spec.kernelExample := by
  have trivialKer : kernel dot = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change innerSL ℝ x = 0 at hx
    change x = 0
    exact norm_eq_zero.mp ((innerSL_apply_norm ℝ x).symm.trans (by rw [hx, norm_zero]))
  have nz : vertical ≠ 0 := by
    intro h
    have eq := congrArg (fun x : full => (x : Plane) 1) h
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 at eq
    simp [EuclideanSpace.single] at eq
  have van : discrete dot full axis vertical = 0 := by
    apply ContinuousLinearMap.ext
    intro q
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp q.property
    change dot (vertical : Plane) (q : Plane) = 0
    rw [← ha, map_smul]
    change a • inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single 0 1) = 0
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]
  refine ⟨full.closed_of_finiteDimensional, axis.closed_of_finiteDimensional, ?_,
    inclusion.opNorm_le_bound zero_le_one (fun x => ?_), fun _ _ => rfl,
    trivialKer, nz, van, ?_, ?_⟩
  · intro q
    change ‖(innerSL ℝ (E := Plane)).flip q‖ = ‖q‖
    rw [flip_innerSL_real, innerSL_apply_norm]
  · rw [one_mul]
    exact le_rfl
  · rw [trivialKer]
    simp
  · intro inj
    apply nz
    apply congrArg Prod.fst (inj (a₁ := (vertical, 0)) (a₂ := (0, 0)) ?_)
    change ((0 : full →L[ℝ] ℝ) + transpose (discrete dot full axis) 0,
      discrete dot full axis vertical) =
      ((0 : full →L[ℝ] ℝ) + transpose (discrete dot full axis) 0, discrete dot full axis 0)
    rw [van, map_zero (discrete dot full axis)]

end FourVolumes.EQ01.C07_12
