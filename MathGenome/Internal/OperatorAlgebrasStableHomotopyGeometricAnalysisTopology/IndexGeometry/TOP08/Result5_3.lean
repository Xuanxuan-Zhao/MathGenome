import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_3
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear

open Metric Filter Topology
noncomputable section
namespace IndexGeometry.TOP08.Radial
variable {n : ℕ} (g : Boundary n ≃ₜ Boundary n)

private theorem unit_norm (u : Boundary n) : ‖u.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

private def direction (x : Space n) (hx : x ≠ 0) : Boundary n :=
  ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩

def cone (x : Space n) : Space n := by
  classical
  exact if h : x ≠ 0 then ‖x‖ • (g (direction x h)).val else 0

@[simp] theorem cone_zero : cone g 0 = 0 := by simp [cone]

theorem cone_ray (r : ℝ) (hr : 0 < r) (u : Boundary n) :
    cone g (r • u.val) = r • (g u).val := by
  have h : ‖r • u.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, unit_norm, mul_one]
  have hn : r • u.val ≠ 0 := norm_pos_iff.mp (h.symm ▸ hr : 0 < ‖r • u.val‖)
  have hd : direction (r • u.val) hn = u := by
    apply Subtype.ext
    exact (NormedSpace.normalize_smul_of_pos hr u.val).trans
      (NormedSpace.normalize_eq_self_of_norm_eq_one (unit_norm u))
  rw [cone, dite_eq_left hn, hd, h]

theorem cone_norm (x : Space n) : ‖cone g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [cone, dite_eq_left hx, norm_smul, unit_norm, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x)]

theorem cone_inverse (x : Space n) : cone g.symm (cone g x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [show cone g x = ‖x‖ • (g (direction x hx)).val from dite_eq_left hx, cone_ray _ _ (norm_pos_iff.mpr hx), g.symm_apply_apply]
  exact NormedSpace.norm_smul_normalize x

theorem cone_continuous : Continuous (cone g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    exact ⟨ε, hε, fun {y} hy => by simpa only [cone_zero, dist_zero_right, cone_norm]
      using hy⟩
  have hc : ContinuousOn (cone g) ({0}ᶜ : Set (Space n)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let d : ({0}ᶜ : Set (Space n)) → Boundary n := fun y => direction y.val y.property
    have hd : Continuous d := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.norm.inv₀ (fun y => norm_ne_zero_iff.mpr y.property)).smul
        continuous_subtype_val
    refine (continuous_subtype_val.norm.smul
      (continuous_subtype_val.comp (g.continuous.comp hd))).congr ?_
    intro y
    exact (dite_eq_left (show y.val ≠ 0 from y.property) : cone g y.val = _).symm
  exact hc.continuousAt (isOpen_compl_singleton.mem_nhds hx)

private def diskMap (x : Disk n) : Disk n :=
  ⟨cone g x.val, by
    rw [mem_closedBall_zero_iff, cone_norm]
    exact mem_closedBall_zero_iff.mp x.property⟩

def diskHomeomorph : Disk n ≃ₜ Disk n where
  toFun := diskMap g
  invFun := diskMap g.symm
  left_inv x := Subtype.ext (cone_inverse g x.val)
  right_inv x := Subtype.ext (cone_inverse g.symm x.val)
  continuous_toFun := ((cone_continuous g).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((cone_continuous g.symm).comp continuous_subtype_val).subtype_mk _

private theorem linear_agreement (L : Space n →ₗ[ℝ] Space n)
    (h : ∀ u : Boundary n, L u.val = (g u).val) (x : Space n) :
    L x = cone g x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [cone, dite_eq_left hx, ← h, ← map_smul]
  exact congrArg L (NormedSpace.norm_smul_normalize x).symm

private theorem derivative_on_sphere (L : Space n →L[ℝ] Space n)
    (h : HasFDerivAt (cone g) L 0) (u : Boundary n) :
    L u.val = (g u).val := by
  apply tendsto_nhds_unique (h.hasLineDerivAt u.val).tendsto_slope_zero_right
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  rw [zero_add, cone_ray g r hp, cone_zero, sub_zero, inv_smul_smul₀ hp.ne']

theorem cone_differentiable_iff :
    DifferentiableWithinAt ℝ (cone g) (Disk n) 0 ↔
      ∃ A : Space n ≃ₗᵢ[ℝ] Space n, ∀ u : Boundary n, A u.val = (g u).val := by
  constructor
  · intro h
    obtain ⟨L, hL⟩ := h.differentiableAt (closedBall_mem_nhds _ zero_lt_one)
    have hu := derivative_on_sphere g L hL
    have he : ∀ x, L x = cone g x := linear_agreement g L.toLinearMap hu
    let I : Space n →ₗᵢ[ℝ] Space n :=
      ⟨L.toLinearMap, fun x => (congrArg norm (he x)).trans (cone_norm g x)⟩
    have hs : Function.Surjective I := by
      intro y
      exact ⟨cone g.symm y, (he _).trans (cone_inverse g.symm y)⟩
    exact ⟨LinearIsometryEquiv.ofSurjective I hs, hu⟩
  · rintro ⟨A, hu⟩
    have he : ⇑A = cone g := funext (linear_agreement g A.toLinearEquiv.toLinearMap hu)
    rw [← he]
    exact (A.differentiable 0).differentiableWithinAt

theorem radialExtension : radialExtensionStatement := by
  intro n g
  refine ⟨cone g, diskHomeomorph g, fun _ => rfl, cone_zero g,
    fun r hr _ => cone_ray g r hr, ?_, cone_differentiable_iff g⟩
  intro u
  simpa only [one_smul] using cone_ray g 1 zero_lt_one u

end IndexGeometry.TOP08.Radial
