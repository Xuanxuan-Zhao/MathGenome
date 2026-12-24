import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LocalEquivalence
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Deformation
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ParameterDisk

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Deformation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ParameterDisk
open Metric Set
open Specs.YeChenExp

namespace YeChenExp

theorem standing_of_interior_nonhyperbolic_conditional
    (disk : ParameterDisk.standing_on_relatively_compact_disk_type) :
    LocalEquivalence.standing_of_interior_nonhyperbolic_type := by
  intro c hc
  let U := interior {d : Exp.Parameter | ¬ Exp.Hyperbolic d}
  have hU : IsOpen U := isOpen_interior
  obtain ⟨V, hV, hpre⟩ := (isOpen_induced_iff (f := Subtype.val)).mp hU
  have hcV : (c : ℂ) ∈ V := by
    change c ∈ Subtype.val ⁻¹' V
    rw [hpre]
    exact hc
  have hc₀ : (c : ℂ) ∈ ({0} : Set ℂ)ᶜ := c.property
  obtain ⟨R, hR, hball⟩ :=
    Metric.isOpen_iff.mp (hV.inter isOpen_compl_singleton) (c : ℂ) ⟨hcV, hc₀⟩
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hclosed := (closedBall_subset_ball hrR).trans hball
  apply disk (c : ℂ) r hr (fun _ hz => (hclosed hz).2) _ (c : ℂ)
    (mem_ball_self hr)
  intro d hd
  have hdU : d ∈ U := by
    rw [← hpre]
    exact (hclosed (ball_subset_closedBall hd)).1
  exact interior_subset hdU

theorem invariant_line_field_iff_interior_nonhyperbolic_conditional
    (deform : Deformation.deforming_invariant_line_field_type)
    (disk : ParameterDisk.standing_on_relatively_compact_disk_type) :
    LocalEquivalence.invariant_line_field_iff_interior_nonhyperbolic_type := by
  intro c
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨U, hU, hcU, hfree⟩ := deform c μ hμ
    exact interior_maximal hfree hU hcU
  · intro hc
    obtain ⟨μ, hμ⟩ := standing_of_interior_nonhyperbolic_conditional disk c hc
    exact ⟨μ, hμ.2.2.2⟩

theorem no_invariant_line_fields_iff_dense_hyperbolic_conditional
    (deform : Deformation.deforming_invariant_line_field_type)
    (disk : ParameterDisk.standing_on_relatively_compact_disk_type) :
    LocalEquivalence.no_invariant_line_fields_iff_dense_hyperbolic_type := by
  change (∀ (c : Exp.Parameter) (μ : ℂ → ℂ),
    ¬ Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ) ↔
      Dense {c : Exp.Parameter | Exp.Hyperbolic c}
  rw [← interior_compl_eq_empty_iff_dense, Set.eq_empty_iff_forall_notMem]
  have hlocal := invariant_line_field_iff_interior_nonhyperbolic_conditional deform disk
  constructor
  · intro h c hc
    obtain ⟨μ, hμ⟩ := (hlocal c).mpr hc
    exact h c μ hμ
  · intro h c μ hμ
    exact h c ((hlocal c).mp ⟨μ, hμ⟩)

end YeChenExp

theorem _root_.«YeChenExp».«invariant_line_field_iff_interior_nonhyperbolic» : _root_.«Specs».«YeChenExp».«LocalEquivalence».«invariant_line_field_iff_interior_nonhyperbolic_type» :=
  @_root_.«YeChenExp».«invariant_line_field_iff_interior_nonhyperbolic_conditional» (@_root_.«YeChenExp».«deforming_invariant_line_field») (@_root_.«YeChenExp».«standing_on_relatively_compact_disk»)
theorem _root_.«YeChenExp».«no_invariant_line_fields_iff_dense_hyperbolic» : _root_.«Specs».«YeChenExp».«LocalEquivalence».«no_invariant_line_fields_iff_dense_hyperbolic_type» :=
  @_root_.«YeChenExp».«no_invariant_line_fields_iff_dense_hyperbolic_conditional» (@_root_.«YeChenExp».«deforming_invariant_line_field») (@_root_.«YeChenExp».«standing_on_relatively_compact_disk»)
theorem _root_.«YeChenExp».«standing_of_interior_nonhyperbolic» : _root_.«Specs».«YeChenExp».«LocalEquivalence».«standing_of_interior_nonhyperbolic_type» :=
  @_root_.«YeChenExp».«standing_of_interior_nonhyperbolic_conditional» (@_root_.«YeChenExp».«standing_on_relatively_compact_disk»)
