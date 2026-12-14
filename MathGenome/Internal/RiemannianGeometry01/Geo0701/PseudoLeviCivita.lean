import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoLeviCivita
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LeviCivita
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoDuality
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoKoszul
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.PseudoLeviCivita

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.TorsionMetricData
open P202.Geometry
open Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita IsMetricCompatible sharp)
open Geo0701.PseudoKoszul.Specs (koszulRHS)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem pairing_sharp (g : PseudoMetric S) (p : M)
    (ω : Module.Dual ℝ (TangentSpace S p)) (v : TangentSpace S p) :
    g.form p (sharp g p ω) v = ω v := by
  change (sharp g p).symm (sharp g p ω) v = ω v
  rw [LinearEquiv.symm_apply_apply]

private theorem pairing_ext (g : PseudoMetric S) (p : M) {v w : TangentSpace S p}
    (h : ∀ Z : Field S, g.form p v (Z.val p) = g.form p w (Z.val p)) : v = w := by
  apply (sharp g p).symm.injective
  change g.form p v = g.form p w
  apply LinearMap.ext
  intro z
  obtain ⟨Z, hZ⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p z
  simpa only [hZ] using h Z

theorem koszul_formula_conditional : Specs.koszul_formulaType.{u} := by
  intro n M inst S g C hC X Y Z p
  unfold koszulRHS
  rw [hC.2 X Y Z p, hC.2 Y Z X p, hC.2 Z X Y p,
    P202.Geometry.LeviCivita.bracket_eq_cov_sub TorsionAndMetric.torsion_apply C hC.1 Y Z p,
    P202.Geometry.LeviCivita.bracket_eq_cov_sub TorsionAndMetric.torsion_apply C hC.1 Z X p,
    P202.Geometry.LeviCivita.bracket_eq_cov_sub TorsionAndMetric.torsion_apply C hC.1 X Y p]
  simp only [P202.Geometry.LeviCivita.tangent_sub_as_add, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_right]
  rw [g.symmetric p (Y.val p) ((C.cov X Z).val p),
    g.symmetric p ((C.cov Y Z).val p) (X.val p),
    g.symmetric p (Z.val p) ((C.cov Y X).val p),
    g.symmetric p ((C.cov Z X).val p) (Y.val p),
    g.symmetric p (Z.val p) ((C.cov X Y).val p)]
  ring

theorem cov_eq_sharp_conditional : Specs.cov_eq_sharpType.{u} := by
  intro n M inst S g C hC X Y ω hω p
  apply pairing_ext g p
  intro Z
  rw [pairing_sharp, hω Z p]
  linarith only [koszul_formula_conditional g C hC X Y Z p]

theorem positive_specialization_conditional : Specs.positive_specializationType.{u} := by
  intro n M inst S g C
  exact ⟨Iff.rfl, fun p x y z t => rfl⟩

private noncomputable def raiseSection
    (hsharp : PseudoDuality.Specs.sharp_section_smoothType.{u}) (g : PseudoMetric S) :
    Section (cotangentBundle S) →ₗ[ℝ] Field S where
  toFun ω := ⟨fun p => sharp g p (ω.val p), hsharp g ω⟩
  map_add' ω η := ConnectionForms.section_ext fun p =>
    map_add (sharp g p) (ω.val p) (η.val p)
  map_smul' c ω := ConnectionForms.section_ext fun p =>
    map_smul (sharp g p) c (ω.val p)

private noncomputable def connectionFromCovectors
    (hsharp : PseudoDuality.Specs.sharp_section_smoothType.{u}) (g : PseudoMetric S)
    (β : Field S →ₗ[ℝ] Field S →ₗ[ℝ] Section (cotangentBundle S))
    (hfirst : ∀ (f : GlobalSmooth S) X Y, β (mulSection f X) Y = mulSection f (β X Y))
    (hsecond : ∀ (f : GlobalSmooth S) X Y p, (β X (mulSection f Y)).val p =
      f.val p • (β X Y).val p + (act S X f).val p • g.form p (Y.val p)) :
    Connection (tangentBundle S) where
  cov := ((raiseSection hsharp g).compRight ℝ).comp β
  linear_field f X Y := by
    apply ConnectionForms.section_ext
    intro p
    change sharp g p ((β (mulSection f X) Y).val p) =
      f.val p • sharp g p ((β X Y).val p)
    rw [hfirst f X Y, ConnectionForms.mulSection_apply, map_smul]
  leibniz X f Y := by
    apply ConnectionForms.section_ext
    intro p
    change sharp g p ((β X (mulSection f Y)).val p) =
      (act S X f).val p • Y.val p + f.val p • sharp g p ((β X Y).val p)
    have hraise : sharp g p (g.form p (Y.val p)) = Y.val p :=
      (sharp g p).apply_symm_apply (Y.val p)
    rw [hsecond f X Y p, map_add, map_smul, map_smul, hraise, add_comm]

private theorem form_fields_symm (g : PseudoMetric S) (X Y : Field S) :
    (fun q => g.form q (X.val q) (Y.val q)) = fun q => g.form q (Y.val q) (X.val q) :=
  funext fun q => g.symmetric q _ _

private theorem bracket_swap_at (X Y : Field S) (p : M) :
    (bracket Y X).val p = -(bracket X Y).val p := by
  rw [P202.Geometry.LeviCivita.bracket_swap X Y]
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change (-1 : ℝ) * ((bracket X Y).val p).val f = -((bracket X Y).val p).val f
  ring

private theorem pair_bracket_swap (g : PseudoMetric S) (W X Y : Field S) (p : M) :
    g.form p (W.val p) ((bracket Y X).val p) =
      -g.form p (W.val p) ((bracket X Y).val p) := by
  rw [bracket_swap_at]
  exact LinearMap.BilinForm.neg_right (B₁ := g.form p) (W.val p) ((bracket X Y).val p)

private theorem koszul_swap_last (g : PseudoMetric S) (X Y Z : Field S) (p : M) :
    koszulRHS g X Y Z p + koszulRHS g X Z Y p =
      2 * scalarDerivative S (fun q => g.form q (Y.val q) (Z.val q)) p (X.val p) := by
  unfold koszulRHS
  rw [form_fields_symm g Z Y, form_fields_symm g Y X, form_fields_symm g X Z,
    pair_bracket_swap g X Y Z p, pair_bracket_swap g Y Z X p, pair_bracket_swap g Z X Y p]
  ring

private theorem koszul_swap_first (g : PseudoMetric S) (X Y Z : Field S) (p : M) :
    koszulRHS g X Y Z p - koszulRHS g Y X Z p =
      2 * g.form p ((bracket X Y).val p) (Z.val p) := by
  unfold koszulRHS
  rw [form_fields_symm g Z Y, form_fields_symm g Y X, form_fields_symm g X Z,
    pair_bracket_swap g X Y Z p, pair_bracket_swap g Y Z X p, pair_bracket_swap g Z X Y p]
  rw [g.symmetric p (Z.val p) ((bracket X Y).val p)]
  ring

private theorem isLeviCivita_of_koszul (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (h : ∀ (X Y Z : Field S) (p : M),
      g.form p ((C.cov X Y).val p) (Z.val p) = (1 / 2 : ℝ) * koszulRHS g X Y Z p) :
    IsLeviCivita g C := by
  constructor
  · intro X Y
    apply ConnectionForms.section_ext
    intro p
    have hcov : (C.cov X Y).val p = (C.cov Y X).val p + (bracket X Y).val p := by
      apply pairing_ext g p
      intro Z
      rw [LinearMap.BilinForm.add_left, h X Y Z p, h Y X Z p]
      linarith only [koszul_swap_first g X Y Z p]
    rw [TorsionAndMetric.torsion_apply C X Y p, ConnectionForms.section_zero_apply, hcov]
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change ((C.cov Y X).val p).val f + ((bracket X Y).val p).val f -
      ((C.cov Y X).val p).val f - ((bracket X Y).val p).val f = 0
    ring
  · intro X Y Z p
    rw [g.symmetric p (Y.val p) ((C.cov X Z).val p), h X Y Z p, h X Z Y p]
    linarith only [koszul_swap_last g X Y Z p]

theorem exists_unique_conditional
    (hsharp : PseudoDuality.Specs.sharp_section_smoothType.{u})
    (hβ : PseudoKoszul.Specs.exists_koszulCovectorType.{u}) :
    Specs.exists_uniqueType.{u} := by
  intro n M inst S g
  obtain ⟨β, hval, hfirst, hsecond, _⟩ := hβ g
  let C := connectionFromCovectors hsharp g β hfirst hsecond
  have hC : IsLeviCivita g C := by
    apply isLeviCivita_of_koszul
    intro X Y Z p
    change g.form p (sharp g p ((β X Y).val p)) (Z.val p) = _
    rw [pairing_sharp, hval]
  refine ⟨C, hC, ?_⟩
  intro D hD
  apply P202.Geometry.LeviCivita.connection_ext
  intro X Y p
  apply pairing_ext g p
  intro Z
  linarith only [koszul_formula_conditional g C hC X Y Z p,
    koszul_formula_conditional g D hD X Y Z p]

end Geo0701.PseudoLeviCivita

universe v8_closure_61b308c7dbf572d7_u0
theorem _root_.«Geo0701».«PseudoLeviCivita».«cov_eq_sharp» : _root_.«Geo0701».«PseudoLeviCivita».«Specs».«cov_eq_sharpType».{v8_closure_61b308c7dbf572d7_u0} :=
  @_root_.«Geo0701».«PseudoLeviCivita».«cov_eq_sharp_conditional».{v8_closure_61b308c7dbf572d7_u0}
theorem _root_.«Geo0701».«PseudoLeviCivita».«exists_unique» : _root_.«Geo0701».«PseudoLeviCivita».«Specs».«exists_uniqueType».{v8_closure_61b308c7dbf572d7_u0} :=
  @_root_.«Geo0701».«PseudoLeviCivita».«exists_unique_conditional».{v8_closure_61b308c7dbf572d7_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_61b308c7dbf572d7_u0}) (@_root_.«Geo0701».«PseudoKoszul».«exists_koszulCovector».{v8_closure_61b308c7dbf572d7_u0})
theorem _root_.«Geo0701».«PseudoLeviCivita».«koszul_formula» : _root_.«Geo0701».«PseudoLeviCivita».«Specs».«koszul_formulaType».{v8_closure_61b308c7dbf572d7_u0} :=
  @_root_.«Geo0701».«PseudoLeviCivita».«koszul_formula_conditional».{v8_closure_61b308c7dbf572d7_u0}
theorem _root_.«Geo0701».«PseudoLeviCivita».«positive_specialization» : _root_.«Geo0701».«PseudoLeviCivita».«Specs».«positive_specializationType».{v8_closure_61b308c7dbf572d7_u0} :=
  @_root_.«Geo0701».«PseudoLeviCivita».«positive_specialization_conditional».{v8_closure_61b308c7dbf572d7_u0}
