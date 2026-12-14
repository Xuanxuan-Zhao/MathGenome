import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoKoszul
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LeviCivita

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoDuality
/-! Descent of the Koszul expression for a metric of arbitrary signature. -/

namespace Geo0701.PseudoKoszul

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.TorsionMetricData
open P202.Geometry P202.Geometry.LeviCivita
open Geo0701.PseudoMetricData.Specs (PseudoMetric)
open SmoothManifolds.SectionExtensionData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

noncomputable local instance : AddCommGroup (Field S) :=
  Module.addCommMonoidToAddCommGroup ℝ

variable (hs : PseudoDuality.Specs.pairing_smoothType.{u}) (g : PseudoMetric S)

private def pairing (X Y : Field S) : GlobalSmooth S :=
  ⟨fun p => g.form p (X.val p) (Y.val p), hs g X Y⟩

private theorem pairing_symm (X Y : Field S) : pairing hs g X Y = pairing hs g Y X :=
  Subtype.ext (funext fun p => g.symmetric p _ _)

private theorem pairing_add_left (X W Y : Field S) :
    pairing hs g (X + W) Y = pairing hs g X Y + pairing hs g W Y :=
  Subtype.ext (funext fun p => LinearMap.BilinForm.add_left (B := g.form p) _ _ _)

private theorem pairing_add_right (X Y W : Field S) :
    pairing hs g X (Y + W) = pairing hs g X Y + pairing hs g X W :=
  Subtype.ext (funext fun p => map_add (g.form p (X.val p)) _ _)

private theorem pairing_smul_left (c : ℝ) (X Y : Field S) :
    pairing hs g (c • X) Y = c • pairing hs g X Y :=
  Subtype.ext (funext fun p => LinearMap.BilinForm.smul_left (B := g.form p) _ _ _)

private theorem pairing_smul_right (c : ℝ) (X Y : Field S) :
    pairing hs g X (c • Y) = c • pairing hs g X Y :=
  Subtype.ext (funext fun p => map_smul (g.form p (X.val p)) c _)

private theorem pairing_mul_left (f : GlobalSmooth S) (X Y : Field S) :
    pairing hs g (mulSection f X) Y = f * pairing hs g X Y :=
  Subtype.ext (funext fun p => LinearMap.BilinForm.smul_left (B := g.form p) _ _ _)

private theorem pairing_mul_right (f : GlobalSmooth S) (X Y : Field S) :
    pairing hs g X (mulSection f Y) = f * pairing hs g X Y :=
  Subtype.ext (funext fun p => map_smul (g.form p (X.val p)) (f.val p) _)

private theorem pairing_sub_right (X Y W : Field S) :
    pairing hs g X (Y - W) = pairing hs g X Y - pairing hs g X W := by
  apply Subtype.ext
  funext p
  change g.form p (X.val p) (Y.val p + (-1 : ℝ) • W.val p) = _
  rw [← tangent_sub_as_add]
  exact map_sub (g.form p (X.val p)) _ _

private noncomputable def koszul (X Y Z : Field S) : GlobalSmooth S :=
  act S X (pairing hs g Y Z) + act S Y (pairing hs g Z X) -
    act S Z (pairing hs g X Y) - pairing hs g X (bracket Y Z) +
    pairing hs g Y (bracket Z X) + pairing hs g Z (bracket X Y)

private theorem koszul_apply (X Y Z : Field S) (p : M) :
    (koszul hs g X Y Z).val p = Specs.koszulRHS g X Y Z p := by
  change (koszul hs g X Y Z).val p =
    scalarDerivative S (pairing hs g Y Z).val p (X.val p) +
    scalarDerivative S (pairing hs g Z X).val p (Y.val p) -
    scalarDerivative S (pairing hs g X Y).val p (Z.val p) -
    g.form p (X.val p) ((bracket Y Z).val p) +
    g.form p (Y.val p) ((bracket Z X).val p) +
    g.form p (Z.val p) ((bracket X Y).val p)
  rw [ConnectionForms.scalarDerivative_global, ConnectionForms.scalarDerivative_global,
    ConnectionForms.scalarDerivative_global]
  rfl

private theorem koszul_add_first (X W Y Z : Field S) :
    koszul hs g (X + W) Y Z = koszul hs g X Y Z + koszul hs g W Y Z := by
  simp only [koszul, pairing_add_left, pairing_add_right, bracket_add_left,
    bracket_add_right, InducedConnections.act_add_field, map_add]
  abel

private theorem koszul_add_second (X Y W Z : Field S) :
    koszul hs g X (Y + W) Z = koszul hs g X Y Z + koszul hs g X W Z := by
  simp only [koszul, pairing_add_left, pairing_add_right, bracket_add_left,
    bracket_add_right, InducedConnections.act_add_field, map_add]
  abel

private theorem koszul_add_third (X Y Z W : Field S) :
    koszul hs g X Y (Z + W) = koszul hs g X Y Z + koszul hs g X Y W := by
  simp only [koszul, pairing_add_left, pairing_add_right, bracket_add_left,
    bracket_add_right, InducedConnections.act_add_field, map_add]
  abel

private theorem koszul_smul_first (c : ℝ) (X Y Z : Field S) :
    koszul hs g (c • X) Y Z = c • koszul hs g X Y Z := by
  simp only [koszul, pairing_smul_left, pairing_smul_right, bracket_smul_left,
    bracket_smul_right, InducedConnections.act_smul_field, Derivation.map_smul, smul_add, smul_sub]

private theorem koszul_smul_second (c : ℝ) (X Y Z : Field S) :
    koszul hs g X (c • Y) Z = c • koszul hs g X Y Z := by
  simp only [koszul, pairing_smul_left, pairing_smul_right, bracket_smul_left,
    bracket_smul_right, InducedConnections.act_smul_field, Derivation.map_smul, smul_add, smul_sub]

private theorem koszul_smul_third (c : ℝ) (X Y Z : Field S) :
    koszul hs g X Y (c • Z) = c • koszul hs g X Y Z := by
  simp only [koszul, pairing_smul_left, pairing_smul_right, bracket_smul_left,
    bracket_smul_right, InducedConnections.act_smul_field, Derivation.map_smul, smul_add, smul_sub]

private theorem koszul_mul_first (f : GlobalSmooth S) (X Y Z : Field S) :
    koszul hs g (mulSection f X) Y Z = f * koszul hs g X Y Z := by
  simp only [koszul, pairing_mul_left, pairing_mul_right, bracket_mul_left, bracket_mul_right,
    pairing_sub_right, pairing_add_right, InducedConnections.act_mul_field,
    Derivation.leibniz, smul_eq_mul]
  rw [pairing_symm hs g Z X, pairing_symm hs g Y X]
  ring

private theorem koszul_mul_third (f : GlobalSmooth S) (X Y Z : Field S) :
    koszul hs g X Y (mulSection f Z) = f * koszul hs g X Y Z := by
  simp only [koszul, pairing_mul_left, pairing_mul_right, bracket_mul_left, bracket_mul_right,
    pairing_sub_right, pairing_add_right, InducedConnections.act_mul_field,
    Derivation.leibniz, smul_eq_mul]
  rw [pairing_symm hs g Z X]
  ring

private theorem koszul_leibniz (f : GlobalSmooth S) (X Y Z : Field S) :
    koszul hs g X (mulSection f Y) Z =
      f * koszul hs g X Y Z + 2 * act S X f * pairing hs g Y Z := by
  simp only [koszul, pairing_mul_left, pairing_mul_right, bracket_mul_left, bracket_mul_right,
    pairing_sub_right, pairing_add_right, InducedConnections.act_mul_field,
    Derivation.leibniz, smul_eq_mul]
  rw [pairing_symm hs g Z Y]
  ring

private noncomputable def koszulForm (X Y : Field S) : Field S →ₗ[ℝ] GlobalSmooth S where
  toFun := koszul hs g X Y
  map_add' := koszul_add_third hs g X Y
  map_smul' c Z := koszul_smul_third hs g c X Y Z

private noncomputable def koszulAt (X Y : Field S) (p : M) : Field S →ₗ[ℝ] ℝ :=
  (globalEvaluation S p).toLinearMap.comp (koszulForm hs g X Y)

private theorem koszulAt_mul (X Y : Field S) (p : M) (f : GlobalSmooth S) (Z : Field S) :
    koszulAt hs g X Y p (mulSection f Z) = f.val p * koszulAt hs g X Y p Z :=
  congrArg (fun k : GlobalSmooth S => k.val p) (koszul_mul_third hs g f X Y Z)

private noncomputable def betaAt (X Y : Field S) (p : M) :
    Module.Dual ℝ (TangentSpace S p) :=
  (1 / 2 : ℝ) • InducedConnections.fiberFunctional (tangentBundle S) p
      (koszulAt hs g X Y p) (koszulAt_mul hs g X Y p)

private theorem betaAt_apply (X Y Z : Field S) (p : M) :
    betaAt hs g X Y p (Z.val p) = (1 / 2 : ℝ) * (koszul hs g X Y Z).val p := by
  simp only [betaAt, LinearMap.smul_apply, smul_eq_mul, InducedConnections.fiberFunctional_apply]
  rfl

private noncomputable def beta (X Y : Field S) : Section (cotangentBundle S) :=
  ⟨betaAt hs g X Y, by
    intro p
    apply ConnectionForms.covector_smoothOn_of_evaluations Set.univ _ _ p (Set.mem_univ p)
    intro Z q _
    have h := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (koszul hs g X Y Z).property q)
    apply ((SmoothManifolds.FrameData.VectorSmoothAt.const S.smoothStructure.val
      (1 / 2 : ℝ) q).prod h).postcomp (contDiff_fst.mul contDiff_snd) |>.congr
    exact Filter.Eventually.of_forall (fun r => (betaAt_apply hs g X Y Z r).symm)⟩

private theorem covector_ext (p : M) {ω η : Module.Dual ℝ (TangentSpace S p)}
    (h : ∀ Z : Field S, ω (Z.val p) = η (Z.val p)) : ω = η := by
  apply LinearMap.ext
  intro v
  obtain ⟨Z, hZ⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  rw [← hZ]
  exact h Z

private theorem beta_apply (X Y Z : Field S) (p : M) :
    (beta hs g X Y).val p (Z.val p) = (1 / 2 : ℝ) * (koszul hs g X Y Z).val p :=
  betaAt_apply hs g X Y Z p

private noncomputable def betaLinearRight (X : Field S) :
    Field S →ₗ[ℝ] Section (cotangentBundle S) where
  toFun := beta hs g X
  map_add' Y W := by
    apply ConnectionForms.section_ext
    intro p
    apply covector_ext p
    intro Z
    simp only [ConnectionForms.section_add_apply, LinearMap.add_apply, beta_apply,
      koszul_add_second hs g, Subalgebra.coe_add, Pi.add_apply]
    ring
  map_smul' c Y := by
    apply ConnectionForms.section_ext
    intro p
    apply covector_ext p
    intro Z
    simp only [ConnectionForms.section_smul_apply, RingHom.id_apply, LinearMap.smul_apply,
      beta_apply, koszul_smul_second hs g, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

private noncomputable def betaBilinear :
    Field S →ₗ[ℝ] Field S →ₗ[ℝ] Section (cotangentBundle S) where
  toFun := betaLinearRight hs g
  map_add' X W := by
    apply LinearMap.ext
    intro Y
    change beta hs g (X + W) Y = beta hs g X Y + beta hs g W Y
    apply ConnectionForms.section_ext
    intro p
    apply covector_ext p
    intro Z
    simp only [ConnectionForms.section_add_apply, LinearMap.add_apply, beta_apply,
      koszul_add_first hs g, Subalgebra.coe_add, Pi.add_apply]
    ring
  map_smul' c X := by
    apply LinearMap.ext
    intro Y
    change beta hs g (c • X) Y = c • beta hs g X Y
    apply ConnectionForms.section_ext
    intro p
    apply covector_ext p
    intro Z
    simp only [ConnectionForms.section_smul_apply, LinearMap.smul_apply, beta_apply,
      koszul_smul_first hs g, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem exists_koszulCovector_conditional (hs : PseudoDuality.Specs.pairing_smoothType.{u}) :
    Specs.exists_koszulCovectorType.{u} := by
  intro n M inst S g
  have hval (X Y Z : Field S) (p : M) :
      (betaBilinear hs g X Y).val p (Z.val p) = (1 / 2 : ℝ) * Specs.koszulRHS g X Y Z p :=
    (beta_apply hs g X Y Z p).trans (congrArg ((1 / 2 : ℝ) * ·) (koszul_apply hs g X Y Z p))
  refine ⟨betaBilinear hs g, hval, ?_, ?_, ?_⟩
  · intro f X Y
    change beta hs g (mulSection f X) Y = mulSection f (beta hs g X Y)
    apply ConnectionForms.section_ext
    intro p
    apply covector_ext p
    intro Z
    simp only [ConnectionForms.mulSection_apply, LinearMap.smul_apply, beta_apply,
      koszul_mul_first hs g, Subalgebra.coe_mul, Pi.mul_apply, smul_eq_mul]
    ring
  · intro f X Y p
    change (beta hs g X (mulSection f Y)).val p =
      f.val p • (beta hs g X Y).val p + (act S X f).val p • g.form p (Y.val p)
    apply covector_ext p
    intro Z
    simp only [LinearMap.add_apply, LinearMap.smul_apply, beta_apply, koszul_leibniz hs g,
      Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * (f.val p * (koszul hs g X Y Z).val p +
      (2 : GlobalSmooth S).val p * (act S X f).val p * g.form p (Y.val p) (Z.val p)) = _
    have htwo : (2 : GlobalSmooth S).val p = 2 := rfl
    rw [htwo]
    ring
  · intro X Y ω hω
    apply ConnectionForms.section_ext
    intro p
    apply covector_ext p
    intro Z
    exact (hω Z p).trans (hval X Y Z p).symm

end Geo0701.PseudoKoszul

universe v8_closure_1073f4105fac0125_u0
theorem _root_.«Geo0701».«PseudoKoszul».«exists_koszulCovector» : _root_.«Geo0701».«PseudoKoszul».«Specs».«exists_koszulCovectorType».{v8_closure_1073f4105fac0125_u0} :=
  @_root_.«Geo0701».«PseudoKoszul».«exists_koszulCovector_conditional».{v8_closure_1073f4105fac0125_u0} (@_root_.«Geo0701».«PseudoDuality».«pairing_smooth».{v8_closure_1073f4105fac0125_u0})
