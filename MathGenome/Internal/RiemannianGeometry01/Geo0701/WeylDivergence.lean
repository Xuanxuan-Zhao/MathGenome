import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeylDivergence
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoCurvatureDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoTraceDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RicciDecomposition
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoBianchiContractions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Geo0701.WeylDivergence

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open P202.Geometry.ConnectionForms (scalarDerivative_global)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open PseudoMetricData.Specs
open PseudoCovariantForms.Specs (FormFamily IsSmooth derivative divergence cotton)
open Geo0701.WeylDivergence.Specs

universe u

noncomputable def weylDerivative_conditional : Specs.weylDerivativeType.{u} :=
  @Specs.weylDerivative

noncomputable def weylDivergence_conditional : Specs.weylDivergenceType.{u} :=
  @Specs.weylDivergence

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

local instance tangentFree (p : M) : Module.Free ℝ (TangentSpace S p) :=
  Module.Free.of_divisionRing ℝ (TangentSpace S p)

local instance tangentFiniteDimensional (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  (SmoothManifolds.tangent_dimension S p).1

private theorem schouten_formula (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) :
    schouten g C hn = ((n : ℝ) - 2)⁻¹ •
      (ricci g C - fun p => (scalarCurvature g C p / (2 * ((n : ℝ) - 1))) • g.form p) := by
  funext p
  unfold schouten MetricTensorAlgebra.Specs.schouten
  rw [(SmoothManifolds.tangent_dimension S p).2]
  rfl

private theorem schouten_trace (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) :
    metricTrace g p (schouten g C hn p) =
      scalarCurvature g C p / (2 * ((n : ℝ) - 1)) := by
  have h := RicciDecomposition.metricTrace_schouten (g.form p) (g.nondegenerate p)
    ((SmoothManifolds.tangent_dimension S p).2.symm ▸ hn) (curvatureForm g C p)
  change metricTrace g p (schouten g C hn p) = scalarCurvature g C p /
    (2 * ((Module.finrank ℝ (TangentSpace S p) : ℝ) - 1)) at h
  rw [(SmoothManifolds.tangent_dimension S p).2] at h
  exact h

private theorem ricci_formula (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) :
    ricci g C = ((n : ℝ) - 2) • schouten g C hn +
      fun p => metricTrace g p (schouten g C hn p) • g.form p := by
  funext p
  have h := RicciDecomposition.ricci_eq_schouten (g.form p) (g.nondegenerate p)
    ((SmoothManifolds.tangent_dimension S p).2.symm ▸ hn) (curvatureForm g C p)
  have hf := (SmoothManifolds.tangent_dimension S p).2
  change ricci g C p = ((Module.finrank ℝ (TangentSpace S p) : ℝ) - 2) •
    schouten g C hn p + metricTrace g p (schouten g C hn p) • g.form p at h
  rw [hf] at h
  exact h

theorem schouten_smooth_conditional : Specs.schouten_smoothType.{u} := by
  intro n M _ S g C _ hn X Y
  have hR := PseudoTraceDerivative.ricci_smooth g C X Y
  have hg := PseudoDuality.pairing_smooth g X Y
  let A := SmoothManifolds.globalSmoothAlgebra S
  have hSc : (fun p => scalarCurvature g C p / (2 * ((n : ℝ) - 1))) ∈ A := by
    let a := (2 * ((n : ℝ) - 1))⁻¹
    have he : (fun p => scalarCurvature g C p / (2 * ((n : ℝ) - 1))) =
        a • scalarCurvature g C := by
      funext q
      change scalarCurvature g C q / (2 * ((n : ℝ) - 1)) = a * scalarCurvature g C q
      rw [div_eq_mul_inv, mul_comm]
    rw [he]
    exact A.smul_mem (PseudoTraceDerivative.scalar_smooth g C) a
  rw [schouten_formula]
  exact A.smul_mem (A.sub_mem hR (A.mul_mem hSc hg)) ((n : ℝ) - 2)⁻¹

private theorem weyl_components (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) (x y z t : TangentSpace S p) :
    weyl g C hn p ![x, y, z, t] = curvatureForm g C p ![x, y, z, t] -
      (schouten g C hn p x z * g.form p y t + g.form p x z * schouten g C hn p y t -
        schouten g C hn p x t * g.form p y z - g.form p x t * schouten g C hn p y z) := by
  change curvatureForm g C p ![x, y, z, t] -
    MetricTensorAlgebra.kulkarniNomizu (V := TangentSpace S p)
      (schouten g C hn p) (g.form p) ![x, y, z, t] = _
  rw [MetricTensorAlgebra.kulkarniNomizu_apply (V := TangentSpace S p)]

theorem weyl_smooth_conditional : Specs.weyl_smoothType.{u} := by
  intro n M _ S g C hC hn X Y Z T
  let A := SmoothManifolds.globalSmoothAlgebra S
  have hR := PseudoCurvature.curvatureForm_smooth g C X Y Z T
  have hP := schouten_smooth_conditional g C hC hn
  have hg := PseudoDuality.pairing_smooth g
  simp only [weyl_components]
  exact A.sub_mem hR (A.sub_mem (A.sub_mem
    (A.add_mem (A.mul_mem (hP X Z) (hg Y T)) (A.mul_mem (hg X Z) (hP Y T)))
    (A.mul_mem (hP X T) (hg Y Z))) (A.mul_mem (hg X T) (hP Y Z)))

open private derivative_on_fields from MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoTraceDerivative

private theorem fourDerivative_fields (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (hn : 3 ≤ n) (D X Y Z T : Field S) (p : M) :
    fourDerivativeEval C (weyl g C hn) D X Y Z T p =
      PseudoCurvatureDerivative.Specs.curvatureDerivative g C p (D.val p)
        ![X.val p, Y.val p, Z.val p, T.val p] -
      schoutenDerivativeWedge g C hn p (D.val p) (X.val p) (Y.val p) (Z.val p) (T.val p) := by
  have hP := schouten_smooth_conditional g C hC hn
  let R : GlobalSmooth S := ⟨_, PseudoCurvature.curvatureForm_smooth g C X Y Z T⟩
  let P (U V : Field S) : GlobalSmooth S := ⟨_, hP U V⟩
  let G (U V : Field S) : GlobalSmooth S := ⟨_, PseudoDuality.pairing_smooth g U V⟩
  let W := R - (P X Z * G Y T + G X Z * P Y T - P X T * G Y Z - G X T * P Y Z)
  have hW : W.val = (fun q => weyl g C hn q ![X.val q, Y.val q, Z.val q, T.val q]) :=
    funext fun q => (weyl_components g C hn q _ _ _ _).symm
  have hD (U V : Field S) :
      derivative C (schouten g C hn) p (D.val p) (U.val p) (V.val p) =
        (act S D (P U V)).val p -
          schouten g C hn p ((C.cov D U).val p) (V.val p) -
          schouten g C hn p (U.val p) ((C.cov D V).val p) := by
    rw [derivative_on_fields PseudoCovariantForms.derivative_apply C _ hP,
      scalarDerivative_global (P U V) D p]
  have hG (U V : Field S) : (act S D (G U V)).val p =
      g.form p ((C.cov D U).val p) (V.val p) + g.form p (U.val p) ((C.cov D V).val p) :=
    (scalarDerivative_global (G U V) D p).symm.trans (hC.2 D U V p)
  have hCurv := PseudoCurvatureDerivative.curvatureDerivative_rule g C hC D X Y Z T p
  rw [scalarDerivative_global R D p] at hCurv
  dsimp only [fourDerivativeEval, schoutenDerivativeWedge]
  rw [← hW, scalarDerivative_global W D p, hCurv, hD, hD, hD, hD]
  simp only [W, map_sub, map_add, Derivation.leibniz, smul_eq_mul, Subalgebra.coe_add,
    Subalgebra.coe_sub, Subalgebra.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hG,
    weyl_components]
  dsimp only [R, P, G]
  ring

theorem weylDerivative_eq_sub_conditional : Specs.weylDerivative_eq_subType.{u} := by
  intro n M _ S g C hC hn p d x y z t
  simpa only [Specs.weylDerivative, fieldLift_value] using
    fourDerivative_fields g C hC hn (fieldLift (S := S) p d) (fieldLift (S := S) p x)
      (fieldLift (S := S) p y) (fieldLift (S := S) p z) (fieldLift (S := S) p t) p

theorem weylDerivative_rule_conditional : Specs.weylDerivative_ruleType.{u} := by
  intro n M _ S g C hC hn D X Y Z T p
  rw [weylDerivative_eq_sub_conditional g C hC]
  exact (fourDerivative_fields g C hC hn D X Y Z T p).symm


private theorem derivative_ricci_formula (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (hn : 3 ≤ n) (p : M) (d x y : TangentSpace S p) :
    derivative C (ricci g C) p d x y = ((n : ℝ) - 2) * derivative C (schouten g C hn) p d x y +
      scalarDerivative S (fun q => metricTrace g q (schouten g C hn q)) p d * g.form p x y := by
  have hP := schouten_smooth_conditional g C hC hn
  have hg := PseudoDuality.pairing_smooth g
  let f : GlobalSmooth S := ⟨_, PseudoTraceDerivative.trace_smooth g _ hP⟩
  let A := SmoothManifolds.globalSmoothAlgebra S
  have hs : IsSmooth (((n : ℝ) - 2) • schouten g C hn) := fun X Y =>
    A.smul_mem (hP X Y) ((n : ℝ) - 2)
  have ht : IsSmooth (fun q => f.val q • g.form q) := fun X Y =>
    A.mul_mem f.property (hg X Y)
  rw [ricci_formula g C hn, PseudoCovariantForms.derivative_add C _ _ hs ht,
    PseudoCovariantForms.derivative_smul C _ _ hP,
    PseudoCovariantForms.derivative_mul C _ f hg,
    ((PseudoTraceDerivative.metric_trace_derivative g C hC).2 p d).1 x y, mul_zero, add_zero]

private theorem derivative_trace_schouten (g : PseudoMetric S)
    (C : Connection (tangentBundle S)) (hn : 3 ≤ n) (p : M) (d : TangentSpace S p) :
    scalarDerivative S (fun q => metricTrace g q (schouten g C hn q)) p d =
      (2 * ((n : ℝ) - 1))⁻¹ * scalarDerivative S (scalarCurvature g C) p d := by
  let f : GlobalSmooth S := ⟨_, PseudoTraceDerivative.scalar_smooth g C⟩
  let X := fieldLift (S := S) p d
  let a : ℝ := (2 * ((n : ℝ) - 1))⁻¹
  have he : (fun q => metricTrace g q (schouten g C hn q)) = (a • f).val := by
    funext q
    rw [schouten_trace]
    change _ = a * scalarCurvature g C q
    rw [div_eq_mul_inv, mul_comm]
  have hX : X.val p = d := fieldLift_value p d
  rw [he, ← hX, scalarDerivative_global (a • f) X p, scalarDerivative_global f X p,
    Derivation.map_smul]
  rfl

open private sharp_pairing from MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoCovariantForms

private theorem metricTrace_sum (g : PseudoMetric S) (p : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace S p)) :
    metricTrace g p B =
      let b := Module.finBasis ℝ (TangentSpace S p)
      ∑ i, B (b i) (sharp g p (b.coord i)) := by
  let b := Module.finBasis ℝ (TangentSpace S p)
  change LinearMap.trace ℝ (TangentSpace S p) ((sharp g p).toLinearMap.comp B) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
  change b.coord i (sharp g p (B (b i))) = B (b i) (sharp g p (b.coord i))
  rw [← sharp_pairing g p (b.coord i), g.symmetric p, sharp_pairing g p]

theorem schouten_divergence_conditional
    (hBianchi : PseudoBianchiContractions.Specs.contracted_bianchiType.{u}) :
    Specs.schouten_divergenceType.{u} := by
  intro n M _ S g C hC hn p z
  let b := Module.finBasis ℝ (TangentSpace S p)
  let L := scalarDerivative S (fun q => metricTrace g q (schouten g C hn q)) p
  have hsum : ∑ i, L (b i) * g.form p (sharp g p (b.coord i)) z = L z := by
    have h := congrArg (fun w => L w) (b.sum_repr z)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simpa only [sharp_pairing, Module.Basis.coord_apply, mul_comm (L _)] using h
  have hRic :
      divergence g C (ricci g C) p z =
        ((n : ℝ) - 2) * divergence g C (schouten g C hn) p z + L z := by
    change (∑ i, derivative C (ricci g C) p (b i) (sharp g p (b.coord i)) z) =
      ((n : ℝ) - 2) * (∑ i, derivative C (schouten g C hn) p (b i) (sharp g p (b.coord i)) z) + L z
    simp only [derivative_ricci_formula g C hC hn, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsum]
  have hSc := hBianchi g C hC p z
  have hLz : L z = (2 * ((n : ℝ) - 1))⁻¹ * scalarDerivative S (scalarCurvature g C) p z :=
    derivative_trace_schouten g C hn p z
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hSc' : scalarDerivative S (scalarCurvature g C) p z = (2 * ((n : ℝ) - 1)) * L z := by
    rw [hLz, ← mul_assoc, mul_inv_cancel₀ (by linarith : (2 * ((n : ℝ) - 1)) ≠ 0), one_mul]
  rw [hRic, hSc', show (1 : ℝ) / 2 * (2 * ((n : ℝ) - 1) * L z) =
      ((n : ℝ) - 2) * L z + L z by ring, add_left_inj] at hSc
  exact (mul_left_cancel₀ (by linarith : ((n : ℝ) - 2) ≠ 0) hSc)

private theorem schouten_symmetric (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (hn : 3 ≤ n) (p : M) (x y : TangentSpace S p) :
    schouten g C hn p x y = schouten g C hn p y x := by
  have hG : (g.form p).IsSymm := ⟨g.symmetric p⟩
  have hn' : 3 ≤ Module.finrank ℝ (TangentSpace S p) :=
    (SmoothManifolds.tangent_dimension S p).2.symm ▸ hn
  have hL := PseudoCurvature.curvatureForm_algebraic g C hC p
  have hDec := RicciDecomposition.weyl_decomposition (V := TangentSpace S p)
    (g.form p) (g.nondegenerate p) hG hn' (curvatureForm g C p) hL
  have hP : (schouten g C hn p).IsSymm := hDec.2.2.1
  exact hP.eq x y

private theorem derivative_schouten_symmetric (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (hn : 3 ≤ n) (p : M) (d x y : TangentSpace S p) :
    derivative C (schouten g C hn) p d x y =
      derivative C (schouten g C hn) p d y x := by
  let D := fieldLift (S := S) p d
  let X := fieldLift (S := S) p x
  let Y := fieldLift (S := S) p y
  have hP := schouten_smooth_conditional g C hC hn
  have he := funext fun q => schouten_symmetric g C hC hn q (X.val q) (Y.val q)
  have h : derivative C (schouten g C hn) p (D.val p) (X.val p) (Y.val p) =
      derivative C (schouten g C hn) p (D.val p) (Y.val p) (X.val p) := by
    rw [derivative_on_fields PseudoCovariantForms.derivative_apply C _ hP,
      derivative_on_fields PseudoCovariantForms.derivative_apply C _ hP,
      he, schouten_symmetric g C hC hn p ((C.cov D X).val p) (Y.val p),
      schouten_symmetric g C hC hn p (X.val p) ((C.cov D Y).val p)]
    ring
  simpa only [D, X, Y, fieldLift_value] using h

theorem schoutenDerivativeWedge_contraction_conditional
    (hBianchi : PseudoBianchiContractions.Specs.contracted_bianchiType.{u}) :
    Specs.schoutenDerivativeWedge_contractionType.{u} := by
  intro n M _ S g C hC hn p x y t
  let b := Module.finBasis ℝ (TangentSpace S p)
  let P := schouten g C hn
  obtain ⟨T, hT, _⟩ := PseudoCovariantForms.derivative_tensor C P (schouten_smooth_conditional g C hC hn)
  let D := T.val p
  have hExpand (v a : TangentSpace S p) :
      ∑ i, g.form p v (sharp g p (b.coord i)) * derivative C P p (b i) a t =
        derivative C P p v a t := by
    have hsum := congrArg (fun w => D w a t) (b.sum_repr v)
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      D, hT] at hsum
    simpa only [g.symmetric p v, sharp_pairing, Module.Basis.coord_apply] using hsum
  have hDiv (v : TangentSpace S p) :
      (∑ i, derivative C P p (b i) v (sharp g p (b.coord i))) =
        scalarDerivative S (fun q => metricTrace g q (P q)) p v := by
    have hs (i) :
        derivative C P p (b i) v (sharp g p (b.coord i)) =
          derivative C P p (b i) (sharp g p (b.coord i)) v :=
      derivative_schouten_symmetric g C hC hn p _ _ _
    simp only [hs]
    exact schouten_divergence_conditional hBianchi g C hC hn p v
  change (∑ i, schoutenDerivativeWedge g C hn p (b i) x y (sharp g p (b.coord i)) t) = _
  simp only [schoutenDerivativeWedge, ← show P = schouten g C hn from rfl,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hThird :
      (∑ i, derivative C P p (b i) x t * g.form p y (sharp g p (b.coord i))) =
        derivative C P p y x t := by
    simpa only [mul_comm (derivative C P p _ x t)] using hExpand y x
  rw [hDiv x, hDiv y, hExpand x y, hThird]
  unfold cotton PseudoCovariantForms.Specs.exteriorDerivative
  change _ = derivative C P p x y t - derivative C P p y x t + _ - _
  ring

theorem weyl_divergence_conditional
    (hBianchi : PseudoBianchiContractions.Specs.contracted_bianchiType.{u})
    (hCurv : PseudoBianchiContractions.Specs.curvature_divergenceType.{u}) :
    Specs.weyl_divergenceType.{u} := by
  intro n M _ S g C hC hn p x y t
  let b := Module.finBasis ℝ (TangentSpace S p)
  let R := PseudoCurvatureDerivative.Specs.curvatureDerivative g C p
  have hsum : (∑ i, R (b i) ![x, y, sharp g p (b.coord i), t]) =
      derivative C (ricci g C) p x y t - derivative C (ricci g C) p y x t := by
    have h := hCurv g C hC p x y t
    unfold PseudoBianchiContractions.Specs.curvatureDivergence at h
    rw [metricTrace_sum] at h
    exact h
  change (∑ i, Specs.weylDerivative g C hn p (b i) x y (sharp g p (b.coord i)) t) = _
  simp only [weylDerivative_eq_sub_conditional g C hC hn, Finset.sum_sub_distrib]
  rw [hsum, schoutenDerivativeWedge_contraction_conditional hBianchi g C hC hn,
    derivative_ricci_formula g C hC hn, derivative_ricci_formula g C hC hn]
  unfold cotton PseudoCovariantForms.Specs.exteriorDerivative
  ring

end Geo0701.WeylDivergence

universe v8_closure_696c9e23074e3167_u0
theorem _root_.«Geo0701».«WeylDivergence».«schoutenDerivativeWedge_contraction» : _root_.«Geo0701».«WeylDivergence».«Specs».«schoutenDerivativeWedge_contractionType».{v8_closure_696c9e23074e3167_u0} :=
  @_root_.«Geo0701».«WeylDivergence».«schoutenDerivativeWedge_contraction_conditional».{v8_closure_696c9e23074e3167_u0} (@_root_.«Geo0701».«PseudoBianchiContractions».«contracted_bianchi».{v8_closure_696c9e23074e3167_u0})
theorem _root_.«Geo0701».«WeylDivergence».«schouten_divergence» : _root_.«Geo0701».«WeylDivergence».«Specs».«schouten_divergenceType».{v8_closure_696c9e23074e3167_u0} :=
  @_root_.«Geo0701».«WeylDivergence».«schouten_divergence_conditional».{v8_closure_696c9e23074e3167_u0} (@_root_.«Geo0701».«PseudoBianchiContractions».«contracted_bianchi».{v8_closure_696c9e23074e3167_u0})
theorem _root_.«Geo0701».«WeylDivergence».«schouten_smooth» : _root_.«Geo0701».«WeylDivergence».«Specs».«schouten_smoothType».{v8_closure_696c9e23074e3167_u0} :=
  @_root_.«Geo0701».«WeylDivergence».«schouten_smooth_conditional».{v8_closure_696c9e23074e3167_u0}
noncomputable def _root_.«Geo0701».«WeylDivergence».«weylDerivative» : _root_.«Geo0701».«WeylDivergence».«Specs».«weylDerivativeType».{v8_closure_696c9e23074e3167_u0} :=
  @_root_.«Geo0701».«WeylDivergence».«weylDerivative_conditional».{v8_closure_696c9e23074e3167_u0}
theorem _root_.«Geo0701».«WeylDivergence».«weylDerivative_eq_sub» : _root_.«Geo0701».«WeylDivergence».«Specs».«weylDerivative_eq_subType».{v8_closure_696c9e23074e3167_u0} :=
  @_root_.«Geo0701».«WeylDivergence».«weylDerivative_eq_sub_conditional».{v8_closure_696c9e23074e3167_u0}
theorem _root_.«Geo0701».«WeylDivergence».«weylDerivative_rule» : _root_.«Geo0701».«WeylDivergence».«Specs».«weylDerivative_ruleType».{v8_closure_696c9e23074e3167_u0} :=
  @_root_.«Geo0701».«WeylDivergence».«weylDerivative_rule_conditional».{v8_closure_696c9e23074e3167_u0}
noncomputable def _root_.«Geo0701».«WeylDivergence».«weylDivergence» : _root_.«Geo0701».«WeylDivergence».«Specs».«weylDivergenceType».{v8_closure_696c9e23074e3167_u0} :=
  @_root_.«Geo0701».«WeylDivergence».«weylDivergence_conditional».{v8_closure_696c9e23074e3167_u0}
theorem _root_.«Geo0701».«WeylDivergence».«weyl_divergence» : _root_.«Geo0701».«WeylDivergence».«Specs».«weyl_divergenceType».{v8_closure_696c9e23074e3167_u0} :=
  @_root_.«Geo0701».«WeylDivergence».«weyl_divergence_conditional».{v8_closure_696c9e23074e3167_u0} (@_root_.«Geo0701».«PseudoBianchiContractions».«contracted_bianchi».{v8_closure_696c9e23074e3167_u0}) (@_root_.«Geo0701».«PseudoBianchiContractions».«curvature_divergence».{v8_closure_696c9e23074e3167_u0})
theorem _root_.«Geo0701».«WeylDivergence».«weyl_smooth» : _root_.«Geo0701».«WeylDivergence».«Specs».«weyl_smoothType».{v8_closure_696c9e23074e3167_u0} :=
  @_root_.«Geo0701».«WeylDivergence».«weyl_smooth_conditional».{v8_closure_696c9e23074e3167_u0}
