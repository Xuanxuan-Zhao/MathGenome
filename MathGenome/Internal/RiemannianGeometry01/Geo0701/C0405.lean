import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0405
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OppositeSideComparison
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelTriangle
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelSideEquation
import MathGenome.Internal.RiemannianGeometry01.Geo0701.AngleComparison
import Mathlib.Tactic.FinCases

import MathGenome.Internal.RiemannianGeometry01.Geo0701.OppositeSideComparison
set_option autoImplicit false

namespace Geo0701.C0405

open Set SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.CompleteExponentialData P202.GeodesicData P202.SpaceFormData
  P202.HyperboloidData P202.ModelPolarData P202.ConstantCurvaturePolarData
open P202.Geometry
open CompleteExponentialMinimizers (lengthDistance_nonneg lengthDistance_comm lengthDistance_triangle)
open Specs.Geo0701 Specs.Geo0701.TriangleData Specs.Geo0701.C0405
open scoped ENNReal

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)}

private theorem reverse_length {p q : M} (s : Side g C p q) :
    s.reverse.length = s.length :=
  lengthDistance_comm g q p

private theorem index_cycle (i : Fin 3) : (i + 1) + 2 = i := by
  fin_cases i <;> decide

private theorem opposite_length (T : Triangle g C) (i : Fin 3) :
    lengthDistance g (T.vertex i) (T.vertex ((i + 1) + 1)) = (T.side (i + 2)).length := by
  have h₁ : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
  have h₂ : (i + 2) + 1 = i := by fin_cases i <;> decide
  unfold Side.length
  rw [h₁, h₂, lengthDistance_comm]

private theorem cyclic_perimeter (T : Triangle g C) (i : Fin 3) :
    (T.side i).length + (T.side (i + 1)).length + (T.side (i + 2)).length = T.perimeter := by
  fin_cases i
  · rfl
  · change (T.side 1).length + (T.side 2).length + (T.side 0).length = T.perimeter
    unfold Triangle.perimeter
    ring
  · change (T.side 2).length + (T.side 0).length + (T.side 1).length = T.perimeter
    unfold Triangle.perimeter
    ring

private theorem admissible [ConnectedSpace M] (T : Triangle g C) (k : ℝ)
    (hper : 0 < k → T.perimeter < 2 * (Real.pi / Real.sqrt k)) :
    Specs.Geo0701.ModelTriangle.AdmissibleLengths k
      (T.side 0).length (T.side 2).length (T.side 1).length := by
  let p := T.vertex 0
  let x := T.vertex 1
  let y := T.vertex 2
  change 0 ≤ lengthDistance g p x ∧ 0 ≤ lengthDistance g y p ∧
    0 ≤ lengthDistance g x y ∧
    lengthDistance g p x ≤ lengthDistance g y p + lengthDistance g x y ∧
    lengthDistance g y p ≤ lengthDistance g p x + lengthDistance g x y ∧
    lengthDistance g x y ≤ lengthDistance g p x + lengthDistance g y p ∧ _
  refine ⟨lengthDistance_nonneg g p x, lengthDistance_nonneg g y p,
    lengthDistance_nonneg g x y, ?_, ?_, ?_, ?_⟩
  · simpa only [lengthDistance_comm g p y, lengthDistance_comm g y x] using
      lengthDistance_triangle g p y x
  · simpa only [lengthDistance_comm g y x, lengthDistance_comm g x p, add_comm] using
      lengthDistance_triangle g y x p
  · simpa only [lengthDistance_comm g x p, lengthDistance_comm g p y] using
      lengthDistance_triangle g x p y
  · intro hk
    have hb := div_pos Real.pi_pos (Real.sqrt_pos.mpr hk)
    rw [ModelFunctions.bValue, P202.PolarIntegrationData.rho, ite_eq_left hk,
      ENNReal.toReal_ofReal hb.le]
    have h := hper hk
    unfold Triangle.perimeter at h
    linarith

private theorem half_perimeter_bound (T : Triangle g C) (k : ℝ)
    (hper : 0 < k → T.perimeter < 2 * (Real.pi / Real.sqrt k)) :
    ENNReal.ofReal (T.perimeter / 2) < ModelFunctions.bValue k := by
  unfold ModelFunctions.bValue P202.PolarIntegrationData.rho
  split_ifs with hk
  · exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hk))).mpr
      (by linarith [hper hk])
  · exact ENNReal.ofReal_lt_top

private theorem compare_on_model [ConnectedSpace M] {N : Type} [TopologicalSpace N]
    [ConnectedSpace N] {S' : SmoothManifold 2 .euclidean N}
    {g' : RiemannianMetric S'} {C' : Connection (tangentBundle S')}
    (hn : 2 ≤ n) (hc : LengthMetricComplete g) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R) (k : ℝ)
    (hK : ∀ (x : M) (X Y : TangentSpace S x) (h : LinearIndependent ℝ ![X, Y]),
      k ≤ sectionalCurvature g R x X Y h)
    (T : Triangle g C) (hper : 0 < k → T.perimeter < 2 * (Real.pi / Real.sqrt k))
    (hgeometry : Specs.Geo0701.ModelTriangle.TriangleGeometry k g' C')
    (hequation : Specs.Geo0701.ModelSideEquation.SideEquation k g' C')
    (hcomparison : Specs.Geo0701.OppositeSideComparison.Comparison.{u, 0} k g' C') :
    OnModel g' C' T := by
  classical
  let p : N := Classical.choice (inferInstance : Nonempty N)
  obtain ⟨hb₀, hb₂, hb₁, T₀, _, h₀, h₁, h₂⟩ :=
    hgeometry.2.1 p (T.side 0).length (T.side 2).length (T.side 1).length
      (admissible T k hper)
  refine ⟨⟨T₀, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂.symm
  intro T' hmatch
  have hdist (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 (T.side i).length) :=
    hcomparison hn g hc C hC R hR hK T T' hmatch hper i t ht
  refine ⟨hdist, ?_⟩
  choose I q hq using GeodesicIVP.maximal_exists S g C hC
  let F : CurveFamily (Phase S) := ⟨I, q⟩
  have hF : IsMaximalFamily S C F := hq
  have hbound (i : Fin 3) : ENNReal.ofReal (T'.side i).length < ModelFunctions.bValue k := by
    rw [← hmatch i]
    fin_cases i
    · exact hb₀
    · exact hb₁
    · exact hb₂
  intro i s r s' r' hs hr
  have hsEq : s.length = s'.length :=
    (reverse_length (T.side i)).trans ((hmatch i).trans (reverse_length (T'.side i)).symm)
  have hrEq : r.length = r'.length := hmatch (i + 1)
  have hs' : 0 < s'.length := hsEq ▸ hs
  have hr' : 0 < r'.length := hrEq ▸ hr
  refine ⟨hs', hr', ?_⟩
  intro β e
  have heEq : lengthDistance g (T.vertex i) (T.vertex ((i + 1) + 1)) = e :=
    (opposite_length T i).trans ((hmatch (i + 2)).trans (opposite_length T' i).symm)
  have hperEq : s.length + r.length +
      lengthDistance g (T.vertex i) (T.vertex ((i + 1) + 1)) = T.perimeter := by
    rw [show s.length = (T.side i).length from reverse_length _, opposite_length]
    exact cyclic_perimeter T i
  refine ⟨Geo0701.AngleComparison.angle_comparison g g' k hn hc C C' hC R hR hK
    F hF hequation s r s' r' hsEq hrEq heEq ?_ hs hr hs' hr' ?_, ?_⟩
  · rw [hperEq]
    exact half_perimeter_bound T k hper
  · intro t ht
    simpa only [index_cycle] using (hdist (i + 1) t ht).1
  · exact hgeometry.2.2 _ _ _ s' r' hs' hr'
      (by rw [show s'.length = (T'.side i).length from reverse_length _]; exact hbound i)
      (hbound (i + 1))

theorem toponogov_conditional
    (he : Specs.Geo0701.OppositeSideComparison.euclideanType.{u})
    (hs : Specs.Geo0701.OppositeSideComparison.sphericalType.{u})
    (hh : Specs.Geo0701.OppositeSideComparison.hyperbolicType.{u}) :
    toponogovType.{u} := by
  intro n M _ _ hn S g hc C hC R hR k hK T hper
  obtain ⟨⟨G, hG, hGeom⟩, hSphere, hHyperbolic⟩ := Geo0701.ModelTriangle.models
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    let : ConnectedSpace (E 2) := hG.1
    exact ⟨G, hG, compare_on_model hn hc hC R hR 0 hK T hper hGeom
      (Geo0701.ModelSideEquation.euclidean 2 le_rfl G hG) (he G hG)⟩
  · intro hk
    obtain ⟨A, B, hB, hGeom, hCurv⟩ := hSphere k hk
    let : ConnectedSpace (Sphere 2 (Real.sqrt k)⁻¹) := hB.1
    exact ⟨A, B, hB, hCurv, compare_on_model hn hc hC R hR k hK T hper hGeom
      (Geo0701.ModelSideEquation.spherical 2 le_rfl k hk A B hB) (hs k hk A B hB)⟩
  · intro hk
    obtain ⟨S', g', C', hS', hg', hC', hConn, hSimply, hc', hGeom, hCurv⟩ := hHyperbolic k hk
    let : ConnectedSpace (Hyperboloid 2 (Real.sqrt (-k))⁻¹) := hConn
    exact ⟨S', g', C', hS', hg', hC', hConn, hSimply, hc', hCurv,
      compare_on_model hn hc hC R hR k hK T hper hGeom
        (Geo0701.ModelSideEquation.hyperbolic 2 le_rfl k hk S' g' C' hS' hg' hC')
        (hh k hk S' g' C' hS' hg' hC')⟩

end Geo0701.C0405

universe v8_closure_cdbfe1908605e982_u0
theorem _root_.«Geo0701».«C0405».«toponogov» : _root_.«Specs».«Geo0701».«C0405».«toponogovType».{v8_closure_cdbfe1908605e982_u0} :=
  @_root_.«Geo0701».«C0405».«toponogov_conditional».{v8_closure_cdbfe1908605e982_u0} (@_root_.«Geo0701».«OppositeSideComparison».«euclidean».{v8_closure_cdbfe1908605e982_u0}) (@_root_.«Geo0701».«OppositeSideComparison».«spherical».{v8_closure_cdbfe1908605e982_u0}) (@_root_.«Geo0701».«OppositeSideComparison».«hyperbolic».{v8_closure_cdbfe1908605e982_u0})
