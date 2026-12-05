import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormHomotopyOperator
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.HomotopyOperator

/-! The canonical de Rham chain homotopy for a smooth map on the closed cylinder. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Geo06.FormHomotopyOperator

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.DeRhamData SmoothManifolds.HomotopyData
  SmoothManifolds.HomotopyIntegration
open Specs.Geo06.DeRhamComplex Specs.Geo06.FormHomotopyOperator

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

def degreeZero : degreeZeroType.{u} := @degreeZeroValue.{u}

section
variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {F : M × UnitInterval → N}

private theorem cylinder_differential (hF : IsSmoothHomotopy S T F)
    (C : CotangentBundle S) (A : CotangentBundle T)
    (D : HomotopyDifferentials S T F) : IsCylinderDifferential C A D := by
  intro c hc d hd U hU G hG hagree p hp t hq hpU v r
  have hsp := D.spatial_jacobian hF c hc d hd C.tangent.fiberCoordinates
    A.tangent.fiberCoordinates U hU G hG hagree p hp t hq hpU v
  have hvel := D.velocity_jacobian hF c d hd A.tangent.fiberCoordinates
    U hU G hG hagree p hp t hq hpU
  have hsplit (x : Euclidean n) :
      (Fin.snoc x r : Euclidean (n+1)) =
        Fin.snoc x 0 + r • Pi.single (Fin.last n) 1 := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.castSucc_ne_last]
  rw [map_add, map_smul, hsp, hvel, hsplit, map_add, map_smul]

private theorem alpha_eq_smoothPullback (D : HomotopyDifferentials S T F)
    (t : UnitInterval) (ht : IsSmoothMap S T (fun p => F (p,t)))
    {k : ℕ} (ω : Field T k) :
    alpha D ω t = Specs.Geo06.FormPullback.smoothPullbackValue S T (fun p => F (p,t)) ht ω := by
  have h : D.spatial t = Specs.Geo06.TangentDifferential.differentialValue S T
      (fun p => F (p,t)) ht := by
    funext p
    obtain ⟨L, _, hL⟩ := SmoothManifolds.differential_exists S T (fun p => F (p,t)) ht p
    exact (hL _ (D.spatial_correct t p)).trans
      (hL _ (SmoothManifolds.differential_spec S T (fun p => F (p,t)) ht p)).symm
  unfold alpha Specs.Geo06.FormPullback.smoothPullbackValue
  rw [h]

end

theorem homotopy_operator_of_calculi : homotopy_operator_of_calculiType.{u} := by
  intro n m a b M N _ _ S T C B A E K J F hF
  obtain ⟨D, op, hint, hchain, hdecomp⟩ :=
    SmoothManifolds.HomotopyResults.homotopy_operator S T C B A E K.val J.val F hF
  have hα (k : ℕ) (ω : J.val.forms k) :
      JointSmoothCoefficients C k (fun t => alpha D ω.val t) := by
    intro c hc I q
    obtain ⟨U, hU, hqU, G, hG, he⟩ :=
      alpha_coefficients_locally_smooth hF C A D ω.val (E k)
        ((J.val.mem_forms k ω.val).mp ω.property) c hc q
    exact ⟨U, hU, hqU, (fun z => G z I), contDiffOn_pi.mp hG I,
      fun y hy => congrFun (he y hy) I⟩
  have hβ (k : ℕ) (ω : J.val.forms (k+1)) :
      JointSmoothCoefficients C k (fun t => beta C D ω.val t) :=
    beta_jointSmooth hF C A D ω.val (E (k+1))
      ((J.val.mem_forms (k+1) ω.val).mp ω.property)
  let slices := hF.slice_smooth
  let P := fun t => Geo06.DeRhamComplex.pullback K J (fun p => F (p,t)) (slices t)
  refine ⟨{
    slices := slices
    pullback := P
    differential := D
    differential_correct := cylinder_differential hF C A D
    integrate := op
    alpha_eq_pullback := ?_
    alpha_smooth := hα
    alpha_integrable := ?_
    beta_smooth := hβ
    decomposition := hdecomp
    coefficient_integral := hint
    derivative_integral := ?_
    chain := hchain }⟩
  · intro k ω t
    rw [(P t).forms_apply]
    exact alpha_eq_smoothPullback D t (slices t) ω.val
  · intro k ω
    exact jointSmooth_coefficientsIntervalIntegrable C k _ (hα k ω)
  · intro k ω c hc p I
    have hDerivInt := jointSmooth_derivative_coefficientsIntervalIntegrable
      K.val k _ (hβ k ω)
    refine ⟨hDerivInt c hc p I, ?_⟩
    have hop := SmoothManifolds.HomotopyResults.coefficientIntegral_unique K.val J.val D op
      (betaIntegralOperator K.val J.val D hβ) hint
      (betaIntegralOperator_isCoefficientIntegral K.val J.val D hβ)
    change coefficients C (k+1) c hc (K.val.d k (op k ω)).val p I = _
    rw [hop, derivative_betaIntegralOperator K.val J.val D hβ k ω]
    exact coefficients_integralField C (k+1) _ hDerivInt c hc p I

theorem homotopy_operator : homotopy_operatorType.{u} := by
  intro n m a b M N _ _ S T F hF
  obtain ⟨C, B, _⟩ := Geo06.DifferentialForms.exists_formBundles S
  obtain ⟨A, E, _⟩ := Geo06.DifferentialForms.exists_formBundles T
  let K := Geo06.DeRhamComplex.canonicalCalculus C B
  let J := Geo06.DeRhamComplex.canonicalCalculus A E
  exact ⟨C, B, A, E, K, J, homotopy_operator_of_calculi K J F hF⟩

end Geo06.FormHomotopyOperator
