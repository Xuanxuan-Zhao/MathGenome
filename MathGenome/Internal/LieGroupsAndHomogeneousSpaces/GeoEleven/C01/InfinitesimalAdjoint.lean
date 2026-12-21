import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.FlowBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.InfinitesimalAdjoint

open scoped ContDiff Manifold Topology
open Set Filter SmoothManifolds.MaximalFlowData

namespace GeoEleven

open Specs.GeoEleven.InfinitesimalAdjoint

/-- The adjoint homomorphism of the identity tangent Lie algebra. -/
noncomputable def ad : adType := @adValue

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "GI" => 𝓘(ℝ, E)
local notation "RI" => 𝓘(ℝ, ℝ)
local notation "𝔤" => GroupLieAlgebra GI G

open Specs.GeoEleven.SmoothFlows in
set_option backward.isDefEq.respectTransparency false in
/-- The maximal family for a left-invariant field is given by right translations
on the time interval through the identity. -/
private theorem leftInvariantFlow_eq (X : 𝔤)
    {F : CurveFamily G} (hF : MaximalFamily (mulInvariantVectorField X) F) :
    ∀ t ∈ (F.interval 1).carrier, ∀ g : G, F.curve g t = g * F.curve 1 t := by
  intro t ht g
  let V := mulInvariantVectorField X
  have hV : IsLeftInvariant V := (leftInvariantExtension (E := E) X).2
  have hInit : (fun s => g * F.curve 1 s) 0 = g := by
    change g * F.curve 1 0 = g
    rw [(hF 1).2.1, mul_one]
  have hCurve : IsMIntegralCurveOn (I := GI) (fun s => g * F.curve 1 s) V
      (F.interval 1).carrier := by
    intro s hs
    have hγ := ((hF 1).2.2.1 s hs).hasMFDerivAt ((F.interval 1).isOpen.mem_nhds hs)
    have hL : MDifferentiableAt GI GI (g * ·) (F.curve 1 s) :=
      (contMDiff_mul_left (I := GI) (n := ∞)).mdifferentiableAt (by simp)
    have h := hL.hasMFDerivAt.comp s hγ
    have hInv : mfderiv GI GI (g * ·) (F.curve 1 s) (V (F.curve 1 s)) =
        V (g * F.curve 1 s) := hV g (F.curve 1 s)
    refine (h.congr_mfderiv ?_).hasMFDerivWithinAt
    apply ContinuousLinearMap.ext
    intro r
    change mfderiv GI GI (g * ·) (F.curve 1 s) ((show ℝ from r) • V (F.curve 1 s)) =
      (show ℝ from r) • V (g * F.curve 1 s)
    rw [map_smul, hInv]
  exact ((hF g).2.2.2 (F.interval 1) _ (hF 1).1 hInit hCurve).2 ht

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] in
set_option backward.isDefEq.respectTransparency false in
private theorem adjointLinear_eq_pullback (g : G) (Y : 𝔤) :
    adjointLinear (E := E) g Y =
      (show E from mfderiv GI GI (· * g⁻¹) g (mulInvariantVectorField Y g)) := by
  have hL : MDifferentiableAt GI GI (g * ·) (1 : G) :=
    (contMDiff_mul_left (I := GI) (n := ∞)).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt GI GI (· * g⁻¹) g :=
    (contMDiff_mul_right (I := GI) (n := ∞)).mdifferentiableAt (by simp)
  exact mfderiv_comp_apply_of_eq (I := GI) (I' := GI) (I'' := GI) (1 : G)
    hR hL (mul_one g) Y

set_option backward.isDefEq.respectTransparency false in
private theorem adjointLinear_differential (X Y : 𝔤) :
    (show E →L[ℝ] E from mfderiv GI 𝓘(ℝ, E →L[ℝ] E)
      (adjointLinear (E := E) (G := G)) (1 : G) X) Y =
    (show E from (⁅X, Y⁆ : 𝔤)) := by
  let V := mulInvariantVectorField X
  let W := mulInvariantVectorField Y
  have hV := (leftInvariantExtension (E := E) X).1
  have hW := (leftInvariantExtension (E := E) Y).1
  obtain ⟨F, hF⟩ := SmoothFlows.maximalFamily_exists V hV
  let γ := F.curve (1 : G)
  have hγ0 : γ 0 = 1 := (hF 1).2.1
  have ht0 : (0 : ℝ) ∈ (F.interval 1).carrier := (hF 1).1
  have hγ : HasMFDerivAt RI GI γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ 0))) :=
    ((hF 1).2.2.1 0 ht0).hasMFDerivAt ((F.interval 1).isOpen.mem_nhds ht0)
  have hX : V (γ 0) = (show E from X) := by
    rw [hγ0]
    change mfderiv GI GI ((1 : G) * ·) (1 : G) X = _
    rw [show ((1 : G) * ·) = id from funext one_mul, mfderiv_id]
    rfl
  have hPull := FlowBracket.derivative_zero V W hV hW F hF (1 : G)
  dsimp only at hPull
  rw [mfderiv_extChartAt_self] at hPull
  change HasDerivAt
    (fun t => (show E from mfderiv GI GI (fun q => F.curve q (-t)) (γ t) (W (γ t))))
    (show E from (⁅X, Y⁆ : 𝔤)) 0 at hPull
  have hAgree : (fun t => adjointLinear (E := E) (γ t) Y) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => mfderiv GI GI (fun q => F.curve q (-t)) (γ t) (W (γ t))) := by
    have hTime : (F.interval 1).carrier ∈ 𝓝 (0 : ℝ) := (F.interval 1).isOpen.mem_nhds ht0
    have hNeg : ∀ᶠ t : ℝ in 𝓝 0, -t ∈ (F.interval 1).carrier := by
      have hNegAt : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
      exact hNegAt.eventually hTime
    filter_upwards [hTime, hNeg] with t ht hn
    have hRt : (fun q => F.curve q (-t)) = (· * γ (-t)) :=
      funext (leftInvariantFlow_eq X hF (-t) hn)
    obtain ⟨_, hLaw⟩ := SmoothFlows.lifespan_flow_law V hV F hF (1 : G) t ht
    have hReturn : F.curve (γ t) (-t) = 1 := by
      simpa only [add_neg_cancel, hγ0, γ] using hLaw (-t) (by simpa only [add_neg_cancel] using ht0)
    have hInv : γ (-t) = (γ t)⁻¹ := by
      have hMul : γ t * γ (-t) = 1 := (congrFun hRt (γ t)).symm.trans hReturn
      exact eq_inv_of_mul_eq_one_right hMul
    rw [hRt, hInv]
    exact adjointLinear_eq_pullback (γ t) Y
  have hBracket : HasDerivAt (fun t => adjointLinear (E := E) (γ t) Y)
      (show E from (⁅X, Y⁆ : 𝔤)) 0 := by
    exact (hPull.congr_of_eventuallyEq hAgree)
  let A := adjointLinear (E := E) (G := G)
  let J := 𝓘(ℝ, E →L[ℝ] E)
  have hA : MDifferentiableAt GI J A (γ 0) :=
    contMDiff_adjointLinear.mdifferentiableAt (by simp)
  have hDeriv : HasFDerivAt (fun t => A (γ t))
      (show ℝ →L[ℝ] (E →L[ℝ] E) from
        (mfderiv GI J A (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ 0)))) 0 :=
    (hA.hasMFDerivAt.comp 0 hγ).hasFDerivAt
  have hDeriv' : HasDerivAt (fun t => A (γ t))
      (mfderiv GI J A (γ 0) (V (γ 0))) 0 := by
    refine hDeriv.hasDerivAt.congr_deriv ?_
    change (show E →L[ℝ] (E →L[ℝ] E) from mfderiv GI J A (γ 0))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from V (γ 0)) 1) = _
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    rfl
  rw [hX, hγ0] at hDeriv'
  exact ((hDeriv'.clm_apply (hasDerivAt_const 0 (show E from Y))).congr_deriv
    (by simp; rfl)).unique hBracket

end

set_option backward.isDefEq.respectTransparency false in
theorem adjointDifferential_eq_ad : adjointDifferential_eq_adType := by
  intro E G _ _ _ _ _ _ _ _ _ _ J A hA X Y
  let I := 𝓘(ℝ, E)
  let R := E →L[ℝ] E
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hEq : A = adjoint (E := E) := by
    ext g : 1
    exact Units.ext (hA g)
  subst A
  have hD : (show R →L[ℝ] R from mfderiv J J (Units.val : Rˣ → R) (1 : Rˣ)) =
      ContinuousLinearMap.id ℝ R := by
    change (show R →L[ℝ] R from mfderiv J J (extChartAt J (1 : Rˣ)) (1 : Rˣ)) = _
    exact mfderiv_extChartAt_self
  have h := mfderiv_comp_apply_of_eq (I := I) (I' := J) (I'' := J) (1 : G)
    ((Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_adjoint (E := E) (G := G)).mdifferentiableAt (by simp))
    (adjoint (E := E) (G := G)).map_one X
  change (show R from mfderiv I J (adjointLinear (E := E) (G := G)) (1 : G) X) =
    (show R →L[ℝ] R from mfderiv J J (Units.val : Rˣ → R) (1 : Rˣ))
      (show R from mfderiv I J (adjoint (E := E)) (1 : G) X) at h
  rw [hD, ContinuousLinearMap.id_apply] at h
  exact (congrArg (fun L : R => L Y) h.symm).trans (adjointLinear_differential X Y)

end GeoEleven
