import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.OneParameter
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.SmoothFlows
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.GenomeGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LeftInvariant
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.LeftInvariantCompleteness

open Set
open scoped Manifold ContDiff
open SmoothManifolds.MaximalFlowData

namespace GeoEleven.OneParameter

open Specs.GeoEleven.OneParameter

local notation "R" => 𝓘(ℝ, ℝ)

set_option maxHeartbeats 800000 in
theorem maximal_leftInvariant : maximal_leftInvariantType := by
  intro E G _ _ _ _ _ _ _ _ _ _ X hX hInv F hF
  let I := 𝓘(ℝ, E)
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, A, hS, _, _⟩ := GenomeGroup.toGenome (G := G) a
  obtain ⟨B, L, hL, hFields, _⟩ := GenomeSections.sectionComparison.{_, _, 0, 0} a S hS
  obtain ⟨e, he⟩ := hFields.1
  let Y := e ⟨X, hX⟩
  have hY (p : G) : Y.val p = L p (X p) := he ⟨X, hX⟩ p
  have hYInv : SmoothManifolds.LieBracketData.IsLeftInvariant Y := by
    intro g p D hD
    have hLeft : ContMDiff I I ∞ (fun q : G => g * q) := contMDiff_mul_left
    rw [hY, hY]
    exact (GenomeTangent.naturality a a S S hS hS L L hL hL _ hLeft p D hD (X p)).trans
      (congrArg (L (g * p)) (hInv g p))
  have hFY := (SmoothFlows.maximalFamily_iff L hS hL X Y hY F).mp hF
  have hAll := SmoothManifolds.LeftInvariantCompleteness.complete S B A Y hYInv F hFY
  obtain ⟨_, _, hZero, hAdd, hTranslate⟩ :=
    SmoothManifolds.LeftInvariantCompleteness.oneParameter S B A Y hYInv F hFY
  have hSmooth : ContMDiff R I ∞ (F.curve 1) := by
    have hFlow := (SmoothFlows.domain_open_smooth X hX F hF).2
    have hSlice : ContMDiff R (R |>.prod I) ∞ (fun t : ℝ => (t, (1 : G))) :=
      contMDiff_id.prodMk contMDiff_const
    exact hFlow.comp_contMDiff hSlice (fun t => by
      change t ∈ (F.interval (1 : G)).carrier
      rw [hAll]
      exact mem_univ t)
  have hCurve : IsMIntegralCurve (I := I) (F.curve 1) X := by
    apply isMIntegralCurve_iff_isMIntegralCurveOn.mpr
    simpa only [← hAll 1] using (hF 1).2.2.1
  have hVel : mfderiv R I (F.curve 1) 0 (1 : ℝ) = X 1 := by
    rw [(hCurve 0).mfderiv]
    change (1 : ℝ) • X (F.curve 1 0) = X 1
    rw [one_smul]
    exact congrArg (fun g => (X g : E)) hZero
  exact ⟨hAll, ⟨hSmooth, hZero, hAdd, hVel⟩, hTranslate⟩

theorem complete : completeType := by
  intro E G _ _ _ _ _ _ _ _ _ _ v
  let I := 𝓘(ℝ, E)
  let X : ∀ g : G, TangentSpace I g := fun g => mfderiv I I (g * ·) 1 v
  obtain ⟨hX, hInv⟩ := leftInvariantExtension (E := E) v
  obtain ⟨F, hF⟩ := SmoothFlows.maximalFamily_exists X hX
  have hAll := (maximal_leftInvariant X hX hInv F hF).1
  intro g
  refine ⟨F.curve g, (hF g).2.1, isMIntegralCurve_iff_isMIntegralCurveOn.mpr ?_⟩
  change IsMIntegralCurveOn (I := I) (F.curve g) X univ
  rw [← hAll g]
  exact (hF g).2.2.1

theorem homomorphism_integralCurve : homomorphism_integralCurveType := by
  intro E G _ _ _ _ _ _ _ _ _ _ v γ hγ
  let I := 𝓘(ℝ, E)
  obtain ⟨hSmooth, hZero, hAdd, hVel⟩ := hγ
  have hDiff := hSmooth.mdifferentiable (by simp)
  intro t
  let shift : ℝ → ℝ := fun s => t + s
  have hShift : HasFDerivAt shift (1 : ℝ →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).const_add t
  have hShiftM := hShift.hasMFDerivAt
  have hComp : γ ∘ shift = (γ t * ·) ∘ γ := funext (hAdd t)
  have hLeft : MDifferentiableAt I I (γ t * ·) (1 : G) :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
  let hTake (f : ℝ → G) (s : ℝ) : E := mfderiv R I f s (1 : ℝ)
  have hShiftVel : hTake (γ ∘ shift) 0 = hTake γ t := by
    have hChain := mfderiv_comp_apply_of_eq 0 (hDiff t) hShiftM.mdifferentiableAt
      (add_zero t) (show TangentSpace R (0 : ℝ) from (1 : ℝ))
    rw [hShiftM.mfderiv] at hChain
    exact hChain
  have hLeftVel : hTake ((γ t * ·) ∘ γ) 0 = mfderiv I I (γ t * ·) 1 v := by
    have hChain := mfderiv_comp_apply_of_eq 0 hLeft (hDiff 0) hZero
      (show TangentSpace R (0 : ℝ) from (1 : ℝ))
    have hVel' : (mfderiv R I γ 0 (1 : ℝ) : E) = v := hVel
    exact hChain.trans (congrArg (fun w : E => (mfderiv I I (γ t * ·) 1 w : E)) hVel')
  have hAt : hTake γ t = mfderiv I I (γ t * ·) 1 v :=
    hShiftVel.symm.trans ((congrArg (fun f => hTake f 0) hComp).trans hLeftVel)
  apply (hDiff t).hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  let s : ℝ := r
  change (mfderiv R I γ t r : E) = s • (mfderiv I I (γ t * ·) 1 v : E)
  have hScale : (mfderiv R I γ t r : E) = s • hTake γ t := by
    have h := map_smul (mfderiv R I γ t) s (show TangentSpace R t from (1 : ℝ))
    have hArg : s • (1 : ℝ) = s := mul_one s
    exact (congrArg (fun x : ℝ => (mfderiv R I γ t x : E)) hArg).symm.trans h
  exact hScale.trans (congrArg (fun w : E => s • w) hAt)

private def wholeTime : D13Unified.OpenTimeInterval :=
  ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩

theorem existsUnique : existsUniqueType := by
  intro E G _ _ _ _ _ _ _ _ _ _ v
  let I := 𝓘(ℝ, E)
  let X : ∀ g : G, TangentSpace I g := fun g => mfderiv I I (g * ·) 1 v
  obtain ⟨hX, hInv⟩ := leftInvariantExtension (E := E) v
  obtain ⟨F, hF⟩ := SmoothFlows.maximalFamily_exists X hX
  have hOne := (maximal_leftInvariant X hX hInv F hF).2.1
  have hId : X 1 = v := by
    change mfderiv I I ((1 : G) * ·) 1 v = v
    rw [show ((1 : G) * ·) = id from funext one_mul, mfderiv_id]
    rfl
  rw [hId] at hOne
  refine ⟨F.curve 1, hOne, ?_⟩
  intro γ hγ
  have hCurve : IsMIntegralCurve (I := I) γ X := homomorphism_integralCurve v γ hγ
  have hOn := hCurve.isMIntegralCurveOn wholeTime.carrier
  have hAgree := ((hF 1).2.2.2 wholeTime γ (mem_univ _) hγ.2.1 hOn).2
  exact funext fun t => (hAgree (mem_univ t)).symm

end GeoEleven.OneParameter
