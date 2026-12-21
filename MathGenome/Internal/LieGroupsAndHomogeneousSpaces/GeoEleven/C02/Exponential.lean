import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.OneParameter

open Set
open scoped Manifold ContDiff
open SmoothManifolds.MaximalFlowData

set_option linter.overlappingInstances false

namespace GeoEleven.Exponential

open _root_.Specs.GeoEleven.Exponential
open _root_.Specs.GeoEleven.OneParameter (HasInitialVelocity)

noncomputable abbrev gamma : gammaType := @gammaValue
noncomputable abbrev exp : expType := @expValue

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "GI" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

theorem gamma_hasInitialVelocity (X : TangentSpace GI (1 : G)) :
    HasInitialVelocity X (gamma X) := by
  exact Classical.epsilon_spec (OneParameter.existsUnique X).exists

theorem gamma_unique (X : TangentSpace GI (1 : G)) (γ : ℝ → G)
    (hγ : HasInitialVelocity X γ) : γ = gamma X := by
  obtain ⟨η, _, hη⟩ := OneParameter.existsUnique X
  exact (hη γ hγ).trans (hη (gamma X) (gamma_hasInitialVelocity X)).symm

local instance productChartedSpace : ChartedSpace (E × E) (E × G) :=
  prodChartedSpace E E E G

local instance productIsManifold : IsManifold 𝓘(ℝ, E × E) ∞ (E × G) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold ((GI).prod GI) ∞ (E × G))

private noncomputable def parameterField (p : E × G) : TangentSpace 𝓘(ℝ, E × E) p :=
  (0, mfderiv GI GI (p.2 * ·) (1 : G) p.1)

private theorem parameterField_smooth :
    _root_.Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E × E)
      (parameterField (E := E) (G := G)) := by
  have hZero : ContMDiff ((GI).prod GI) (GI).tangent ∞
      (fun p : E × G => Bundle.zeroSection E (TangentSpace GI : E → Type _) p.1) :=
    (Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_fst
  have hExtended := GeoEleven.contMDiff_leftInvariantExtension (E := E) (G := G)
  have hSection := (contMDiff_equivTangentBundleProd_symm (I := GI) (I' := GI)
    (M := E) (M' := G)).comp (hZero.prodMk hExtended)
  let SmoothSection (K : ModelWithCorners ℝ (E × E) (E × E)) : Prop :=
    ∀ [IsManifold K 1 (E × G)], ContMDiff K K.tangent ∞ (fun p : E × G =>
      (⟨p, (0, mfderiv GI GI (p.2 * ·) (1 : G) p.1)⟩ : TangentBundle K (E × G)))
  have hSelf : SmoothSection 𝓘(ℝ, E × E) := by
    rw [modelWithCornersSelf_prod]
    intro
    exact hSection
  exact hSelf

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
    [IsManifold GI ∞ G] [LieGroup GI ∞ G] in
private theorem lift_integralCurve (X : E) (γ : ℝ → G)
    (hγ : IsMIntegralCurve (I := GI) γ
      (fun g => mfderiv GI GI (g * ·) (1 : G) X)) :
    IsMIntegralCurve (I := 𝓘(ℝ, E × E)) (fun t => (X, γ t)) parameterField := by
  intro t
  have hConst : HasMFDerivAt R GI (fun _ : ℝ => X) t 0 := hasMFDerivAt_const X t
  have hPair := hConst.prodMk (hγ t)
  rw [modelWithCornersSelf_prod]
  apply hPair.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  let s : ℝ := r
  let w : E := mfderiv GI GI (γ t * ·) (1 : G) X
  change ((0 : E), s • w) = s • ((0 : E), w)
  simp

private def wholeTime : D13Unified.OpenTimeInterval :=
  ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩

private theorem parameterField_complete :
    _root_.Specs.GeoEleven.Fields.CompleteFieldValue 𝓘(ℝ, E × E)
      (parameterField (E := E) (G := G)) := by
  intro p
  obtain ⟨γ, hZero, hγ⟩ := OneParameter.complete (E := E) (G := G) p.1 p.2
  exact ⟨fun t => (p.1, γ t), by simp only [hZero], lift_integralCurve p.1 γ hγ⟩

theorem contMDiff_gamma :
    ContMDiff ((R).prod GI) GI ∞ (fun p : ℝ × E => gamma (G := G) p.2 p.1) := by
  let J := 𝓘(ℝ, E × E)
  let Y := parameterField (E := E) (G := G)
  obtain ⟨F, hF⟩ := SmoothFlows.maximalFamily_exists Y parameterField_smooth
  have hAll (p : E × G) : (F.interval p).carrier = univ := by
    obtain ⟨γ, hZero, hγ⟩ := parameterField_complete p
    exact Set.eq_univ_of_subset ((hF p).2.2.2 wholeTime γ (mem_univ _) hZero
      (hγ.isMIntegralCurveOn wholeTime.carrier)).1 rfl
  have hFlow := (SmoothFlows.domain_open_smooth Y parameterField_smooth F hF).2
  have hSlice : ContMDiff ((R).prod GI) ((R).prod J) ∞ (fun p : ℝ × E => (p.1, (p.2, (1 : G)))) := by
    dsimp only [J]
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)
  have hEval := hFlow.comp_contMDiff hSlice (fun p => by
    change p.1 ∈ (F.interval (p.2, (1 : G))).carrier
    rw [hAll]
    exact mem_univ _)
  have hProj : ContMDiff J GI ∞ (Prod.snd : E × G → G) := by
    dsimp only [J]
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hEq : (fun p : ℝ × E => gamma (G := G) p.2 p.1) =
      (fun p : ℝ × E => (F.curve (p.2, (1 : G)) p.1).2) := by
    funext p
    have hγ := gamma_hasInitialVelocity (G := G) p.2
    have hLift := lift_integralCurve p.2 _ (OneParameter.homomorphism_integralCurve _ _ hγ)
    have hAgree := ((hF (p.2, (1 : G))).2.2.2 wholeTime (fun t => (p.2, gamma p.2 t))
      (mem_univ _) (by rw [hγ.2.1]) (hLift.isMIntegralCurveOn wholeTime.carrier)).2
    exact (congrArg Prod.snd (hAgree (mem_univ p.1))).symm
  rw [hEq]
  exact hProj.comp hEval

theorem contMDiff_exp : ContMDiff GI GI ∞ (fun X : E => exp (G := G) X) := by
  have hSlice : ContMDiff GI ((R).prod GI) ∞ (fun X : E => ((1 : ℝ), X)) :=
    contMDiff_const.prodMk contMDiff_id
  exact (contMDiff_gamma (G := G)).comp hSlice

theorem gamma_eq_exp_smul (X : TangentSpace GI (1 : G)) (t : ℝ) :
    gamma X t = exp (t • X) := by
  let scale : ℝ → ℝ := fun s => t * s
  have hScale : HasFDerivAt scale (t • (1 : ℝ →L[ℝ] ℝ)) 0 :=
    (hasFDerivAt_id (0 : ℝ)).const_mul t
  have hγ := gamma_hasInitialVelocity X
  have hScaled : HasInitialVelocity (t • X) (gamma X ∘ scale) := by
    refine ⟨hγ.1.comp (by exact (contDiff_const.mul contDiff_id).contMDiff), ?_, ?_, ?_⟩
    · simpa [scale] using hγ.2.1
    · intro a b
      change gamma X (t * (a + b)) = gamma X (t * a) * gamma X (t * b)
      rw [mul_add, hγ.2.2.1]
    · have hDiff := hγ.1.mdifferentiableAt (x := (0 : ℝ)) (by simp)
      have hChain := mfderiv_comp_apply_of_eq (0 : ℝ) hDiff hScale.hasMFDerivAt.mdifferentiableAt
        (mul_zero t) (show TangentSpace R (0 : ℝ) from (1 : ℝ))
      rw [hScale.hasMFDerivAt.mfderiv] at hChain
      change (mfderiv R GI (gamma X ∘ scale) 0 (1 : ℝ) : E) =
        (mfderiv R GI (gamma X) 0 (t • (1 : ℝ)) : E) at hChain
      exact hChain.trans ((map_smul (mfderiv R GI (gamma X) 0) t (1 : ℝ)).trans
        (congrArg (fun v : E => t • v) hγ.2.2.2))
  simpa [scale, exp, expValue] using congrFun (gamma_unique _ _ hScaled) (1 : ℝ)

theorem exp_zero : exp (0 : TangentSpace GI (1 : G)) = 1 := by
  simpa only [zero_smul] using (gamma_eq_exp_smul (0 : TangentSpace GI (1 : G)) 0).symm.trans
    (gamma_hasInitialVelocity (0 : TangentSpace GI (1 : G))).2.1

theorem exp_neg (X : TangentSpace GI (1 : G)) : exp (-X) = (exp X)⁻¹ := by
  have h := (gamma_hasInitialVelocity X).2.2.1 (-1) 1
  rw [neg_add_cancel, (gamma_hasInitialVelocity X).2.1] at h
  rw [← neg_one_smul ℝ X, ← gamma_eq_exp_smul]
  exact eq_inv_of_mul_eq_one_left h.symm

theorem exp_int_smul (X : TangentSpace GI (1 : G)) (n : ℤ) :
    exp ((n : ℝ) • X) = exp X ^ n := by
  let γ : Multiplicative ℝ →* G :=
    { toFun := fun t => gamma X t.toAdd
      map_one' := (gamma_hasInitialVelocity X).2.1
      map_mul' := fun s t => (gamma_hasInitialVelocity X).2.2.1 s.toAdd t.toAdd }
  rw [← gamma_eq_exp_smul]
  have h := map_zpow γ (Multiplicative.ofAdd 1) n
  rw [← ofAdd_zsmul] at h
  change gamma X (n • (1 : ℝ)) = exp X ^ n at h
  simpa [← Int.cast_smul_eq_zsmul ℝ] using h

end
end GeoEleven.Exponential
