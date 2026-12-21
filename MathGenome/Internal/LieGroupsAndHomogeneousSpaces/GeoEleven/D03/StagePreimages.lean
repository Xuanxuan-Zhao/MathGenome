import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.StagePreimages

namespace GeoEleven.D03

open AN06.Groups (UnitaryRepresentation)
open AN06.Groups.Haar (compactHaar compactHaar_measurePreserving_mul_left)
open MeasureTheory BochnerTranslations
open Specs.GeoEleven.D03.StageIsometry (stageSlice)
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 1200000 in
/-- A finite family of continuous inner covariant slices has a continuous
preimage after averaging over the outer subgroup. -/
theorem stageTest_preimage : Specs.GeoEleven.D03.StagePreimages.stageTest_preimageType := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ H K hHK hH hK σ n b a
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let τ := transportToSubgroupOf hHK σ
  let W : Type _ := inducedSubspace (H.subgroupOf K) τ
  let ρ := inducedLeft τ
  let A := stageTest τ b a
  let B : C(G, W) := (toContinuousMap (continuousInducedToL2 τ)).comp A
  have hA : Continuous (fun p : G × K => (A p.1 : C(K, V)) p.2) :=
    (stageTest_apply τ b a).2
  let D : K → C(G, V) := fun r =>
    ⟨fun x => (A (x * (r : G)) : C(K, V)) r⁻¹,
      hA.comp ((continuous_id.mul continuous_const).prodMk continuous_const)⟩
  have hD : Continuous D := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hA.comp ((continuous_snd.mul (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_fst.inv)
  let F : C(G, V) := ∫ r, D r ∂compactHaar K
  have hF (x : G) : F x =
      ∫ r : K, (A (x * (r : G)) : C(K, V)) r⁻¹ ∂compactHaar K :=
    ContinuousMap.integral_apply
      (hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace D)) x
  let S : G → K → C(K, V) := fun g k =>
    (A (g * (k : G)) : C(K, V)).comp ⟨fun u => k⁻¹ * u, continuous_const.mul continuous_id⟩
  have hS (g : G) : Continuous (S g) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hA.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_fst.inv.mul continuous_snd))
  have hi (g : G) : Integrable (S g) (compactHaar K) :=
    (hS g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs (g : G) (u : K) : F (g * (u : G)) =
      ∫ k : K, (A (g * (k : G)) : C(K, V)) (k⁻¹ * u) ∂compactHaar K := by
    rw [hF]
    let q : K → V := fun k => (S g k) u
    calc
      _ = ∫ r : K, q (u * r) ∂compactHaar K := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        change (A ((g * (u : G)) * (r : G)) : C(K, V)) r⁻¹ =
          (A (g * ((u * r : K) : G)) : C(K, V)) ((u * r)⁻¹ * u)
        rw [Subgroup.coe_mul, mul_assoc, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      _ = ∫ k : K, q k ∂compactHaar K :=
        (compactHaar_measurePreserving_mul_left K u).integral_comp
          (Homeomorph.mulLeft u).toMeasurableEquiv.measurableEmbedding q
  have hcov : F ∈ continuousInducedSubspace H σ := by
    intro h x
    let e := Subgroup.subgroupOfContinuousMulEquivOfLe hHK
    let j := e.symm h
    change F (x * ((j : K) : G)) = σ h⁻¹ (F x)
    rw [hs, hF]
    calc
      _ = ∫ k : K, σ h⁻¹ (S x k 1) ∂compactHaar K := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        have hj := (A (x * (k : G))).property j k⁻¹
        change (A (x * (k : G)) : C(K, V)) (k⁻¹ * (j : K)) =
          σ (e j⁻¹) ((A (x * (k : G)) : C(K, V)) k⁻¹) at hj
        rw [map_inv, show e j = h from e.apply_symm_apply h] at hj
        simpa [S] using hj
      _ = σ h⁻¹ (∫ k : K, S x k 1 ∂compactHaar K) :=
        (σ h⁻¹).toContinuousLinearEquiv.integral_comp_comm (fun k : K => S x k 1)
      _ = _ := by
        apply congrArg (fun v : V => σ h⁻¹ v)
        exact integral_congr_ae (Filter.Eventually.of_forall fun k => by simp [S])
  let f : continuousInducedSubspace H σ := ⟨F, hcov⟩
  have hslice (g : G) : stageSlice (K := K) F g = ∫ k, S g k ∂compactHaar K := by
    ext u
    exact (hs g u).trans (ContinuousMap.integral_apply (hi g) u).symm
  have horbit (g : G) :
      Integrable (fun k : K => ρ k (B (g * (k : G)))) (compactHaar K) := by
    change Integrable (fun k : K => twistedRightContinuous ρ B k g) (compactHaar K)
    exact ((ContinuousMap.evalCLM ℂ g).continuous.comp
      (continuous_twistedRightContinuous ρ B)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hstage (g : G) : (stageContinuous hHK σ f : C(G, W)) g =
      ∫ k : K, ρ k (B (g * (k : G))) ∂compactHaar K := by
    apply Subtype.ext
    rw [stageContinuous_apply, hslice g]
    calc
      _ = ∫ k, continuousToL2 K V (S g k) ∂compactHaar K :=
        ((continuousToL2 K V).integral_comp_comm (hi g)).symm
      _ = ∫ k : K, (ρ k (B (g * (k : G))) : HaarL2 K V) ∂compactHaar K := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change continuousToL2 K V (S g k) =
          leftRegular k (continuousToL2 K V (A (g * (k : G)) : C(K, V)))
        exact (leftRegular_continuousToL2 k _).symm
      _ = _ := (inducedSubspace (H.subgroupOf K) τ).subtypeL.integral_comp_comm (horbit g)
  have hfamily : (stageContinuous hHK σ f : C(G, W)) = continuousInductionAverage ρ B := by
    apply ContinuousMap.ext
    intro g
    exact (hstage g).trans (continuousInductionAverage_apply ρ B g).symm
  refine ⟨f, hF, hs, hstage, ?_⟩
  change (stageLinearIsometry hHK σ hH (continuousInducedToL2 σ f) : HaarL2 G W) = _
  rw [stageLinearIsometry_apply, continuousInducedToL2_coe, hfamily]
  exact continuousToL2_continuousInductionAverage ρ B

end

end GeoEleven.D03
