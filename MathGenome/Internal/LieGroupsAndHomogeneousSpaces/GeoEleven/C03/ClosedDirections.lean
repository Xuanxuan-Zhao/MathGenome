import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedDirections
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace GeoEleven.ClosedDirections

open Specs.GeoEleven.ClosedDirections
open Exponential (exp gamma)

set_option linter.overlappingInstances false

/-- The directions whose one-parameter subgroups are contained in `H`. -/
abbrev directions {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] (H : Subgroup G) :
    Set (GroupLieAlgebra 𝓘(ℝ, E) G) := directionsValue H

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "𝔤" => GroupLieAlgebra I G

/-- Conjugation by an element of `H` preserves its exponential directions. -/
theorem adjoint_mem_directions : adjoint_mem_directionsType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H h hh X hX t
  let c : G →* G := (MulAut.conj h).toMonoidHom
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hmap := Exponential.map_exp (E := E) (F := E) c hc (t • X)
  change c (exp (t • X)) = exp (groupHomDifferential (E := E) (F := E) c (t • X)) at hmap
  rw [groupHomDifferential_apply] at hmap
  change c (exp (t • X)) = exp (E := E) (adjointLinear (E := E) h (t • X)) at hmap
  have hsmul := (adjointLinear (E := E) h).map_smul t (show E from X)
  erw [hsmul] at hmap
  change exp (E := E) (t • adjointLinear (E := E) h X) ∈ H
  erw [← hmap]
  exact H.mul_mem (H.mul_mem hh (hX t)) (H.inv_mem hh)

private theorem isClosed_directions (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    IsClosed (directions (E := E) H) := by
  have heq : directions (E := E) H =
      ⋂ t : ℝ, (fun X : E => exp (G := G) (t • X)) ⁻¹' (H : Set G) := by
    ext X
    erw [Set.mem_iInter]
    rfl
  rw [heq]
  exact isClosed_iInter fun t =>
    hH.preimage ((Exponential.contMDiff_exp (E := E) (G := G)).continuous.comp
      (continuous_const_smul t))

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold I ∞ G] [LieGroup I ∞ G] in
private theorem smul_mem_directions {H : Subgroup G} {X : 𝔤}
    (hX : X ∈ directions H) (a : ℝ) : a • X ∈ directions H := by
  intro t
  rw [smul_smul]
  exact hX (t * a)

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [IsManifold I ∞ G] in
private theorem mfderiv_mul_at_one (X Y : 𝔤) :
    mfderiv ((I).prod I) I (fun p : G × G => p.1 * p.2) (1, 1) ((show E from X), (show E from Y)) =
      (show E from X + Y) := by
  have hm := (contMDiff_mul I ∞).mdifferentiableAt (x := ((1 : G), (1 : G))) (by simp)
  erw [mfderiv_prod_eq_add_apply hm]
  have hR : (fun z : G => z * 1) = id := funext mul_one
  have hL : (fun z : G => 1 * z) = id := funext one_mul
  erw [hR, hL, mfderiv_id]
  rfl

private theorem product_log_hasDerivAt (X Y : 𝔤)
    (d : PartialDiffeomorph I I E G ∞) (hd : (1 : G) ∈ d.target)
    (hlog : mfderiv I I d.symm (1 : G) = ContinuousLinearMap.id ℝ E) :
    HasDerivAt (fun s : ℝ => d.symm (gamma X s * gamma Y s)) (X + Y) 0 := by
  obtain ⟨hXs, hX0, _, hXv⟩ := Exponential.gamma_hasInitialVelocity X
  obtain ⟨hYs, hY0, _, hYv⟩ := Exponential.gamma_hasInitialVelocity Y
  have hX : MDifferentiableAt R I (gamma X) 0 := hXs.mdifferentiableAt (by simp)
  have hY : MDifferentiableAt R I (gamma Y) 0 := hYs.mdifferentiableAt (by simp)
  let p : ℝ → G × G := fun s => (gamma X s, gamma Y s)
  let m : G × G → G := fun z => z.1 * z.2
  have hp0 : p 0 = (1, 1) := by simp [p, hX0, hY0]
  have hm : MDifferentiableAt ((I).prod I) I m (1, 1) :=
    (contMDiff_mul I ∞).mdifferentiableAt (by simp)
  have hv := mfderiv_comp_apply_of_eq 0 hm (hX.prodMk hY) hp0 (1 : ℝ)
  rw [mfderiv_prodMk hX hY] at hv
  change mfderiv R I (m ∘ p) 0 (1 : ℝ) =
    mfderiv ((I).prod I) I m (1, 1)
      (mfderiv R I (gamma X) 0 (1 : ℝ), mfderiv R I (gamma Y) 0 (1 : ℝ)) at hv
  rw [hXv, hYv, mfderiv_mul_at_one] at hv
  have h0 : (m ∘ p) 0 = 1 := by simp [m, p, hX0, hY0]
  have hmp : MDifferentiableAt R I (m ∘ p) 0 := hm.comp_of_eq 0 (hX.prodMk hY) hp0
  have hlog' := d.symm.mdifferentiableAt (by simp) hd
  have h := mfderiv_comp_apply_of_eq 0 hlog' hmp h0 (1 : ℝ)
  rw [hlog, hv] at h
  have hF : HasFDerivAt (d.symm ∘ (m ∘ p))
      (show ℝ →L[ℝ] E from mfderiv R I (d.symm ∘ (m ∘ p)) 0) 0 :=
    (hlog'.comp_of_eq 0 hmp h0).hasMFDerivAt.hasFDerivAt
  exact hF.hasDerivAt.congr_deriv h

private theorem add_mem_directions {H : Subgroup G} (hH : IsClosed (H : Set G))
    {X Y : 𝔤} (hX : X ∈ directions H) (hY : Y ∈ directions H) :
    X + Y ∈ directions H := by
  intro t
  obtain ⟨d, hd0, hd1, _, hleft, hright, hlog⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  let product : ℝ → G := fun s => gamma (t • X) s * gamma (t • Y) s
  let z : ℝ → E := d.symm ∘ product
  have hprod0 : product 0 = 1 := by
    simp [product, (Exponential.gamma_hasInitialVelocity (t • X)).2.1,
      (Exponential.gamma_hasInitialVelocity (t • Y)).2.1]
  have hz0 : z 0 = 0 := by
    change d.symm (product 0) = 0
    rw [hprod0, ← Exponential.exp_zero (E := E) (G := G)]
    exact hleft hd0
  have hz' : HasDerivAt z (t • X + t • Y) 0 :=
    product_log_hasDerivAt (t • X) (t • Y) d hd1 hlog
  have hseq : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change 0 < (n : ℝ)⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  -- Sample the difference quotient of the local logarithm at positive reciprocal integers.
  have hz : Tendsto (fun n : ℕ => (n : ℝ) • z (n : ℝ)⁻¹) atTop (𝓝 (t • (X + Y))) := by
    simpa only [Function.comp_def, zero_add, hz0, sub_zero, inv_inv, smul_add] using
      hz'.tendsto_slope_zero_right.comp hseq
  have hExp := ((Exponential.contMDiff_exp (G := G)).continuous.tendsto _).comp hz
  apply hH.mem_of_tendsto hExp
  have hp : Continuous product :=
    (((Exponential.gamma_hasInitialVelocity (t • X)).1).mul
      ((Exponential.gamma_hasInitialVelocity (t • Y)).1)).continuous
  have hp_lim : Tendsto (fun n : ℕ => product (n : ℝ)⁻¹) atTop (𝓝 1) := by
    rw [← hprod0]
    exact (hp.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [hp_lim.eventually (d.open_target.mem_nhds hd1)] with n hn
  change exp (E := E) ((n : ℝ) • z (n : ℝ)⁻¹) ∈ H
  have hpow : exp (G := G) ((n : ℝ) • z (n : ℝ)⁻¹) =
      (exp (G := G) (z (n : ℝ)⁻¹)) ^ n := by
    have hi := Exponential.exp_int_smul (G := G) (z (n : ℝ)⁻¹) (n : ℤ)
    simp only [Int.cast_natCast, zpow_natCast] at hi
    exact hi
  erw [hpow, show exp (E := E) (z (n : ℝ)⁻¹) = product (n : ℝ)⁻¹ from hright hn]
  apply H.pow_mem
  change gamma (t • X) (n : ℝ)⁻¹ * gamma (t • Y) (n : ℝ)⁻¹ ∈ H
  rw [Exponential.gamma_eq_exp_smul, Exponential.gamma_eq_exp_smul, smul_smul, smul_smul]
  exact H.mul_mem (hX _) (hY _)

open private GeoEleven.adjointLinear_differential from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint

private theorem adjoint_curve_hasDerivAt (X Y : 𝔤) :
    HasDerivAt (fun t : ℝ => adjointLinear (E := E) (gamma X t) Y)
      (show E from (⁅X, Y⁆ : 𝔤)) 0 := by
  let J := 𝓘(ℝ, E →L[ℝ] E)
  let A : G → E →L[ℝ] E := adjointLinear
  obtain ⟨hs, h0, _, hv⟩ := Exponential.gamma_hasInitialVelocity X
  have hA : MDifferentiableAt I J A (1 : G) :=
    contMDiff_adjointLinear.mdifferentiableAt (by simp)
  have hγ : MDifferentiableAt R I (gamma X) 0 := hs.mdifferentiableAt (by simp)
  have hCompF : HasFDerivAt (A ∘ gamma X)
      (show ℝ →L[ℝ] (E →L[ℝ] E) from mfderiv R J (A ∘ gamma X) 0) 0 :=
    (hA.comp_of_eq 0 hγ h0).hasMFDerivAt.hasFDerivAt
  have hComp := hCompF.hasDerivAt
  have hChain := mfderiv_comp_apply_of_eq 0 hA hγ h0 (1 : ℝ)
  change HasDerivAt (fun t => (A ∘ gamma X) t Y) (show E from (⁅X, Y⁆ : 𝔤)) 0
  refine (hComp.clm_apply (hasDerivAt_const 0 (show E from Y))).congr_deriv ?_
  erw [hChain, hv]
  have hD := GeoEleven.adjointLinear_differential X Y
  simpa only [map_zero, add_zero, A] using hD

/-- The exponential directions of a closed subgroup form a closed Lie subalgebra. -/
theorem exists_closedLieSubalgebra : exists_closedLieSubalgebraType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let S : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    { carrier := directions H
      zero_mem' := fun t => by simpa only [smul_zero, Exponential.exp_zero] using H.one_mem
      add_mem' := add_mem_directions hH
      smul_mem' := fun a _ hX => smul_mem_directions hX a }
  have hS : IsClosed (S : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) := isClosed_directions H hH
  refine ⟨{ toSubmodule := S, lie_mem' := ?_ }, rfl, hS⟩
  intro X Y hX hY
  let f : ℝ → E := fun t => adjointLinear (E := E) (gamma X t) Y
  have hf (t : ℝ) : (show GroupLieAlgebra 𝓘(ℝ, E) G from f t) ∈ S := by
    have hXt : gamma X t ∈ H := by
      rw [Exponential.gamma_eq_exp_smul]
      exact hX t
    exact adjoint_mem_directions H _ hXt Y hY
  -- The adjoint curve has difference quotients in the closed submodule.
  have hd := (adjoint_curve_hasDerivAt X Y).tendsto_slope_zero_right
  apply hS.mem_of_tendsto hd
  exact Eventually.of_forall fun t => S.smul_mem t⁻¹ (S.sub_mem (hf (0 + t)) (hf 0))

end GeoEleven.ClosedDirections
