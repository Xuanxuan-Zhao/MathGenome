import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven.ExpLocal

set_option linter.overlappingInstances false

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "expG" => (fun X : E => Exponential.exp (G := G) X)

/-- The radial derivative in direction `X` is the initial velocity of its
one-parameter subgroup. -/
theorem mfderiv_exp_zero :
    mfderiv I I expG (0 : E) = ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro v
  let X : E := v
  let radial : ℝ → E := fun t => t • X
  have hRadial : HasFDerivAt radial ((ContinuousLinearMap.id ℝ ℝ).smulRight X) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const X
  have hCurve : expG ∘ radial = Exponential.gamma (G := G) X := by
    funext t
    exact (Exponential.gamma_eq_exp_smul X t).symm
  have hChain := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((Exponential.contMDiff_exp (G := G)).mdifferentiableAt (x := (0 : E)) (by simp))
    hRadial.hasMFDerivAt.mdifferentiableAt (show radial 0 = 0 from zero_smul ℝ X)
    (show TangentSpace R (0 : ℝ) from (1 : ℝ))
  rw [hCurve, hRadial.hasMFDerivAt.mfderiv] at hChain
  change mfderiv R I (Exponential.gamma (G := G) X) 0 (1 : ℝ) =
    mfderiv I I expG 0 ((1 : ℝ) • X) at hChain
  rw [one_smul] at hChain
  exact hChain.symm.trans (Exponential.gamma_hasInitialVelocity (G := G) X).2.2.2

/-- A smooth local logarithm between open neighborhoods of the identity and zero. -/
theorem exists_localLog :
    ∃ d : PartialDiffeomorph I I E G ∞,
      0 ∈ d.source ∧ (1 : G) ∈ d.target ∧ EqOn expG d d.source ∧
      LeftInvOn d.symm expG d.source ∧ RightInvOn d.symm expG d.target ∧
      mfderiv I I d.symm (1 : G) = ContinuousLinearMap.id ℝ E := by
  have hBij : Bijective (mfderiv I I expG (0 : E)) := by
    rw [mfderiv_exp_zero]
    exact bijective_id
  obtain ⟨h, hDeriv⟩ := (GeoEleven.localInverse (E := E) (F := E) (M := E) (N := G))
    (Exponential.contMDiff_exp (G := G)) hBij
  have hZero : Exponential.exp (G := G) (0 : E) = 1 := Exponential.exp_zero
  have hTarget := h.localInverse_mem_source
  rw [hZero] at hTarget
  refine ⟨h.choose, h.choose_spec.1, hTarget, h.choose_spec.2, ?_, ?_, ?_⟩
  · exact fun _ hx => h.localInverse_left_inv hx
  · exact fun _ hy => h.localInverse_right_inv hy
  · rw [hZero, mfderiv_exp_zero] at hDeriv
    change _ = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E).inverse at hDeriv
    rw [ContinuousLinearMap.inverse_equiv] at hDeriv
    exact hDeriv

end GeoEleven.ExpLocal
