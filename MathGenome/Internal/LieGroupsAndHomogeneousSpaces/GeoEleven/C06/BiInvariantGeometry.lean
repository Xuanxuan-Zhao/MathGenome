import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.BiInvariantGeometry
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantConnection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential

open Set
open scoped ContDiff Manifold

namespace GeoEleven.C06.BiInvariantGeometry

open Specs.GeoEleven.AffineDefs
open Specs.GeoEleven.C06.BiInvariantConnection (leftInvariantField)
open Specs.GeoEleven.C06.BiInvariantGeometry
open Specs.GeoEleven.C06.BiInvariantMetric (LeftInvariant RightInvariant AdInvariant)
open Specs.GeoEleven.GeodesicBasic (IsMaximalThroughValue)
open Specs.GeoEleven.GeodesicDefs

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]

local notation "GI" => 𝓘(ℝ, E)

private theorem exponential_velocity (g : G) (X : GroupLieAlgebra GI G) (t : ℝ) :
    HasCurveVelocityWithinAtValue (I := GI) (fun s => g * Exponential.exp (s • X))
      univ t (leftInvariantField X (g * Exponential.exp (t • X))) := by
  have heq : (fun s : ℝ => Exponential.exp (s • X)) = Exponential.gamma X :=
    funext fun s => (Exponential.gamma_eq_exp_smul X s).symm
  let velocity (α : ℝ → G) : Prop :=
    HasCurveVelocityWithinAtValue (I := GI) ((g * ·) ∘ α) univ t
      (leftInvariantField X (g * α t))
  apply Eq.mpr (congrArg velocity heq)
  let γ := Exponential.gamma X
  have hγ : IsMIntegralCurve (I := GI) γ (fun p => leftInvariantField X p) :=
    OneParameter.homomorphism_integralCurve X γ (Exponential.gamma_hasInitialVelocity X)
  have hL : MDifferentiableAt GI GI (g * ·) (γ t) :=
    (contMDiff_mul_left (I := GI) (n := ∞)).mdifferentiableAt (by simp)
  have hcomp := hL.hasMFDerivAt.comp t (hγ t)
  refine ⟨_, hcomp.hasMFDerivWithinAt, ?_⟩
  have hInv := (GeoEleven.leftInvariantExtension X).2 g (γ t)
  change mfderiv GI GI (g * ·) (γ t) ((1 : ℝ) • leftInvariantField X (γ t)) =
    leftInvariantField X (g * γ t)
  rw [one_smul]
  exact hInv

private theorem exponential_phase_initial (g : G) (X : GroupLieAlgebra GI G) :
    (⟨g * Exponential.exp ((0 : ℝ) • X),
      leftInvariantField X (g * Exponential.exp ((0 : ℝ) • X))⟩ : TangentBundle GI G) =
      ⟨g, mfderiv GI GI (g * ·) (1 : G) X⟩ := by
  have hg : g * Exponential.exp ((0 : ℝ) • X) = g := by
    rw [zero_smul, Exponential.exp_zero, mul_one]
  calc
    _ = (⟨g, leftInvariantField X g⟩ : TangentBundle GI G) :=
      congrArg (fun p => (⟨p, leftInvariantField X p⟩ : TangentBundle GI G)) hg
    _ = _ := rfl

end

/-- Every left translate of a one-parameter subgroup is the global maximal
geodesic with its given initial data for a bi-invariant metric. -/
theorem maximalExponentialGeodesic : maximalExponentialGeodesicType := by
  intro E G _ _ _ _ _ _ _ _ _ m hL hR C hC g X
  let I := 𝓘(ℝ, E)
  let γ : ℝ → G := fun t => g * Exponential.exp (t • X)
  let q : ℝ → TangentBundle I G := fun t => ⟨γ t, leftInvariantField X (γ t)⟩
  let w : TangentBundle I G := ⟨g, mfderiv I I (g * ·) (1 : G) X⟩
  let J : D13Unified.OpenTimeInterval := ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩
  have hcov : C.cov (leftInvariantField X) (leftInvariantField X) = 0 := by
    rw [BiInvariantConnection.cov_leftInvariant m hL hR C hC X X, lie_self]
    have hzero : leftInvariantField (0 : GroupLieAlgebra I G) = 0 := by
      apply ContMDiffSection.ext
      intro p
      change mfderiv I I (p * ·) (1 : G) 0 = 0
      exact map_zero _
    rw [hzero, smul_zero]
  have hvel (t : ℝ) : HasCurveVelocityWithinAtValue γ univ t (leftInvariantField X (γ t)) :=
    exponential_velocity g X t
  have hsol : IsGeodesicOnValue C (fun t => (q t).proj) (fun t => (q t).2) J.carrier := by
    refine ⟨fun t _ => hvel t, fun t ht => ?_⟩
    have hacc :=
      GenomeCurveDerivative.integralAcceleration C (leftInvariantField X) ht (hvel t)
    rw [hcov] at hacc
    exact hacc
  obtain ⟨F, hF, _⟩ := GeodesicBasic.family_exists C
  have hmax := hF w
  obtain ⟨hsub, heq⟩ := hmax.2.2.2 J q (mem_univ _) (exponential_phase_initial g X) hsol
  have hq : F.curve w = q := funext fun t => heq (mem_univ t)
  refine ⟨F.interval w, Subset.antisymm (subset_univ _) hsub, ?_⟩
  change IsMaximalThroughValue C w (F.interval w) q
  rw [← hq]
  exact hmax

/-- The metric criterion, compact existence, and the geometric formulas of C06.04. -/
theorem biInvariantGeometry : biInvariantGeometryType := by
  intro E G _ _ _ _ _ _ _ _ _
  refine ⟨fun hcompact => ?_, ?_⟩
  · let _ : CompactSpace G := hcompact
    exact BiInvariantMetric.exists_biInvariantMetric (E := E) (G := G)
  intro b hsym hpos
  obtain ⟨m, ⟨hL, hb⟩, huniq⟩ :=
    BiInvariantMetric.existsUnique_leftInvariantMetric (E := E) (G := G) b hsym hpos
  refine ⟨m, ⟨hL, hb, ?_, ?_⟩, ?_⟩
  · have hpair : (show E →L[ℝ] E →L[ℝ] ℝ from m.inner 1) = b := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      exact hb u v
    rw [BiInvariantMetric.rightInvariant_iff_adInvariant m hL, hpair]
  · intro hR
    obtain ⟨C, hC, huniqC⟩ := LeviCivitaBasic.existsUnique m
    exact ⟨C, ⟨hC, BiInvariantConnection.cov_leftInvariant m hL hR C hC,
      BiInvariantConnection.curvature_leftInvariant m hL hR C hC,
      maximalExponentialGeodesic m hL hR C hC⟩, fun D hD => huniqC D hD.1⟩
  · intro n hn
    exact huniq n ⟨hn.1, hn.2.1⟩

end GeoEleven.C06.BiInvariantGeometry
