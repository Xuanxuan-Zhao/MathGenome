import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.BiInvariantConnection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantMetric
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TangentLie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold

namespace GeoEleven.C06.BiInvariantConnection

open Specs.GeoEleven.AffineDefs
open Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.C06.BiInvariantMetric
open Specs.GeoEleven.C06.BiInvariantConnection

open private pullback_eq_iff leftDeriv leftDeriv_mul leftDeriv_one
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantMetric

noncomputable section

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G
local notation "Xl" => leftInvariantField

private theorem inner_leftInvariant
    (g : RiemannianMetricData (M := G) I) (hL : LeftInvariant g) (X Y : 𝔤) (p : G) :
    g.inner p (Xl X p) (Xl Y p) = g.inner 1 X Y := by
  have h := (pullback_eq_iff g (p * ·)).mp (hL p) 1 X Y
  change g.inner (p * 1) (Xl X p) (Xl Y p) = _ at h
  exact (congrArg (fun q : G => g.inner q (Xl X p) (Xl Y p)) (mul_one p).symm).trans h

private theorem leftInvariantField_eval_surjective (p : G) :
    Function.Surjective (fun X : 𝔤 => Xl X p) := by
  intro v
  refine ⟨leftDeriv (E := E) p⁻¹ p v, ?_⟩
  change leftDeriv (E := E) p 1 (leftDeriv (E := E) p⁻¹ p v) = v
  have h := leftDeriv_mul (E := E) p p⁻¹ p v
  rw [mul_inv_cancel, leftDeriv_one, inv_mul_cancel] at h
  exact h.symm

private def extendLinear : 𝔤 →ₗ[ℝ] SmoothVectorFieldValue (M := G) I where
  toFun := Xl
  map_add' X Y := ContMDiffSection.ext fun p =>
    congrFun (mulInvariantVectorField_add X Y) p
  map_smul' r X := ContMDiffSection.ext fun p =>
    congrFun (mulInvariantVectorField_smul r X) p

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]

private theorem bracket_leftInvariant (X Y : 𝔤) :
    smoothFieldBracketValue (Xl X) (Xl Y) = Xl ⁅X, Y⁆ := by
  apply ContMDiffSection.ext
  intro p
  exact (congrFun (GeoEleven.leftInvariantExtension_bracket (E := E) (G := G) X Y) p).symm

end

set_option backward.isDefEq.respectTransparency false in
/-- For a bi-invariant metric the Levi-Civita derivative of two left-invariant
fields is half their Lie bracket. -/
theorem cov_leftInvariant : cov_leftInvariantType := by
  intro E G _ _ _ _ _ _ _ _ _ g hL hR C hC X Y
  let I := 𝓘(ℝ, E)
  let F := leftInvariantField (E := E) (G := G)
  have hAd := (BiInvariantMetric.rightInvariant_iff_adInvariant g hL).mp hR
  have hSkew (A B D : GroupLieAlgebra I G) :
      g.inner 1 ⁅A, B⁆ D + g.inner 1 B ⁅A, D⁆ = 0 :=
    BiInvariantMetric.ad_skew (E := E) (G := G) (g.inner 1) hAd A B D
  have hCancel (Z : GroupLieAlgebra I G) : g.inner 1 Y ⁅Z, X⁆ = g.inner 1 X ⁅Y, Z⁆ := by
    have h := hSkew Z X Y
    rw [g.symm 1 ⁅Z, X⁆ Y, ← lie_skew Z Y, map_neg] at h
    linarith
  apply ContMDiffSection.ext
  intro p
  let W := C.cov (F X) (F Y) p - (1 / 2 : ℝ) • F ⁅X, Y⁆ p
  have hPair (Z : GroupLieAlgebra I G) : g.inner p W (F Z p) = 0 := by
    have h := LeviCivitaBasic.koszulFormula g C hC (F X) (F Y) (F Z) p
    have hConst (A B : GroupLieAlgebra I G) :
        (fun q => g.inner q (F A q) (F B q)) = fun _ => g.inner 1 A B :=
      funext (inner_leftInvariant g hL A B)
    rw [hConst Y Z, hConst Z X, hConst X Y] at h
    simp only [F, mfderiv_const, zero_apply, add_zero, sub_zero,
      bracket_leftInvariant, inner_leftInvariant g hL] at h
    rw [hCancel, g.symm 1 Z ⁅X, Y⁆] at h
    change g.inner p (C.cov (F X) (F Y) p - (1 / 2 : ℝ) • F ⁅X, Y⁆ p) (F Z p) = 0
    rw [map_sub, map_smul]
    simp only [sub_apply, smul_apply, smul_eq_mul,
      F, inner_leftInvariant g hL]
    linarith
  obtain ⟨Z, hZ⟩ := leftInvariantField_eval_surjective (E := E) p W
  change leftInvariantField Z p = W at hZ
  have hZero : g.inner p W (leftInvariantField Z p) = 0 := hPair Z
  rw [hZ] at hZero
  have hW : W = 0 := by
    by_contra hn
    exact (ne_of_gt (g.pos p W hn)) hZero
  exact sub_eq_zero.mp hW

set_option backward.isDefEq.respectTransparency false in
/-- With the commutator sign convention the curvature is minus one quarter
of the iterated bracket. -/
theorem curvature_leftInvariant : curvature_leftInvariantType := by
  intro E G _ _ _ _ _ _ _ _ _ g hL hR C hC X Y Z
  have hcov := cov_leftInvariant (E := E) (G := G) g hL hR C hC
  unfold affineCurvatureValue
  simp only [bracket_leftInvariant, hcov, map_smul, smul_smul]
  let F := extendLinear (E := E) (G := G)
  change (1 / 2 * (1 / 2) : ℝ) • F ⁅X, ⁅Y, Z⁆⁆ -
    (1 / 2 * (1 / 2) : ℝ) • F ⁅Y, ⁅X, Z⁆⁆ -
    (1 / 2 : ℝ) • F ⁅⁅X, Y⁆, Z⁆ =
      (-1 / 4 : ℝ) • F ⁅⁅X, Y⁆, Z⁆
  rw [lie_lie X Y Z, map_sub]
  module

end

end GeoEleven.C06.BiInvariantConnection
