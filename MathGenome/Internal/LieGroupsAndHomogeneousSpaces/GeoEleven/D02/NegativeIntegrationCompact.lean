import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.NegativeIntegrationCompact
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.NegativeKillingRicci
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantGeometry
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HopfRinow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.BonnetMyers
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import Batteries.Tactic.OpenPrivate

open Set
open scoped ContDiff Manifold

namespace GeoEleven.D02.NegativeIntegrationCompact

open Specs.GeoEleven.D02.NegativeIntegrationCompact
open Specs.GeoEleven.GeodesicDefs
open private leftFrame from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.NegativeKillingRicci

private theorem killingForm_not_negative_of_finrank_one
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hdim : Module.finrank ℝ L = 1) :
    ¬ (∀ X : L, X ≠ 0 → killingForm ℝ L X X < 0) := by
  intro hneg
  have hpos : 0 < Module.finrank ℝ L := by simp [hdim]
  let : Nontrivial L := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨X, hX⟩ := exists_ne (0 : L)
  have had : LieAlgebra.ad ℝ L X = 0 := by
    ext Y
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' X hX).mp hdim Y
    simp
  have h := hneg X hX
  rw [killingForm_apply_apply, had] at h
  simp at h

theorem compact_of_negativeKillingForm : compact_of_negativeKillingFormType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  dsimp only
  let I := 𝓘(ℝ, E)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro hneg
  by_cases hzero : Module.finrank ℝ E = 0
  · let : Subsingleton G := connectedLieGroup_subsingleton_of_finrank_zero hzero
    infer_instance
  let cast := (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv
  have hone : Module.finrank ℝ E ≠ 1 := by
    intro he
    have hg : Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) = 1 := cast.finrank_eq.trans he
    exact killingForm_not_negative_of_finrank_one hg hneg
  have hdim : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨g, hL, hR, _, C, R, hC, hRep, hRic, _⟩ :=
    NegativeKillingRicci.negativeKillingRicci.{_, _, 0} (E := E) (G := G) hneg
  have hgeo : GeodesicallyCompleteValue C := by
    intro p v
    obtain ⟨X, hX⟩ := (leftFrame (E := E) p).surjective v
    change mfderiv I I (p * ·) (1 : G) X = v at hX
    obtain ⟨J, hJ, hmax⟩ := C06.BiInvariantGeometry.maximalExponentialGeodesic g hL hR C hC p X
    have hsol := hmax.2.2.1
    rw [hJ] at hsol
    refine ⟨_, _, hsol, ?_⟩
    exact hmax.2.1.trans (congrArg (fun w => (⟨p, w⟩ : TangentBundle I G)) hX)
  have hcomplete := (HopfRinow.hopfRinow g C hC).1.mpr hgeo
  have hn : 0 < (Module.finrank ℝ E : ℝ) - 1 := by
    have h : 1 < Module.finrank ℝ E := hdim
    exact sub_pos.mpr (by exact_mod_cast h)
  let κ : ℝ := 1 / (4 * ((Module.finrank ℝ E : ℝ) - 1))
  have hκ : 0 < κ := one_div_pos.mpr (mul_pos (by norm_num) hn)
  have hfactor : ((Module.finrank ℝ E : ℝ) - 1) * κ = 1 / 4 := by
    dsimp [κ]
    field_simp [ne_of_gt hn]
  refine BonnetMyers.compact_of_ricci_lower_bound g C hC R hRep hdim κ hκ ?_ hcomplete
  intro p v
  rw [hfactor, hRic]
  exact le_of_eq (by ring)

theorem compact_of_negativeKillingForm_integration :
    compact_of_negativeKillingForm_integrationType := by
  intro E G L _ _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro e hneg
  apply compact_of_negativeKillingForm (E := E) (G := G)
  intro X hX
  obtain ⟨Y, rfl⟩ := e.surjective X
  have hY : Y ≠ 0 := fun h => hX ((congrArg e h).trans e.map_zero)
  exact (LieAlgebra.killingForm_of_equiv_apply e Y Y).trans_lt (hneg Y hY)

end GeoEleven.D02.NegativeIntegrationCompact
