import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.HomUniqueness

open Set
open scoped ContDiff Manifold Topology

namespace GeoEleven

open Specs.GeoEleven.HomUniqueness
open Specs.GeoEleven.Exponential (expValue)

theorem hom_eq_of_differential_eq : hom_eq_of_differential_eqType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ f g hf hg hdiff
  obtain ⟨d, _, hOne, _, _, hRight, _⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  have hAgree : EqOn f g d.target := by
    intro y hy
    let X : TangentSpace 𝓘(ℝ, E) (1 : G) := d.symm y
    have hExp : expValue (G := G) X = y := hRight hy
    calc
      f y = f (expValue (G := G) X) := congrArg f hExp.symm
      _ = g (expValue (G := G) X) := by
        rw [Exponential.map_exp f hf X, Exponential.map_exp g hg X, hdiff]
      _ = g y := congrArg g hExp
  have hGen : Subgroup.closure d.target = ⊤ :=
    closure_eq_top_of_connectedLieGroup (E := E) (d.open_target.mem_nhds hOne)
  exact MonoidHom.eq_of_eqOn_dense hGen hAgree

theorem exists_smoothGroupIso_of_inverse_differentials :
    exists_smoothGroupIso_of_inverse_differentialsType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ _ f g hf hg hgf hfg
  have hLeft : g.comp f = MonoidHom.id G := by
    refine hom_eq_of_differential_eq (g.comp f) (MonoidHom.id G)
      (hg.comp hf) contMDiff_id ?_
    rw [groupHomDifferential_comp f g hf hg, groupHomDifferential_id]
    exact hgf
  have hRight : f.comp g = MonoidHom.id H := by
    refine hom_eq_of_differential_eq (f.comp g) (MonoidHom.id H)
      (hf.comp hg) contMDiff_id ?_
    rw [groupHomDifferential_comp g f hg hf, groupHomDifferential_id]
    exact hfg
  let e : G ≃* H :=
    { toFun := f
      invFun := g
      left_inv := fun x => DFunLike.congr_fun hLeft x
      right_inv := fun y => DFunLike.congr_fun hRight y
      map_mul' := f.map_mul }
  refine ⟨⟨e, hf, hg⟩, ?_, ?_⟩
  · exact MonoidHom.ext fun _ => rfl
  · exact MonoidHom.ext fun _ => rfl

end GeoEleven
