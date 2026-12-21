import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanChamberTheorem
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedWeylGeneration

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanDoubleCosets
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.MaximalCompact
namespace GeoEleven.D01.CartanChamberTheorem

open Specs.GeoEleven.D01.CartanChamberTheorem
open Specs.GeoEleven.D01.CartanDoubleCosets
open Specs.GeoEleven.D01.MaximalCompact

set_option backward.isDefEq.respectTransparency false

/-- Assemble D01.13 from the double-coset and compact subgroup conclusions
and the restricted Weyl generation theorem, using the same adjoint map throughout. -/
theorem cartanChamberTheorem_conditional.{u,v}
    (doubleCosets : cartanDoubleCosetsType.{u,v})
    (compact : maximalCompactType.{u,v}) : cartanChamberTheoremType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro d hcenter
  obtain ⟨A, hA, hmaximal, hconjugate, hmaximalConjugate⟩ :=
    compact (E := E) (G := G) d hcenter
  obtain ⟨_, hzero, hchambers⟩ := doubleCosets (E := E) (G := G) d hcenter A hA
  refine ⟨A, hA, hmaximal, hconjugate, hmaximalConjugate, hzero, ?_⟩
  intro a ha
  obtain ⟨hfaithful, hKilling, _, hgenerated⟩ :=
    RestrictedWeylGeneration.restrictedWeylGeneration (E := E) (G := G) d hcenter A hA a ha
  exact ⟨hfaithful, hKilling, hgenerated, hchambers a ha⟩

end GeoEleven.D01.CartanChamberTheorem

universe v8_closure_d13da8985992d2b9_u0 v8_closure_d13da8985992d2b9_u1
theorem _root_.«GeoEleven».«D01».«CartanChamberTheorem».«cartanChamberTheorem» : _root_.«Specs».«GeoEleven».«D01».«CartanChamberTheorem».«cartanChamberTheoremType».{v8_closure_d13da8985992d2b9_u0, v8_closure_d13da8985992d2b9_u1} :=
  @_root_.«GeoEleven».«D01».«CartanChamberTheorem».«cartanChamberTheorem_conditional».{v8_closure_d13da8985992d2b9_u0, v8_closure_d13da8985992d2b9_u1} (@_root_.«GeoEleven».«D01».«CartanDoubleCosets».«cartanDoubleCosets».{v8_closure_d13da8985992d2b9_u0, v8_closure_d13da8985992d2b9_u1}) (@_root_.«GeoEleven».«D01».«MaximalCompact».«maximalCompact».{v8_closure_d13da8985992d2b9_u0, v8_closure_d13da8985992d2b9_u1})
