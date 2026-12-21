import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions

open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.SmoothActions

/-- Joint smoothness of a left action. The action laws are those of `MulAction G M`. -/
abbrev SmoothLeftAction : SmoothLeftActionType := @SmoothLeftActionValue

/-- Joint smoothness of a right action. The action laws are those of `MulAction Gᵐᵒᵖ M`. -/
abbrev SmoothRightAction : SmoothRightActionType := @SmoothRightActionValue

/-- Send `g` to `gx` for a fixed `x`. -/
def leftOrbitMap : leftOrbitMapType := @leftOrbitMapValue

/-- Send `g` to `xg` for a fixed `x`. -/
def rightOrbitMap : rightOrbitMapType := @rightOrbitMapValue

/-- The stabilizer of a point under a left action. -/
abbrev leftStabilizer : leftStabilizerType := @leftStabilizerValue

/-- The stabilizer of a point under a right action, as a subgroup of `G`. -/
abbrev rightStabilizer : rightStabilizerType := @rightStabilizerValue

/-- The space of left orbits, equipped with the quotient topology when `M` is topological. -/
abbrev LeftOrbitSpace : LeftOrbitSpaceType := @LeftOrbitSpaceValue

/-- The space of right orbits, equipped with the quotient topology when `M` is topological. -/
abbrev RightOrbitSpace : RightOrbitSpaceType := @RightOrbitSpaceValue

/-- The canonical projection of a point to its left orbit class. -/
def leftOrbitProjection : leftOrbitProjectionType := @leftOrbitProjectionValue

/-- The canonical projection of a point to its right orbit class. -/
def rightOrbitProjection : rightOrbitProjectionType := @rightOrbitProjectionValue

/-- The left action is proper when `(g, x) ↦ (gx, x)` is proper. -/
abbrev ProperLeftAction : ProperLeftActionType := @ProperLeftActionValue

/-- The right action is proper when `(x, g) ↦ (xg, x)` is proper. -/
abbrev ProperRightAction : ProperRightActionType := @ProperRightActionValue

/-- The left orbit differential at the group identity. -/
noncomputable def leftOrbitDifferential : leftOrbitDifferentialType :=
  @leftOrbitDifferentialValue

/-- The right orbit differential at the group identity. -/
noncomputable def rightOrbitDifferential : rightOrbitDifferentialType :=
  @rightOrbitDifferentialValue

/-- The fundamental field of a Lie algebra vector for a left action. -/
noncomputable def leftFundamentalField : leftFundamentalFieldType :=
  @leftFundamentalFieldValue

/-- The fundamental field of a Lie algebra vector for a right action. -/
noncomputable def rightFundamentalField : rightFundamentalFieldType :=
  @rightFundamentalFieldValue

theorem leftOrbitProjection_isQuotientMap : leftOrbitProjection_isQuotientMapType := by
  intro G M _ _ _
  exact isQuotientMap_quotient_mk'

theorem rightOrbitProjection_isQuotientMap : rightOrbitProjection_isQuotientMapType := by
  intro G M _ _ _
  exact isQuotientMap_quotient_mk'

theorem leftOrbitMap_contMDiff : leftOrbitMap_contMDiffType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ I h x
  exact h.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)

theorem rightOrbitMap_contMDiff : rightOrbitMap_contMDiffType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ I h x
  exact (show ContMDiff (I.prod 𝓘(ℝ, E)) I ∞ (fun p : M × G ↦ MulOpposite.op p.2 • p.1)
    from h).comp (contMDiff_const.prodMk contMDiff_id)

end GeoEleven
