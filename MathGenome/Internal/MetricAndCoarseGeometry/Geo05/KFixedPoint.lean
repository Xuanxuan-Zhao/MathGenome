import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFlatBridge
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.Circumcenter

/-! Fixed points of isometric group actions on complete CAT(0) spaces. -/

set_option autoImplicit false

namespace Geo05.KFixedPoint

open LinearAlgebraicGroups.Geometry (CAT0)

universe u v

variable {X : Type u} [MetricSpace X] [CompleteSpace X]
  {G : Type v} [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- An isometric action with a bounded orbit has a common fixed point. -/
theorem exists_fixedPoint_of_boundedOrbit (hX : CAT 0 X)
    (h : ∃ x : X, Bornology.IsBounded (MulAction.orbit G x)) :
    ∃ p : X, ∀ g : G, g • p = p := by
  obtain ⟨x, hx⟩ := h
  have hCAT : CAT0 X := (KFlatBridge.cat0_iff X).2 ⟨⟨x⟩, hX⟩
  obtain ⟨p, hp⟩ := hCAT.fixedPoints_nonempty_of_boundedOrbit ⟨x, hx⟩
  exact ⟨p, MulAction.mem_fixedPoints.mp hp⟩

/-- Every orbit of a finite group is bounded, so its isometric action on a nonempty
complete CAT(0) space has a common fixed point. -/
theorem exists_fixedPoint_of_finiteGroup [Nonempty X] [Finite G] (hX : CAT 0 X) :
    ∃ p : X, ∀ g : G, g • p = p := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact exists_fixedPoint_of_boundedOrbit hX
    ⟨x, (Finite.finite_mulAction_orbit (M := G) x).isBounded⟩

end Geo05.KFixedPoint
