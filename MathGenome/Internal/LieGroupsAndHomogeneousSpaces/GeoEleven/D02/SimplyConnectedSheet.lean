import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SimplyConnectedSheet
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverDefinitions
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex

open scoped ContDiff Manifold

namespace GeoEleven.D02

/-- A connected based cover of a simply connected, locally path connected base
is a homeomorphism with forward map the given projection. -/
theorem simplyConnectedCoverHomeomorph {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B]
    [ConnectedSpace E] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    {p : E → B} {e : E} {b : B} (hp : BasedCover p e b) :
    ∃ h : E ≃ₜ B, h e = b ∧ ∀ x, h x = p x := by
  obtain ⟨s, ⟨hs, hps⟩, _⟩ :=
    hp.1.existsUnique_continuousMap_lifts (ContinuousMap.id B) b e hp.2.2
  have hright : Function.RightInverse s p := fun y => congrFun hps y
  -- Both the composite and the identity lift the projection and fix e.
  have hleft : s ∘ p = id := by
    apply hp.1.eq_of_comp_eq (s.continuous.comp hp.1.continuous) continuous_id
    · exact funext fun x => hright (p x)
    · exact (congrArg s hp.2.2).trans hs
  let h : E ≃ₜ B :=
    { toFun := p
      invFun := s
      left_inv := fun x => congrFun hleft x
      right_inv := hright
      continuous_toFun := hp.1.continuous
      continuous_invFun := s.continuous }
  exact ⟨h, hp.2.2, fun _ => rfl⟩

/-- A connected smooth covering which is a local diffeomorphism over a simply
connected manifold is a diffeomorphism with forward map the projection. -/
theorem simplyConnectedCoverDiffeomorph :
    GeoElevenSpecs.D02.simplyConnectedCoverDiffeomorphType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p e b hp hlocal
  let : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace F N
  obtain ⟨h, _, hproj⟩ := simplyConnectedCoverHomeomorph hp
  have hbij : Function.Bijective p := (funext hproj) ▸ h.bijective
  exact ⟨hlocal.diffeomorphOfBijective hbij, hp.2.2, fun _ => rfl⟩

end GeoEleven.D02
