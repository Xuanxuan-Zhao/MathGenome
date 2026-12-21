import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpNaturality

open scoped Manifold ContDiff

namespace GeoEleven.Exponential

open _root_.Specs.GeoEleven.OneParameter (HasInitialVelocity)

/-- A smooth group homomorphism intertwines the Lie group exponentials via its
differential at the identity. -/
theorem map_exp : _root_.Specs.GeoEleven.ExpNaturality.map_expType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ f hf X
  change f (exp (E := E) X) =
    exp (E := F) (groupHomDifferential (E := E) (F := F) f X)
  obtain ⟨hSmooth, hZero, hAdd, hVelocity⟩ := gamma_hasInitialVelocity X
  have hComp : HasInitialVelocity (groupHomDifferential (E := E) (F := F) f X)
      ((f : G → H) ∘ gamma X) := by
    refine ⟨hf.comp hSmooth, (congrArg f hZero).trans f.map_one, ?_, ?_⟩
    · intro s t
      exact (congrArg f (hAdd s t)).trans (f.map_mul _ _)
    · have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (1 : G) :=
        hf.mdifferentiableAt (by simp)
      have hGamma' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (gamma X) (0 : ℝ) :=
        hSmooth.mdifferentiableAt (by simp)
      exact (mfderiv_comp_apply_of_eq 0 hf' hGamma' hZero (1 : ℝ)).trans
        ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f 1) hVelocity).trans
          (groupHomDifferential_apply f X).symm)
  exact congrFun (gamma_unique _ _ hComp) 1

end GeoEleven.Exponential
