import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MaurerCartan
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import Mathlib.Analysis.Calculus.Deriv.Basic

open scoped Manifold ContDiff

namespace Specs.GeoEleven.ExpVariation

noncomputable section

local notation "J" => 𝓘(ℝ, ℝ × ℝ)

def timeDirection : ℝ × ℝ := (0, 1)
def variationDirection : ℝ × ℝ := (1, 0)

set_option linter.checkUnivs false in
def surfaceType : Type _ :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G], E → E → ℝ × ℝ → G

def surfaceValue : surfaceType :=
  fun {_ _} _ _ _ _ _ X Y p => Exponential.expValue (p.2 • (X + p.1 • Y))

set_option linter.checkUnivs false in
def coefficientType : Type _ :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G], E → E → ℝ × ℝ → E

/-- The coefficient of the pulled-back left Maurer–Cartan form in the time direction. -/
def timeCoefficientValue : coefficientType :=
  fun {E G} _ _ _ _ _ X Y p =>
    MaurerForm.maurerFormValue (surfaceValue (G := G) X Y p)
      (fun _ => mfderiv J 𝓘(ℝ, E) (surfaceValue X Y) p timeDirection)

/-- The coefficient in the direction varying the input to the exponential. -/
def variationCoefficientValue : coefficientType :=
  fun {E G} _ _ _ _ _ X Y p =>
    MaurerForm.maurerFormValue (surfaceValue (G := G) X Y p)
      (fun _ => mfderiv J 𝓘(ℝ, E) (surfaceValue X Y) p variationDirection)

def timeCoefficient_eqType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (X Y : E) (p : ℝ × ℝ),
      timeCoefficientValue (G := G) X Y p = X + p.1 • Y

def structureEquationType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (X Y : E) (p : ℝ × ℝ),
      let a := timeCoefficientValue (G := G) X Y
      let b := variationCoefficientValue (G := G) X Y
      let ea : GroupLieAlgebra 𝓘(ℝ, E) G := a p
      let eb : GroupLieAlgebra 𝓘(ℝ, E) G := b p
      fderiv ℝ b p timeDirection - fderiv ℝ a p variationDirection +
        (show E from (⁅ea, eb⁆ : GroupLieAlgebra 𝓘(ℝ, E) G)) = 0

def variationODEType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (X Y : E),
      let b : ℝ → E := fun t => variationCoefficientValue (G := G) X Y (0, t)
      b 0 = 0 ∧
        ∀ t : ℝ, HasDerivAt b (Y - (show E from (⁅(show GroupLieAlgebra 𝓘(ℝ, E) G from X),
          (show GroupLieAlgebra 𝓘(ℝ, E) G from b t)⁆ : GroupLieAlgebra 𝓘(ℝ, E) G))) t

def endpointType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (X Y : E),
      variationCoefficientValue (G := G) X Y (0, 1) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (LieGroups.leftTranslationValue (Exponential.expValue (G := G) (-X)))
          (Exponential.expValue (G := G) X)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun Z : E => Exponential.expValue (G := G) Z) X Y)

end

end Specs.GeoEleven.ExpVariation
