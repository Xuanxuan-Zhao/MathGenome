import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups

open scoped ContDiff Manifold

namespace Specs.GeoEleven.TranslationCalculus

open Specs.GeoEleven.LieGroups

def leftTranslation_isDiffeomorphType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (g : G), ∃ e : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) G G ∞, ⇑e = leftTranslationValue g

def rightTranslation_isDiffeomorphType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (g : G), ∃ e : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) G G ∞, ⇑e = rightTranslationValue g

def inv_isDiffeomorphType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∃ e : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) G G ∞, ⇑e = fun x : G => x⁻¹

def conjugation_isDiffeomorphType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (g : G), ∃ e : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) G G ∞, ⇑e = conjugationValue g

/-- Under the product tangent identification, the derivative of multiplication
is the sum of the derivatives of the two translations. -/
def mfderiv_mul_applyType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (g h : G) (u : TangentSpace 𝓘(ℝ, E) g) (v : TangentSpace 𝓘(ℝ, E) h),
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun p : G × G => p.1 * p.2) (g, h) (u, v) =
      (show TangentSpace 𝓘(ℝ, E) (g * h) from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (rightTranslationValue h) g u) +
      (show TangentSpace 𝓘(ℝ, E) (g * h) from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (leftTranslationValue g) h v)

def mfderiv_mul_one_applyType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (u v : TangentSpace 𝓘(ℝ, E) (1 : G)),
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun p : G × G => p.1 * p.2) (1, 1) (u, v) =
      u + v

def mfderiv_inv_oneType : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : G => x⁻¹) 1 =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G))

end Specs.GeoEleven.TranslationCalculus
