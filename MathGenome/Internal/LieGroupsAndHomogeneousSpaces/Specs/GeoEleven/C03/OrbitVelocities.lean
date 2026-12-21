import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open MulOpposite
open scoped Manifold ContDiff

namespace Specs.GeoEleven.OrbitVelocities

open SmoothActions Exponential

set_option linter.checkUnivs false

/-- The field depends real-linearly on the generator in each tangent fiber. -/
def leftFundamentalField_linearType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M] (I : ModelWithCorners ℝ F H),
    ∀ x : M,
      (∀ X Y : TangentSpace 𝓘(ℝ, E) (1 : G),
        leftFundamentalFieldValue I (X + Y) x = leftFundamentalFieldValue I X x + leftFundamentalFieldValue I Y x) ∧
      (∀ (r : ℝ) (X : TangentSpace 𝓘(ℝ, E) (1 : G)),
        leftFundamentalFieldValue I (r • X) x = r • leftFundamentalFieldValue I X x)

/-- Joint smoothness in the generator and the base point. -/
def leftFundamentalField_contMDiffType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M] (I : ModelWithCorners ℝ F H)
    [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold I ∞ M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) I →
    ContMDiff (𝓘(ℝ, E).prod I) I.tangent ∞
      (fun p : E × M => (⟨p.2, leftFundamentalFieldValue (G := G) I p.1 p.2⟩ : TangentBundle I M))

/-- The derivative at time zero is the orbit differential applied to the generator. -/
def leftOrbitCurve_velocity_zeroType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (I : ModelWithCorners ℝ F H)
    [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold I ∞ M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) I →
    ∀ (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (x : M),
      let Φ : ℝ → M := fun t => expValue (t • X) • x
      tangentMap 𝓘(ℝ, ℝ) I Φ ⟨0, (1 : ℝ)⟩ =
        (⟨x, leftFundamentalFieldValue I X x⟩ : TangentBundle I M)

/-- The exponential action is a smooth global flow of the fundamental field. -/
def leftOrbitFlowType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (I : ModelWithCorners ℝ F H)
    [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold I ∞ M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) I →
    ∀ X : TangentSpace 𝓘(ℝ, E) (1 : G),
      let Φ : ℝ → M → M := fun t x => expValue (t • X) • x
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
        (∀ x, Φ 0 x = x) ∧
        (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
        (∀ x, IsMIntegralCurve (I := I) (fun t => Φ t x) (leftFundamentalFieldValue I X))

/-- On a boundaryless manifold the global orbit solution through a point is unique. -/
def leftOrbitCurve_uniqueType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ F] [T2Space M]
    (I : ModelWithCorners ℝ F H) [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold I ∞ M]
    [BoundarylessManifold I M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) I →
    ∀ (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (x : M),
      ∀ γ : ℝ → M, IsMIntegralCurve (I := I) γ (leftFundamentalFieldValue I X) → γ 0 = x →
        γ = (fun t => expValue (t • X) • x)

/-- The field depends real-linearly on the generator in each tangent fiber. -/
def rightFundamentalField_linearType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M] (I : ModelWithCorners ℝ F H),
    ∀ x : M,
      (∀ X Y : TangentSpace 𝓘(ℝ, E) (1 : G),
        rightFundamentalFieldValue I (X + Y) x = rightFundamentalFieldValue I X x + rightFundamentalFieldValue I Y x) ∧
      (∀ (r : ℝ) (X : TangentSpace 𝓘(ℝ, E) (1 : G)),
        rightFundamentalFieldValue I (r • X) x = r • rightFundamentalFieldValue I X x)

/-- Joint smoothness in the generator and the base point. -/
def rightFundamentalField_contMDiffType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M] (I : ModelWithCorners ℝ F H)
    [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold I ∞ M],
    SmoothRightActionValue (E := E) (G := G) (M := M) I →
    ContMDiff (𝓘(ℝ, E).prod I) I.tangent ∞
      (fun p : E × M => (⟨p.2, rightFundamentalFieldValue (G := G) I p.1 p.2⟩ : TangentBundle I M))

/-- The derivative at time zero is the orbit differential applied to the generator. -/
def rightOrbitCurve_velocity_zeroType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (I : ModelWithCorners ℝ F H)
    [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold I ∞ M],
    SmoothRightActionValue (E := E) (G := G) (M := M) I →
    ∀ (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (x : M),
      let Φ : ℝ → M := fun t => op (expValue (t • X)) • x
      tangentMap 𝓘(ℝ, ℝ) I Φ ⟨0, (1 : ℝ)⟩ =
        (⟨x, rightFundamentalFieldValue I X x⟩ : TangentBundle I M)

/-- The exponential action is a smooth global flow of the fundamental field. -/
def rightOrbitFlowType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (I : ModelWithCorners ℝ F H)
    [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold I ∞ M],
    SmoothRightActionValue (E := E) (G := G) (M := M) I →
    ∀ X : TangentSpace 𝓘(ℝ, E) (1 : G),
      let Φ : ℝ → M → M := fun t x => op (expValue (t • X)) • x
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
        (∀ x, Φ 0 x = x) ∧
        (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
        (∀ x, IsMIntegralCurve (I := I) (fun t => Φ t x) (rightFundamentalFieldValue I X))

/-- On a boundaryless manifold the global orbit solution through a point is unique. -/
def rightOrbitCurve_uniqueType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ F] [T2Space M]
    (I : ModelWithCorners ℝ F H) [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold I ∞ M]
    [BoundarylessManifold I M],
    SmoothRightActionValue (E := E) (G := G) (M := M) I →
    ∀ (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (x : M),
      ∀ γ : ℝ → M, IsMIntegralCurve (I := I) γ (rightFundamentalFieldValue I X) → γ 0 = x →
        γ = (fun t => op (expValue (t • X)) • x)

end Specs.GeoEleven.OrbitVelocities
