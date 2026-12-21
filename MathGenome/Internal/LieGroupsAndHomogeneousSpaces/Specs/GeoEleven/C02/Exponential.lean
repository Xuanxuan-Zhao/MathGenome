import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.OneParameter

open scoped Manifold ContDiff

namespace Specs.GeoEleven.Exponential

open OneParameter (HasInitialVelocity)

set_option linter.checkUnivs false in
def gammaType : Type _ :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    TangentSpace 𝓘(ℝ, E) (1 : G) → ℝ → G

/-- The curve selected by its initial velocity. The existence and uniqueness
theorem makes the classical selection unambiguous for real Lie groups. -/
noncomputable def gammaValue : gammaType :=
  fun {_ G} _ _ _ _ _ X =>
    @Classical.epsilon (ℝ → G) ⟨fun _ => 1⟩ (HasInitialVelocity X)

set_option linter.checkUnivs false in
def expType : Type _ :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    TangentSpace 𝓘(ℝ, E) (1 : G) → G

/-- The Lie group exponential is evaluation of the one-parameter subgroup
at time one. -/
noncomputable def expValue : expType :=
  fun {_ _} _ _ _ _ _ X => gammaValue X 1

def gamma_hasInitialVelocityType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ X : TangentSpace 𝓘(ℝ, E) (1 : G), HasInitialVelocity X (gammaValue X)

def gamma_uniqueType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (γ : ℝ → G),
      HasInitialVelocity X γ → γ = gammaValue X

/-- Joint smoothness in time and the identity tangent vector, with
that fiber modeled on E as in the left-invariant extension interface. -/
def contMDiff_gammaType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × E => gammaValue (G := G) p.2 p.1)

def contMDiff_expType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun X : E => expValue (G := G) X)

def gamma_eq_exp_smulType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (t : ℝ),
      gammaValue X t = expValue (t • X)

def exp_zeroType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    expValue (0 : TangentSpace 𝓘(ℝ, E) (1 : G)) = 1

def exp_negType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ X : TangentSpace 𝓘(ℝ, E) (1 : G), expValue (-X) = (expValue X)⁻¹

def exp_int_smulType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (n : ℤ),
      expValue ((n : ℝ) • X) = expValue X ^ n

end Specs.GeoEleven.Exponential
