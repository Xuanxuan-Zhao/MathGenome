import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLieAtlas

/-! TOP-06, transport. Use the Mathlib realization of BLieAtlas, with
finite-dimensional parameters in local coordinates. Smoothness at the
closed piece means smooth extensions around its points. -/
open scoped Manifold ContDiff
open Set
namespace JointTopology.Bundles.BGroupODE
noncomputable section
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type v} [Group G] [TopologicalSpace G] [ChartedSpace E G]

def rightD (g : G) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun h : G => h * g) (1 : G)

/-- E is the model fiber TangentSpace at the identity. -/
def Solves (ξ : ℝ → E) (J : Set ℝ) (γ : ℝ → G) : Prop :=
  ∀ t ∈ J, HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ,E) γ J t
    ((rightD (E := E) (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ t)) : ℝ →L[ℝ] E)

def uniqueType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type v} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G]
    (ξ : ℝ → E) (J : Set ℝ), OrdConnected J → ∀ γ η : ℝ → G,
    Solves ξ J γ → Solves ξ J η → ∀ s ∈ J, γ s = η s → EqOn γ η J

/-- A single smooth family for all initial times and states, on a
parameter neighborhood uniform over the compact piece. -/
def evolutionType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type v} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G]
    {P : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (ξ : ℝ × P → E) (p : P) (J : Set ℝ), IsCompact J → OrdConnected J →
    ∀ D : Set (ℝ × P), IsOpen D → (∀ t ∈ J, (t,p) ∈ D) → ContDiffOn ℝ ∞ ξ D →
    ∃ V : Set P, IsOpen V ∧ p ∈ V ∧
    ∃ F : (ℝ × ℝ × P) × G → G,
    ∀ q ∈ V, ∀ s ∈ J, ∀ g : G,
      F ((s,s,q),g) = g ∧
      Solves (fun t => ξ (t,q)) J (fun t => F ((t,s,q),g)) ∧
      ∀ t ∈ J, ContMDiffAt (𝓘(ℝ,ℝ × ℝ × P).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F ((t,s,q),g)

end
end JointTopology.Bundles.BGroupODE
