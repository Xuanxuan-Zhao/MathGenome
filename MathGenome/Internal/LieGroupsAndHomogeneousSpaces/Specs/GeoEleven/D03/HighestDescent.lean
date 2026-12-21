import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ConnectedTorusLift
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestCharacters
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.SmoothRepresentation

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.D03.HighestDescent

open AN06.Groups ComplexActions HighestCharacters CharacterDefs SmoothRepresentation

set_option backward.isDefEq.respectTransparency false


/-- On a connected cover the scalar action of the kernel can be tested on any
specified eigenline of the connected torus lift. Complex characters here may
have values outside the unit circle. -/
def eigenlineDescentType : Prop :=
  ∀ {E G F L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
  [ConnectedSpace L] [ChartedSpace F L] [IsManifold 𝓘(ℝ, F) ∞ L]
  [LieGroup 𝓘(ℝ, F) ∞ L],
  ∀ (p : L →* G), GeoElevenSpecs.D02.BasedCover p 1 1 →
    IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (p : L → G) →
    letI : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
    ∀ (T : Subgroup G), TorusDefs.IsMaximalTorusValue T →
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (ρ : ContinuousRepresentation L V), ρ.toRepresentation.IsIrreducible →
    ∀ (χ : connectedTorusLift p T →* ℂ),
      (∃ v : V, v ≠ 0 ∧ ∀ t : connectedTorusLift p T, ρ.toRepresentation t v = χ t • v) →
      (∀ γ : connectedTorusLift p T, (γ : L) ∈ p.ker → ∀ w : V,
        ρ.toRepresentation γ w = χ γ • w) ∧
      ((∀ γ : connectedTorusLift p T, (γ : L) ∈ p.ker → χ γ = 1) ↔
        ∃ σ : ContinuousRepresentation G V,
          σ.toRepresentation.IsIrreducible ∧ σ.toRepresentation.comp p = ρ.toRepresentation ∧
          ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ V),
            letI : ChartedSpace (Matrix (Fin n) (Fin n) ℂ) (MatrixModels.GLValue n ℂ) :=
              MatrixGL.matrixGLChartedSpace n ℂ
            ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
              (matrixRepresentationValue b σ.toRepresentation : G → MatrixModels.GLValue n ℂ)) ∧
      (Descends p ρ ↔ ∀ γ : connectedTorusLift p T, (γ : L) ∈ p.ker → χ γ = 1)

/-- A finite-dimensional irreducible unitary representation descends through a
connected cover precisely when its highest character is trivial on the kernel.
The descended action is irreducible and unitary on the same Hilbert space. -/
def highestCharacterDescentType : Prop :=
  ∀ {E G F L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
  [ConnectedSpace L] [ChartedSpace F L] [IsManifold 𝓘(ℝ, F) ∞ L]
  [LieGroup 𝓘(ℝ, F) ∞ L],
  ∀ (p : L →* G), GeoElevenSpecs.D02.BasedCover p 1 1 →
    IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (p : L → G) →
    letI : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
    ∀ (T : Subgroup G), TorusDefs.IsMaximalTorusValue T →
    ∀ {A B V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [ChartedSpace A T]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B (connectedTorusLift p T)]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (x : TangentSpace 𝓘(ℝ, A) (1 : T)) (ρ : UnitaryRepresentation L V)
      (χ : SmoothCharacterValue B (connectedTorusLift p T)),
      ρ.IsIrreducible →
      IsHighestCharacterOnCover (E := E) (F := F) p x (unitaryToRepresentation ρ) χ →
      (∀ γ : connectedTorusLift p T, (γ : L) ∈ p.ker → ∀ w : V,
        ρ γ w = (characterHomValue χ γ : ℂ) • w) ∧
      ((∃ σ : UnitaryRepresentation G V, σ.IsIrreducible ∧
          σ.toMonoidHom.comp p = ρ.toMonoidHom ∧
          ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ V),
            letI : ChartedSpace (Matrix (Fin n) (Fin n) ℂ) (MatrixModels.GLValue n ℂ) :=
              MatrixGL.matrixGLChartedSpace n ℂ
            ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
              (matrixRepresentationValue b (unitaryToRepresentation σ) : G → MatrixModels.GLValue n ℂ)) ↔
        ∀ γ : connectedTorusLift p T, (γ : L) ∈ p.ker → characterHomValue χ γ = 1)

end Specs.GeoEleven.D03.HighestDescent
