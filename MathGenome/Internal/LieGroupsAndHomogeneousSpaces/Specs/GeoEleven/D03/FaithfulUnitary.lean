import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.IsometryMatrices

open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Specs.GeoEleven.D03.FaithfulUnitary

open _root_.GeoEleven
open MatrixModels IsometryMatrices

set_option backward.isDefEq.respectTransparency false in
/-- A compact real Lie group is smoothly and faithfully represented in a unitary
matrix group, with its image an embedded Lie subgroup and its inverse smooth. -/
def faithfulUnitaryType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [CompactSpace G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∃ n : ℕ, 0 < n ∧
      let R := Matrix (Fin n) (Fin n) ℂ
      let A := IsometryModel R
      let U := UValue n
      letI : ChartedSpace R Rˣ := MatrixGL.matrixGLChartedSpace n ℂ
      ∃ c : ChartedSpace A U,
        letI := c
        IsSliceAtlas (E := R) (IsometryNormalModel R) (U : Set Rˣ) c ∧
        IsManifold 𝓘(ℝ, A) ∞ U ∧ LieGroup 𝓘(ℝ, A) ∞ U ∧
        ∃ ρ : G →* U,
          Function.Injective ρ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ ρ ∧
          IsClosed (ρ.range : Set U) ∧
          ∃ (B : Submodule ℝ A) (d : ChartedSpace B ρ.range),
            letI := d
            IsManifold 𝓘(ℝ, B) ∞ ρ.range ∧ LieGroup 𝓘(ℝ, B) ∞ ρ.range ∧
            SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, A) (ρ.range.subtype : ρ.range → U) ∧
            ∃ e : G ≃* ρ.range,
              (∀ g, (e g : U) = ρ g) ∧
              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ e ∧
              ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ e.symm

end Specs.GeoEleven.D03.FaithfulUnitary
