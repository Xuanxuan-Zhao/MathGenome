import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ProperOrbit
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.BilinearForm.Properties

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.NormalSlice

open SmoothActions

section
variable {E G F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]

/-- The tangent to the orbit, written in the model of the preferred chart at the base point. -/
noncomputable abbrev orbitTangent (x : M) : Submodule ℝ F :=
  (LinearMap.range (leftOrbitDifferentialValue (E := E) (G := G) 𝓘(ℝ, F) x).toLinearMap).map
    (tangentSpaceCastModel 𝓘(ℝ, F) x).toLinearMap

/-- The stabilizer differential, written in the same tangent coordinates. -/
noncomputable def stabilizerDifferential (x : M) (h : leftStabilizerValue (G := G) x) :
    F →L[ℝ] F :=
  (tangentSpaceCastModel 𝓘(ℝ, F) ((h : G) • x)) ∘L
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun y : M => (h : G) • y) x ∘L
    (tangentSpaceCastModel 𝓘(ℝ, F) x).symm

end

/-- A smooth proper action has a local equivariant normal parametrization at each point.
The positive definite invariant form defines the norm by the square root of its diagonal.
The slice is represented by a map smooth on the open ball, with its derivative at zero
written using the canonical tangent model identifications. -/
def exists_normalSliceType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, F) ∞ M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M → ∀ x : M,
    let H := leftStabilizerValue (G := G) x
    let T := orbitTangent (E := E) (G := G) x
    let V := F ⧸ T
    letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
    ∃ (ρ : H →* (V ≃ₗ[ℝ] V)) (b : LinearMap.BilinForm ℝ V) (j : V →L[ℝ] F),
      (∀ h u, ρ h (T.mkQ u) = T.mkQ (stabilizerDifferential x h u)) ∧
      b.IsSymm ∧ (∀ v ≠ 0, 0 < b v v) ∧ (∀ h v w, b (ρ h v) (ρ h w) = b v w) ∧
      (∀ v, T.mkQ (j v) = v) ∧ (∀ h v, j (ρ h v) = stabilizerDifferential x h (j v)) ∧
      ∃ r : ℝ, 0 < r ∧
        let B : Set V := {v | Real.sqrt (b v v) < r}
        ∃ s : V → M,
          ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ s B ∧ s 0 = x ∧
          (tangentSpaceCastModel 𝓘(ℝ, F) (s 0)) ∘L
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) s 0 ∘L
            (tangentSpaceCastModel 𝓘(ℝ, V) (0 : V)).symm = j ∧
          ∀ h v, v ∈ B → s (ρ h v) = (h : G) • s v

end Specs.GeoEleven.NormalSlice
