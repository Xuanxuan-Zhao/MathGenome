import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedWeylFinite
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The exponential representatives of the restricted root reflections in D01.11. -/

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.RestrictedReflections

open CartanData AutomorphismLie RestrictedRootDefs RestrictedRotation RestrictedWeyl

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, E) G

/-- For every nonzero vector in a restricted root space, the indicated
exponential belongs to the Cartan normalizer. On the abelian subspace its
Weyl class acts by the Killing-orthogonal reflection. -/
def reflectionConclusion : Prop :=
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
  ∀ (A : G →* identityComponentValue L),
    (∀ g (x : L), (A g).val.val x = Adjoint.adjointLinearValue (E := E) g x) →
  ∀ (a : Submodule ℝ L) (ha : isMaximalAbelianValue L d a)
    (χ : a →ₗ[ℝ] ℝ), χ ∈ restrictedRootsValue L a →
  ∀ Y ∈ rootSpaceValue L a χ, Y ≠ 0 →
    let Hχ := killingDualValue L d a ha.1 χ
    let U := Y + d.theta Y
    let t := Real.pi / Real.sqrt (2 * cartanFormValue L d.theta Y Y * χ Hχ)
    let ρ := cartanActionValue d A
    ∃ n : normalizerValue ρ a,
      n.val.val = Exponential.expValue (E := E) (t • U) ∧
      ∀ H : a, actionValue ρ a (QuotientGroup.mk n) H =
        H - (2 * χ H / χ Hχ) • Hχ

/-- Every restricted root contributes its orthogonal reflection to the Weyl group. -/
def containsReflectionConclusion : Prop :=
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
  ∀ (A : G →* identityComponentValue L),
    (∀ g (x : L), (A g).val.val x = Adjoint.adjointLinearValue (E := E) g x) →
  ∀ (a : Submodule ℝ L) (ha : isMaximalAbelianValue L d a)
    (χ : a →ₗ[ℝ] ℝ), χ ∈ restrictedRootsValue L a →
    let Hχ := killingDualValue L d a ha.1 χ
    let ρ := cartanActionValue d A
    ∃ w : WeylGroupValue ρ a,
      ∀ H : a, actionValue ρ a w H = H - (2 * χ H / χ Hχ) • Hχ

end

def reflectionType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G], reflectionConclusion (E := E) (G := G)

def containsReflectionType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G], containsReflectionConclusion (E := E) (G := G)

end Specs.GeoEleven.D01.RestrictedReflections
