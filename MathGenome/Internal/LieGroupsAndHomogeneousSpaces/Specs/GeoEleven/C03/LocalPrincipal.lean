import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SliceSphere

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.LocalPrincipal

open SmoothActions OrbitTypes

/-- The least occurring type on a region of the orbit space. -/
def LeastTypeOn {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
    (U : Set (LeftOrbitSpaceValue G M)) (a : OrbitTypeValue G) : Prop :=
  (U ∩ orbitTypeLocusValue a).Nonempty ∧
    ∀ q ∈ U, orbitTypeSubconjugateValue a (quotientOrbitTypeValue q)

/-- The full principal orbit type conclusion used in the induction hypothesis. -/
def PrincipalOrbitConclusion {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] :
    Prop :=
  ∃ a : OrbitTypeValue G,
    LeastTypeOn (M := M) univ a ∧
    (∀ b, LeastTypeOn (M := M) univ b → b = a) ∧
    IsOpen (leftOrbitProjectionValue ⁻¹' orbitTypeLocusValue (M := M) a) ∧
    Dense (leftOrbitProjectionValue ⁻¹' orbitTypeLocusValue (M := M) a) ∧
    IsOpen (orbitTypeLocusValue (M := M) a) ∧
    Dense (orbitTypeLocusValue (M := M) a) ∧
    IsConnected (orbitTypeLocusValue (M := M) a)

universe e g f m

/-- The induction hypothesis for lower-dimensional actions. The model for the
space acted on can be taken in the base universe, which contains the Euclidean
models of the slice spheres. The manifolds themselves need not be small. -/
def PrincipalOrbitBelow (n : ℕ) : Prop :=
  ∀ {A : Type e} {H : Type g} {B : Type} {N : Type f}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace A H] [LieGroup 𝓘(ℝ, A) ∞ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace B N]
    [IsManifold 𝓘(ℝ, B) ∞ N] [MulAction H N],
    Module.finrank ℝ B < n →
    SmoothLeftActionValue (E := A) (G := H) (M := N) 𝓘(ℝ, B) →
    ProperLeftActionValue H N →
    ConnectedSpace (LeftOrbitSpaceValue H N) →
    PrincipalOrbitConclusion (G := H) (M := N)

/-- Each orbit has an open quotient neighborhood with a least occurring
ambient orbit type, whose locus is open, relatively dense, and connected. -/
def localPrincipalType : Prop :=
  ∀ {E : Type e} {G : Type g} {F : Type f} {M : Type m}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M],
    PrincipalOrbitBelow.{e,g,f} (Module.finrank ℝ F) →
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M →
    ∀ q₀ : LeftOrbitSpaceValue G M,
      ∃ (U : Set (LeftOrbitSpaceValue G M)) (a : OrbitTypeValue G),
        IsOpen U ∧ q₀ ∈ U ∧ LeastTypeOn U a ∧
        IsOpen (U ∩ orbitTypeLocusValue a) ∧
        U ⊆ closure (U ∩ orbitTypeLocusValue a) ∧
        IsConnected (U ∩ orbitTypeLocusValue a)

end Specs.GeoEleven.LocalPrincipal
