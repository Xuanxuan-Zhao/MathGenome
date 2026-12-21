import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Algebra.Group.Quotient

open Function
open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.LeviQuotient

/-- For the factors of the universal-cover splitting, the descended projection
is a surjective submersion, and its induced group equivalence is a
diffeomorphism for the smooth quotient structures. -/
def leviQuotientType : Prop :=
  ∀ {E F U G S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group U] [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
    [ChartedSpace E U] [IsManifold 𝓘(ℝ, E) ∞ U] [LieGroup 𝓘(ℝ, E) ∞ U]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group S] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace F S] [IsManifold 𝓘(ℝ, F) ∞ S] [LieGroup 𝓘(ℝ, F) ∞ S],
    let I := 𝓘(ℝ, E)
    let J := 𝓘(ℝ, F)
    ∀ (π : U →* G) (p : U →* S) (i : S →* U),
      Surjective π → IsLocalDiffeomorph I I ∞ π →
      _root_.GeoEleven.SmoothSubmersion I J p →
      ContMDiff J I ∞ i → RightInverse i p →
      let Δ := π.ker.map p
      let RG := p.ker.map π
      ∀ (hz : Δ ≤ Subgroup.center S) (hn : RG.Normal),
        IsClosed (Δ : Set S) → IsClosed (RG : Set G) →
        RG.comap π = Δ.comap p →
        letI := Subgroup.normal_of_le_center hz
        letI := hn
        T2Space (G ⧸ RG) ∧ SecondCountableTopology (G ⧸ RG) ∧
        T2Space (S ⧸ Δ) ∧ SecondCountableTopology (S ⧸ Δ) ∧
        ∃ (B : Submodule ℝ E) (C : Submodule ℝ F)
          (cG : ChartedSpace B (G ⧸ RG)) (cS : ChartedSpace C (S ⧸ Δ)),
          letI := cG
          letI := cS
          let K := 𝓘(ℝ, B)
          let L := 𝓘(ℝ, C)
          ∃ (_ : IsManifold K ∞ (G ⧸ RG)) (_ : LieGroup K ∞ (G ⧸ RG))
            (_ : IsManifold L ∞ (S ⧸ Δ)) (_ : LieGroup L ∞ (S ⧸ Δ)),
            _root_.GeoEleven.SmoothSubmersion I K (QuotientGroup.mk : G → G ⧸ RG) ∧
            _root_.GeoEleven.SmoothSubmersion J L (QuotientGroup.mk : S → S ⧸ Δ) ∧
            ∃ (q : G →* S ⧸ Δ) (e : (G ⧸ RG) ≃* (S ⧸ Δ))
              (d : Diffeomorph K L (G ⧸ RG) (S ⧸ Δ) ∞),
              _root_.GeoEleven.SmoothSubmersion I L q ∧ Surjective q ∧ q.ker = RG ∧
              (∀ x : U, q (π x) = QuotientGroup.mk (p x)) ∧
              (∀ x : G, e (QuotientGroup.mk x) = q x) ∧ ∀ x, d x = e x

end Specs.GeoEleven.D02.LeviQuotient
