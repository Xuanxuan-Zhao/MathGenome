import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverLoops
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DiscreteQuotient
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Monodromy

open scoped ContDiff Manifold
open Function

namespace GeoElevenSpecs.D02.ConnectedCovers

/-- The canonical quotient inherits the covering, and its based loops are
precisely those whose endpoints upstairs belong to the chosen subgroup. -/
def quotientCoverType : Prop :=
  ∀ {C G : Type*} [Group C] [Group G] [TopologicalSpace C] [TopologicalSpace G]
    [IsTopologicalGroup C] (f : C →* G) (hf : BasedUniversalCover f 1 1)
    (hc : f.ker ≤ Subgroup.center C) (Γ : Subgroup C) (hΓ : Γ ≤ f.ker),
    letI := Γ.normal_of_le_center (hΓ.trans hc)
    let q := QuotientGroup.lift Γ f hΓ
    ∃ hq : BasedCover q 1 1, ConnectedSpace (C ⧸ Γ) ∧
      ∃ endpoint : Pi1 G (1 : G) ≃* f.ker,
        (∀ a : Path (1 : G) 1,
          (endpoint (P202Specs.Topology.loopClass a) : C) =
            hf.1.1.liftPath a 1 (a.source.trans f.map_one.symm) 1) ∧
        P202Specs.Topology.fiberSubgroup ⟨q, hq.1.continuous⟩ 1 ⟨1, hq.2.2⟩ =
          (Γ.comap f.ker.subtype).comap endpoint.toMonoidHom

/-- Every connected based cover is equivalent over the base to exactly one
quotient by a subgroup of the universal kernel. -/
def classifyConnectedBasedCoverType : Prop :=
  ∀ {C G D : Type*} [Group C] [Group G] [TopologicalSpace C] [TopologicalSpace G]
    [TopologicalSpace D] [IsTopologicalGroup C] [LocallyPathConnectedSpace G]
    [ConnectedSpace D] (f : C →* G) (hf : BasedUniversalCover f 1 1)
    (hc : f.ker ≤ Subgroup.center C) (r : D → G) (d : D), BasedCover r d 1 →
    ∃! Γ : {Γ : Subgroup C // Γ ≤ f.ker},
      letI := Γ.1.normal_of_le_center (Γ.2.trans hc)
      BasedCoverEquiv (QuotientGroup.lift Γ.1 f Γ.2) r 1 d

/-- The smooth central quotient has a locally diffeomorphic projection to
the base, and equivalences with other lifted smooth covers are smooth. -/
def smoothQuotientCoverType : Prop :=
  ∀ {E C G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group C] [Group G] [TopologicalSpace C] [TopologicalSpace G]
    [T2Space C] [SecondCountableTopology C]
    [ChartedSpace E C] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ C]
    [LieGroup 𝓘(ℝ, E) ∞ C] (f : C →* G) (hf : BasedUniversalCover f 1 1)
    (hc : f.ker ≤ Subgroup.center C),
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f : C → G) →
    ∀ (Γ : Subgroup C) (hΓ : Γ ≤ f.ker),
    letI := Γ.normal_of_le_center (hΓ.trans hc)
    let Q := C ⧸ Γ
    let q := QuotientGroup.lift Γ f hΓ
    let π := QuotientGroup.mk' Γ
    T2Space Q ∧ SecondCountableTopology Q ∧
    ∃ (B : Submodule ℝ E) (charts : ChartedSpace B Q),
      letI := charts
      IsManifold 𝓘(ℝ, B) ∞ Q ∧ LieGroup 𝓘(ℝ, B) ∞ Q ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (π : C → Q) ∧
      IsLocalDiffeomorph 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ (q : Q → G) ∧
      (∀ {F D : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        [TopologicalSpace D] [ChartedSpace F D] (r : D → G),
        IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r →
        ∀ H : Q ≃ₜ D, (∀ x, r (H x) = q x) →
          ∃ A : Q ≃ₘ⟮𝓘(ℝ, B), 𝓘(ℝ, F)⟯ D, ∀ x, A x = H x)

/-- A pointed cover equivalence respects any Lie group laws lifting the
multiplication on the base. This only requires their topological group laws. -/
def coverEquivMapMulType : Prop :=
  ∀ {Q D G : Type*} [Group Q] [Group D] [Group G]
    [TopologicalSpace Q] [TopologicalSpace D] [TopologicalSpace G]
    [IsTopologicalGroup Q] [IsTopologicalGroup D] [ConnectedSpace Q]
    (q : Q →* G) (r : D →* G), IsCoveringMap r →
    ∀ H : Q ≃ₜ D, H 1 = 1 → (∀ x, r (H x) = q x) →
      ∀ x y, H (x * y) = H x * H y

end GeoElevenSpecs.D02.ConnectedCovers
