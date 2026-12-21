import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveTensors

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ReductivePresentation

open _root_.GeoEleven ReductiveDefs ReductiveTensors

/-- D01.01 for a closed subgroup of a finite-dimensional real Lie group.
The correspondences for a reductive presentation use its complement as the
tangent space at the identity coset, with the action of the entire subgroup. -/
def reductivePresentationType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    let 𝔤 := GroupLieAlgebra 𝓘(ℝ, E) G
    let 𝔥 := subgroupLieSubmoduleValue (E := E) H
    let Q := G ⧸ H
    let π : G → Q := QuotientGroup.mk
    let o : Q := π 1
    (IsCompact (H : Set G) → Nonempty (ReductivePresentationValue (E := E) H)) ∧
    (∀ P : ReductivePresentationValue (E := E) H,
      ∃ (t : T2Space Q) (s : SecondCountableTopology Q) (B : Submodule ℝ E),
        letI := t
        letI := s
        let J := 𝓘(ℝ, B)
        ∃ c : ChartedSpace B Q,
          letI := c
          ∃ m : IsManifold J ∞ Q,
            letI := m
            SmoothSubmersion 𝓘(ℝ, E) J π ∧
            ∃ (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q)
              (e : P.m ≃ₗ[ℝ] TangentSpace J o) (ρ : H →* (P.m ≃ₗ[ℝ] P.m)),
              (∀ v : P.m, e v = mfderiv 𝓘(ℝ, E) J π (1 : G) v.val) ∧
              (∀ h : H, (ρ h).toLinearMap = adjointOnComplementValue P h) ∧
              (∀ (h : H) (v : P.m),
                e (ρ h v) = mfderiv J J (fun x : Q => (h : G) • x) o (e v)) ∧
              (∀ r s, ComplementTensorCorrespondence P hs e ρ r s) ∧
              ComplementMetricCorrespondence P hs e) ∧
    (∀ (m : Submodule ℝ 𝔤), IsCompl 𝔥 m →
      (∀ X Y : 𝔤, X ∈ 𝔥 → Y ∈ m → ⁅X, Y⁆ ∈ m) →
      ∀ h : H, h ∈ connectedComponent (1 : H) →
        m.map (Adjoint.adjointLinearValue (E := E) (h : G)).toLinearMap = m)

end Specs.GeoEleven.ReductivePresentation
