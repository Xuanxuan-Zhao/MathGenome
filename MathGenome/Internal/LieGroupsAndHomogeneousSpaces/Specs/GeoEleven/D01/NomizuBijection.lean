import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NomizuConstruction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ConnectionDifference

open Function
open scoped ContDiff Manifold

namespace Specs.GeoEleven.NomizuBijection

open ReductiveDefs NomizuConstruction AffineDefs ConnectionDifference TensorFields

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] {H : Subgroup G}

private theorem zero_equivariant (P : ReductivePresentationValue (E := E) H) :
    EquivariantValue P 0 := by
  intro h v w
  simp

/-- The parameter of the canonical connection of the reductive presentation. -/
def zeroParameter (P : ReductivePresentationValue (E := E) H) :
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m // EquivariantValue P α} :=
  ⟨0, zero_equivariant P⟩

/-- The Nomizu correspondence on the smooth coset manifold. The forward map realizes
the lifted-frame derivative, and the inverse reads the difference from the canonical
connection at the identity coset in the coordinates given by the quotient differential. -/
def nomizuBijectionType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (P : ReductivePresentationValue (E := E) H),
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ (B : Submodule ℝ E) (c : ChartedSpace B (G ⧸ H)),
      letI := c
      ∃ m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H),
        letI := m
        let J := 𝓘(ℝ, B)
        let π : G → G ⧸ H := QuotientGroup.mk
        let o := π 1
        GeoEleven.SmoothSubmersion 𝓘(ℝ, E) J π ∧
        ∃ (hs : SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) J)
          (hb : ∀ g : G, Bijective
            ((frameValue (E := E) (H := H) (B := B) g).toLinearMap.comp P.m.subtype))
          (e : P.m ≃ₗ[ℝ] TangentSpace J o),
          (∀ v : P.m, e v = mfderiv 𝓘(ℝ, E) J π (1 : G) v.val) ∧
          ∃ correspondence :
            {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m // EquivariantValue P α} ≃
            {A : AffineConnectionValue (M := G ⧸ H) J //
              InvariantAffineConnectionValue (leftActionValue hs) A},
            (∀ α, RealizesValue P α.val hs hb (correspondence α).val) ∧
            ∀ (A : {A : AffineConnectionValue (M := G ⧸ H) J //
                InvariantAffineConnectionValue (leftActionValue hs) A})
              (T : SmoothTensorFieldValue 1 2 B (G ⧸ H)),
              RepresentsDifferenceValue A.val (correspondence (zeroParameter P)).val T.val →
              ∀ v w : P.m, e ((correspondence.symm A).val v w) =
                contractValue (V := TangentSpace J o) (T.val o) (e v) (e w)

end

end Specs.GeoEleven.NomizuBijection
