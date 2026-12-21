import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NomizuConstruction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.LeviCivitaBasic

open Function
open scoped ContDiff Manifold

namespace Specs.GeoEleven.ReductiveLeviCivita

open _root_.GeoEleven ReductiveDefs ReductiveTensors NomizuConstruction AffineDefs LeviCivitaBasic

/-- Each invariant inner product extends to a homogeneous metric whose Levi-Civita
connection is invariant and has the displayed Nomizu map in the quotient frame. -/
def reductiveLeviCivitaType.{u,v} : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G)
    (P : ReductivePresentationValue (E := E) H),
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ (B : Submodule ℝ E) (c : ChartedSpace B (G ⧸ H)),
      letI := c
      ∃ m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H),
        letI := m
        let I := 𝓘(ℝ, E)
        let J := 𝓘(ℝ, B)
        let π : G → G ⧸ H := QuotientGroup.mk
        let o := π 1
        SmoothSubmersion I J π ∧
        ∃ (hs : SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) J)
          (hb : ∀ g : G, Bijective
            ((frameValue (E := E) (H := H) (B := B) g).toLinearMap.comp P.m.subtype))
          (e : P.m ≃ₗ[ℝ] TangentSpace J o),
          (∀ x : P.m, e x = mfderiv I J π (1 : G) x.val) ∧
          ∀ (b : LinearMap.BilinForm ℝ P.m), IsInvariantInnerProductValue P b →
            ∃ (g : InvariantMetric (F := B) hs)
              (C : AffineConnectionValue (M := G ⧸ H) J)
              (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m),
              (∀ x y, g.val.inner o (e x) (e y) = b x y) ∧
              IsLeviCivitaValue g.val C ∧
              EquivariantValue P α ∧
              RealizesValue P α hs hb C ∧
              ∀ x y z,
                2 * b (α x y) z =
                  b (bracketMValue P x y) z - b (bracketMValue P y z) x +
                    b (bracketMValue P z x) y

end Specs.GeoEleven.ReductiveLeviCivita
