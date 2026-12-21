import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MaurerForm

open scoped ContDiff Manifold

namespace Specs.GeoEleven.MaurerCartan

open MaurerForm

/-- The structure equation evaluated on a pair of tangent vectors. The bracket
term uses the convention `[θ, θ](u, v) = 2 [θ(u), θ(v)]`. -/
def maurerCartanType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    ∀ (g : G) (v : Fin 2 → TangentSpace I g),
      let θ := maurerFormValue (E := E) (G := G)
      let u : GroupLieAlgebra I G := θ g (fun _ => v 0)
      let w : GroupLieAlgebra I G := θ g (fun _ => v 1)
      let b : E := (⁅u, w⁆ : GroupLieAlgebra I G)
      Forms.exteriorDerivativeValue I θ g v +
        (1 / 2 : ℝ) • ((2 : ℝ) • b) = 0

/-- The structure equation together with the smoothness, evaluation and
translation laws of the same left Maurer–Cartan form. -/
def maurerCartanFormPropertiesType.{u,v} : Prop :=
  maurerForm_smoothType.{u,v} ∧ maurerForm_leftFrameType.{u,v} ∧
    maurerForm_leftInvariantType.{u,v} ∧ maurerForm_rightEquivariantType.{u,v} ∧
    maurerCartanType.{u,v}

end Specs.GeoEleven.MaurerCartan
