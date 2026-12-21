import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedQuotients

open scoped ContDiff Manifold

namespace Specs.GeoEleven.IntegrationOrbits

open MarkedIntegration LieGroups MarkedQuotients

universe e l a b c

section

variable {E : Type e} {L : Type l} {A : Type a}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group L] [TopologicalSpace L] [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L]
  [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- The identity differential of a lift represents the given automorphism under the marking. -/
def LiftsAutomorphism (m : LieGroupMarkingValue E L A) (a : A ≃ₗ⁅ℝ⁆ A)
    (f : SmoothGroupIsoValue (E := E) (F := E) L L) : Prop :=
  ∀ v : GroupLieAlgebra 𝓘(ℝ, E) L, m (groupHomDifferentialValue f.val.toMonoidHom v) = a (m v)

/-- The preassigned lift acts by smooth group automorphisms and by image on discrete
central subgroups. The multiplication law uses composition, with the right factor first. -/
def IsIntegratedAction (m : LieGroupMarkingValue E L A)
    (lift : (A ≃ₗ⁅ℝ⁆ A) → SmoothGroupIsoValue (E := E) (F := E) L L) : Prop :=
  (∀ a, LiftsAutomorphism m a (lift a)) ∧
  (∀ a f, LiftsAutomorphism m a f → f = lift a) ∧
  (lift (LieEquiv.refl (R := ℝ) (L₁ := A))).val = MulEquiv.refl L ∧
  (∀ a b, (lift (a.trans b)).val = (lift a).val.trans (lift b).val) ∧
  (∀ a (Γ : Subgroup L), Γ ≤ Subgroup.center L → IsDiscrete (Γ : Set L) →
    let Δ := Γ.map (lift a).val.toMonoidHom
    Δ ≤ Subgroup.center L ∧ IsDiscrete (Δ : Set L)) ∧
  (∀ Γ : Subgroup L, Γ.map (lift (LieEquiv.refl (R := ℝ) (L₁ := A))).val.toMonoidHom = Γ) ∧
  (∀ a b (Γ : Subgroup L),
    Γ.map (lift (a.trans b)).val.toMonoidHom =
      (Γ.map (lift a).val.toMonoidHom).map (lift b).val.toMonoidHom)

/-- Unmarked smooth isomorphism of the given quotients is exactly the orbit relation. -/
def QuotientOrbitCriterion
    (m : LieGroupMarkingValue E L A)
    (lift : (A ≃ₗ⁅ℝ⁆ A) → SmoothGroupIsoValue (E := E) (F := E) L L) : Prop :=
  ∀ (Γ Δ : Subgroup L) [Γ.Normal] [Δ.Normal]
    {B : Type b} {C : Type c}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [T2Space (L ⧸ Γ)] [SecondCountableTopology (L ⧸ Γ)]
    [ChartedSpace B (L ⧸ Γ)] [IsManifold 𝓘(ℝ, B) ∞ (L ⧸ Γ)]
    [LieGroup 𝓘(ℝ, B) ∞ (L ⧸ Γ)]
    [T2Space (L ⧸ Δ)] [SecondCountableTopology (L ⧸ Δ)]
    [ChartedSpace C (L ⧸ Δ)] [IsManifold 𝓘(ℝ, C) ∞ (L ⧸ Δ)]
    [LieGroup 𝓘(ℝ, C) ∞ (L ⧸ Δ)]
    (mΓ : LieGroupMarkingValue B (L ⧸ Γ) A) (mΔ : LieGroupMarkingValue C (L ⧸ Δ) A),
    IsMarkedQuotientValue m Γ mΓ → IsMarkedQuotientValue m Δ mΔ →
      (Nonempty (SmoothGroupIsoValue (E := B) (F := C) (L ⧸ Γ) (L ⧸ Δ)) ↔
        ∃ a, Γ.map (lift a).val.toMonoidHom = Δ)

end

/-- Integration gives an action of Lie algebra automorphisms and classifies the
unmarked connected integrations through the corresponding orbits of subgroups. -/
def exists_integratedAction_quotientOrbitType : Prop :=
  ∀ {E : Type e} {L : Type l} {A : Type a}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [SimplyConnectedSpace L]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    (m : LieGroupMarkingValue E L A),
    ∃ lift : (A ≃ₗ⁅ℝ⁆ A) → SmoothGroupIsoValue (E := E) (F := E) L L,
      IsIntegratedAction m lift ∧ QuotientOrbitCriterion.{e, l, a, b, c} m lift

end Specs.GeoEleven.IntegrationOrbits
