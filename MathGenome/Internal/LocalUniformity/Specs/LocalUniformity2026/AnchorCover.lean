import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Diam

namespace LocalUniformity.AnchorCoverSpec

open SpRelationSpec
open scoped BigOperators

universe u v w

/-- Appendix D, Lemma D.6. A member is a vertex together with one allowed
prime label. The exceptional set concerns the union of all eligible clusters,
including eligible clusters that are not selected for the cover. -/
noncomputable def anchorCoverStatement : Prop := by
  classical
  exact ∀ k d : ℕ, ∃ C₀ c A : ℕ, 0 < C₀ ∧
    ∀ C : ℕ, C₀ ≤ C →
    ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      {V : Type w} [Fintype V] (W : WindowFamily X.toFilteredLieGroup V)
      (Λ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra)
      (H D T ζ : ℝ) (P : Finset ℕ),
      GridDSpec.ControlledModel X Λ b H → 2 ≤ D → 0 < T → 0 < ζ → ζ ≤ 1 →
      (∀ p ∈ P, GridDSpec.PrimeInBand T p) →
      (H * D) ^ C * T ^ 3 ≤ W.length → (H * D) ^ C ≤ ζ ^ 2 * (P.card : ℝ) →
      let U : Finset (V × ℕ) := Finset.univ ×ˢ P
      let eligible := U.powerset.filter fun F =>
        IsCluster W b Λ T D F ∧ ζ * (P.card : ℝ) ≤ (F.card : ℝ)
      ∃ (cover : Finset (Finset (V × ℕ))) (exceptional : Finset (V × ℕ)),
        (∀ G ∈ cover, G ⊆ U ∧ IsCluster W b Λ T (H ^ c * D) G) ∧
        ((∑ G ∈ cover, G.card : ℕ) : ℝ) ≤
          3 * (Fintype.card V : ℝ) * (P.card : ℝ) +
            (H * D) ^ A * (Fintype.card V : ℝ) / ζ ^ 3 ∧
        (∀ F ∈ eligible, ∀ a ∈ F, ∃ G ∈ cover, a ∈ G ∧ F.card ≤ G.card) ∧
        exceptional ⊆ U ∧
        (exceptional.card : ℝ) ≤ (H * D) ^ A * (Fintype.card V : ℝ) / ζ ^ 3 ∧
        ∀ a ∈ U, a ∉ exceptional →
          IsCluster W b Λ T (H ^ c * D)
            ((eligible.filter fun F => a ∈ F).biUnion id)

end LocalUniformity.AnchorCoverSpec
