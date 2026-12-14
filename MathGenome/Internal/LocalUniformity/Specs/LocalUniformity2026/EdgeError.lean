import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Diam

namespace LocalUniformity.EdgeErrorSpec

open GridDSpec SpRelationSpec
open FilteredNilmanifold (dilate)

universe u v w

/-- A matched label in the two anchoring clusters, with its three comparisons. -/
def HasMatch {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k}
    {V : Type w} (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (T D : ℝ) (Sx Sy : Finset (V × ℕ))
    (p q r : ℕ) (βx βy : ℝ → N.G) : Prop :=
  ∃ x' y' : V, (x', r) ∈ Sx ∧ (y', r) ∈ Sy ∧
    ∃ A B E a b' c : ℝ → N.G,
      HasDiameter F b (window W x') D A ∧
      HasDiameter F b (window W y') D B ∧
      F.OnGrid 1 Λ a ∧ F.OnGrid 1 Λ b' ∧
      (∀ t, dilate (r : ℝ) βx t = A t * W.trajectory x' t * a t) ∧
      (∀ t, dilate (r : ℝ) βy t = B t * W.trajectory y' t * b' t) ∧
      Comparison W b Λ T D (x', p) (y', q) E c

/-- Appendix D, Lemma D.5. For a fixed terminal vertex and fixed scales, one
exceptional set works for every edge, choice of anchoring clusters and roots,
and family of labels. The nonobstruction hypothesis is needed at the terminal
vertex. The root diameter parameters allow the comparisons at members outside
the given labels to have their own bounds. -/
def preservingEdgeErrorStatement : Prop :=
  ∀ k d : ℕ, ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C →
    ∀ {N : NilpotentLieGroup.{u,v}} {V : Type w}
      (X : FilteredNilmanifold N k) (Λ : Subgroup N.G)
      (b : Module.Basis (Fin d) ℝ N.Algebra)
      (W : WindowFamily X.toFilteredLieGroup V) (H T D : ℝ),
      ControlledModel X Λ b H → 0 < T → 2 ≤ D →
      (H * D) ^ C * T ^ 4 ≤ W.length →
      ∀ y : V, ¬ UnitGridObstruction X b (W.trajectory y) (window W y) ((H * D) ^ C) →
      ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ (H * D) ^ K ∧
        (∀ p ∈ bad, PrimeInBand T p) ∧
        ∀ (x : V) (p q ℓ : ℕ) (Ee γe βx βy : ℝ → N.G)
          (Sx Sy : Finset (V × ℕ)) (ax : ↥Sx) (ay : ↥Sy) (Dx Dy : ℝ)
          (labels : Finset ℕ),
          p ∉ bad →
          Comparison W b Λ T D (x, p) (y, q) Ee γe →
          IsCluster W b Λ T D Sx → IsCluster W b Λ T D Sy →
          ax.val = (x, ℓ) → ay.val = (y, ℓ) →
          IsRootAt W b Λ Dx Sx ax βx → IsRootAt W b Λ Dy Sy ay βy →
          (H * D) ^ C < (labels.card : ℝ) →
          (∀ r ∈ labels, HasMatch W b Λ T D Sx Sy p q r βx βy) →
          ∃ ρ : ℝ → N.G, X.OnGrid 1 Λ ρ ∧
            ∀ t, dilate (q : ℝ) βx t = Ee (t / (ℓ : ℝ)) * dilate (p : ℝ) βy t * ρ t

end LocalUniformity.EdgeErrorSpec
