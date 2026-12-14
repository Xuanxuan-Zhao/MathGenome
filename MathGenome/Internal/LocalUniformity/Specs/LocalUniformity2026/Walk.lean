import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpClosed

namespace LocalUniformity.WalkSpec

open SpRecordsSpec SpClosedSpec Filter

universe u v w z

/-- At a structurally large lifted length, every trajectory splits and the
two parts satisfy the exact comparisons with the prescribed edge factors. -/
def statement : Prop :=
  ∀ (k d : ℕ) (C' : ℝ), 4 < C' → ∃ C_h C_split : ℕ,
    ∀ (K c C C_V : ℝ) (P : PositionBounds) (B : ℝ → ℝ),
      0 < c → 0 < C_V → Subpower B →
      ∀ᶠ n in atTop,
        ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
          {V : Type w} {E : Type z} [Fintype V] [Fintype E]
          (G : ComparisonGraph X d V E P) (A : Lift G)
          (δ modelHeight : ℝ) (j : ℕ),
          n = SpScaleSpec.N G.Y G.windows.length →
          (Fintype.card V : ℝ) ≤ C_V * n →
          CountRange K c C B n G.T δ (primeCount G.T : ℝ) G.J₀ j →
          WalkLength C' n G.T j →
          (∀ a, δ * (primeCount G.T : ℝ) ^ 2 ≤ outDegree G.incidence a) →
          GridDSpec.ControlledModel X G.lattice G.basis modelHeight →
          modelHeight ≤ B n →
          (∀ e, X.IsAdapted (liftError A e) ∧
            ∃ c₀ : Fin (k + 1) → Fin d → ℝ,
              (∀ i l, |c₀ i l| ≤ B n) ∧
              ∀ t l, G.basis.repr (N.log (liftError A e t)) l =
                ∑ i : Fin (k + 1),
                  ((G.incidence.q e : ℝ) * t / liftLength A -
                    SpRelationSpec.position G.windows (G.incidence.src e)) ^ (i : ℕ) * c₀ i l) →
          n ^ C_h ≤ liftLength A →
          HasSplit A C_split

end LocalUniformity.WalkSpec
