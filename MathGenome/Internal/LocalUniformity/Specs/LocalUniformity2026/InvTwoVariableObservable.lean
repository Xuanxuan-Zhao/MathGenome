import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTwoVariableLattice

open scoped BigOperators

namespace LocalUniformity.InvTwoVariableObservableSpec

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvSizeSpec InvExtensionSpec
open InvTwoVariableSpec InvTwoVariableLatticeSpec InvRankDataSpec.Filtration

noncomputable section

universe u v

/-- Realization of all scalar coordinates on one trajectory in the given ordered model.
The output exponent is uniform in the coefficient sizes and selected chart intervals. -/
def observableStatement : Prop :=
  ∀ t c C : ℕ, ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) {d : ℕ} {M : FilteredNilmanifold N t}
      (B : AdaptedIntegralBasis M d) {L : Filtration N (totalDegreeSet 2 t)}
      {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _)),
      0 < t → ControlledModel G.basis A c →
      ∀ m, ControlledCount A c m →
      ∀ H : SemidirectModel (F := M.toFilteredLieGroup) G m A C, CoordinateBounds H →
      ∀ (r : ℕ) (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin r))
        (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ),
        ControlledVectorObservable G.basis A c Θ → IsUnitVectorObservable Θ →
        HasVectorVerticalFrequency ξ Θ →
        ∃ η : H.filtration.layer (bidegree 1 t) →ₗ[ℝ] ℝ,
          (∀ (Z : H.filtration.layer (bidegree 1 t)),
            ∃ Z' : lieLayerSpace G.space.toFilteredLieGroup t,
              G.group.exp (Z' : G.group.Algebra) =
                H.projection (H.tagExp (H.coordinates.symm (Z : H.group.Algebra)).2) ∧
              η Z = ξ Z') ∧
          (∀ (i : Fin H.dim) (hi : H.basis.basis i ∈ H.filtration.layer (bidegree 1 t)),
            |η ⟨H.basis.basis i, hi⟩| ≤ Q A D) ∧
          ∀ (s : CoefficientLifts B A c)
            (constant : ∀ i : Fin (t + 1), CoefficientSpace M.toFilteredLieGroup i)
            (amplitude : ∀ i : Fin (t + 1), Fin m → CoefficientSpace M.toFilteredLieGroup i)
            (β lo hi : Fin m → ℝ),
            (∀ j, hi j - lo j ≤ 1 / 20) →
            ∃ p : Trajectory H.filtration,
              (∀ h n : ℝ, p.eval ![h,n] =
                (H.tagExp (fun i => n ^ (i.val + 1) • s.lift i.succ (constant i.succ),
                  fun j i => n ^ (i.val + 1) • s.lift i.succ (amplitude i.succ j), 0) : H.group.G) *
                  H.T (Multiplicative.ofAdd (fun j => β j * h))) ∧
              ∀ a : Fin r, ∃ O : H.space.Quotient → ℂ,
                ControlledObservable H.basis A D O ∧
                InvPolySpec.HasVerticalFrequency H.space η O ∧
                (∀ x (g : H.tagGroup), (∀ j, x j ∈ Set.Ico
                  (chartLower (lo j) (hi j)) (chartLower (lo j) (hi j) + 1)) →
                  O (QuotientGroup.mk (H.split (x,g))) =
                    (∏ j, (cutoff (chartLower (lo j) (hi j)) (x j) : ℂ)) *
                      Θ (QuotientGroup.mk (H.projection g)) a) ∧
                ∀ (h : ℤ), (∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Icc (lo j) (hi j)) →
                  ∀ (n : ℝ) (g : G.group.G),
                    HasTwoTagCoordinates G g
                      (fun i => n ^ (i.val + 1) • s.lift i.succ (constant i.succ))
                      (fun i => ∑ j, Int.fract (β j * (h : ℝ)) •
                        (n ^ (i.val + 1) • s.lift i.succ (amplitude i.succ j))) →
                    O (QuotientGroup.mk (p.eval ![(h : ℝ), n])) = Θ (QuotientGroup.mk g) a


end

end LocalUniformity.InvTwoVariableObservableSpec
