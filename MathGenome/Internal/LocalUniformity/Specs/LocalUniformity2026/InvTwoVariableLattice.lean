import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTwoVariable

namespace LocalUniformity.InvTwoVariableLatticeSpec

open InvExtensionSpec GradedSpec InvTagsSpec InvMultidegreeDataSpec InvSizeSpec InvTwoVariableSpec

universe u v

/-- Coordinate estimates in the integral bases of the ordered model and the
two-tag model. The sheared projection is linear in the input logarithm. -/
def CoordinateBounds {N : NilpotentLieGroup.{u,v}} {t m : ℕ}
    {F : FilteredLieGroup N t} {L : Filtration N (totalDegreeSet 2 t)}
    {b : ComponentBases L} {q : ℕ} {G : GridModel b q (squareZeroSupport : Set _)}
    {A : ℝ} {C : ℕ} (H : SemidirectModel (F := F) G m A C) : Prop :=
  (∀ i j, |(H.coordinates.symm (H.basis.basis i)).1 j| ≤ Q A C) ∧
  (∀ j : Fin m, ∀ i,
    |H.basis.basis.repr (H.coordinates (Pi.single j (1 : ℝ), 0)) i| ≤ Q A C) ∧
  ∀ x : Fin m → ℝ, ∃ P : H.group.Algebra →ₗ[ℝ] G.group.Algebra,
    (∀ X, P X =
      G.group.log (H.projection (H.tagExp (shear x (H.coordinates.symm X).2)))) ∧
    ((∀ j, |x j| ≤ 2) → ∀ i k, |G.basis.basis.repr (P (H.basis.basis i)) k| ≤ Q A C)

/-- The ordered model and its coordinate bounds are uniform before choosing
the trajectory coefficients, chart windows, and observable. -/
def existsControlledModelStatement : Prop :=
  ∀ t c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) {d : ℕ} {M : FilteredNilmanifold N t}
      (B : AdaptedIntegralBasis M d) {L : Filtration N (totalDegreeSet 2 t)}
      {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _)),
      0 < t → ControlledModel B A c →
      UsesOriginalLayers M.toFilteredLieGroup L → IsControlledBasis b B A c →
      0 < q → (q : ℝ) ≤ Q A c → ControlledModel G.basis A c →
      ControlledComponentCoordinates G A c →
      ∀ m, ControlledCount A c m →
      ∃ H : SemidirectModel (F := M.toFilteredLieGroup) G m A C, CoordinateBounds H

end LocalUniformity.InvTwoVariableLatticeSpec
