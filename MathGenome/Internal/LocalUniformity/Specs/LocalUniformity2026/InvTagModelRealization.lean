import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModelAlgebra
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvGrid

namespace LocalUniformity.InvTagModelRealizationSpec

open GradedSpec InvSizeSpec InvExtensionSpec InvMultidegreeDataSpec InvTagsSpec
open InvRankDataSpec.Filtration InvTagModelAlgebraSpec InvTagModelSpec

noncomputable section

universe u v

/-- A controlled realization of the weighted paired Lie algebra with a common
logarithmic grid subordinate to both target lattices. -/
def realizePairedModelStatement : Prop :=
  ∀ t c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N t)
      (B : AdaptedIntegralBasis X d) (l : ℕ) (s : CoefficientLifts B A c),
      0 < t → 0 < l → RankAtMost X.toFilteredLieGroup l → ControlledModel B A c →
      ∀ (W L P : ∀ i, Submodule ℝ (CoefficientSpace X.toFilteredLieGroup i)),
        (∀ i : Fin (t + 1), 0 < i.val →
          ControlledLiftedSpace s i (W i) ∧ ControlledLiftedSpace s i (L i) ∧
            ControlledLiftedSpace s i (P i)) →
        ∀ (D : Filtration N (totalDegreeSet 2 t)) (b : ComponentBases D) (q : ℕ)
          (G : GridModel b q (squareZeroSupport : Set _))
          (hD : UsesOriginalLayers X.toFilteredLieGroup D),
          IsControlledBasis b B A c → 0 < q → (q : ℝ) ≤ Q A c →
          ControlledModel G.basis A c → HasControlledComponentCoordinates G A c →
          let S := pairedGenerators G hD s.lift W L P
          ∃ (H : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold H t)
            (e : ℕ) (E : AdaptedIntegralBasis Y e)
            (ι : H.Algebra →ₗ⁅ℝ⁆ (N.Algebra × G.group.Algebra))
            (p : H.G →* N.G) (r : H.G →* G.group.G),
            Function.Injective ι ∧
            (∀ i, 0 < i → ι '' Y.lieLayer i = (generatedLayer S i : Set _)) ∧
            (∀ z, p (H.exp z) = N.exp (ι z).1) ∧
            (∀ z, r (H.exp z) = G.group.exp (ι z).2) ∧
            Y.lattice ≤ X.lattice.comap p ∧ Y.lattice ≤ G.space.lattice.comap r ∧
            ControlledModel E A C ∧
            (∀ i j, RationalEntryHeightAtMost (B.basis.repr (ι (E.basis i)).1 j) (Q A C)) ∧
            (∀ i j, RationalEntryHeightAtMost (G.basis.basis.repr (ι (E.basis i)).2 j) (Q A C))

end

end LocalUniformity.InvTagModelRealizationSpec
