import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeGrids

namespace LocalUniformity.InvPolarizeDescentSpec

open InvPolySpec InvMultidegreeDataSpec InvPolarizeSpec InvPolarizeTagsSpec
open GradedSpec InvPolarizeGridsSpec InvSizeSpec

noncomputable section


set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

/-- Matching vertical phases give one observable per coordinate on the proper-tag quotient. -/
def descendDiagonalProductStatement.{u,v} : Prop :=
    ∀ {N : NilpotentLieGroup.{u,v}} {t k : ℕ} {L : Filtration N (inputDegree t)}
      {M : FilteredNilmanifold N k} {bg : ComponentBases L} {qg : ℕ} {qs : ℕ},
    ∀ (G : GridModel bg qg Set.univ)
    {bs : ComponentBases (slotFiltration L)}
    (P : GridModel bs qs (squareFree t : Set _))
    (R : GridModel bg qg (properInputTags t : Set _))
    (eG : G.group.G →* N.G) (iG : G.group.G →* P.group.G)
    (qG : G.group.G →* R.group.G)
    (hq : Function.Surjective qG) (hlat : G.space.lattice.map qG = R.space.lattice)
    (he : ∀ x : supported L Set.univ, eG (G.expCoordinates x) = N.exp (evaluate L x.val))
    (hi : ∀ x : supported L Set.univ, ∃ y : supported (slotFiltration L) (squareFree t : Set _),
      y.val = substituteTags (L := L) x.val ∧ iG (G.group.exp (G.coordinates x)) = P.group.exp (P.coordinates y))
    (hr : ∀ x : supported L Set.univ, ∃ y : supported L (properInputTags t : Set _),
      y.val = project L (properInputTags t : Set _) x.val ∧ qG (G.group.exp (G.coordinates x)) = R.group.exp (R.coordinates y))
    (hmap : ∀ g ∈ G.space.lattice, eG g ∈ M.lattice ∧ iG g ∈ P.space.lattice)
    (s : ℕ) (hn : N.lowerCentral (s + 1) = ⊥) (a : N.G)
    (F : M.Quotient → ℂ) (η : L.layer (inputTop t) →ₗ[ℝ] ℝ)
    (hF : HasVerticalFrequency M η F)
    {m : ℕ} (χ : P.space.Quotient → EuclideanSpace ℂ (Fin m))
    (T : Submodule ℝ P.group.Algebra) (ξ : T →ₗ[ℝ] ℝ)
    (hT : ∀ z, z ∈ T ↔ z ∈ P.space.lieLayer (t + 1))
    (hχ : HasVectorVerticalFrequency ξ χ)
    (hξ : ∀ z : T, ∀ w : L.layer (inputTop t),
      (w : N.Algebra) = ((P.coordinates.symm z.val).val (fullTag t) : N.Algebra) →
      ξ z = η w / (t.factorial : ℝ)),
    ∃ f : Fin m → R.space.Quotient → ℂ, ∀ j (g : G.group.G),
      f j (QuotientGroup.mk (qG g)) =
        F (QuotientGroup.mk (a * eG g)) * conjugate (χ (QuotientGroup.mk (iG g)) j)

/-- The descended observables have uniform supremum and Lipschitz bounds on the shared model. -/
def descendDiagonalProductControlledStatement.{u,v} : Prop :=
  ∀ t k s c : ℕ, ∃ C : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {L : Filtration N (inputDegree t)}
      {M : FilteredNilmanifold N k} {bg : ComponentBases L} {qg qs : ℕ}
      (B : AdaptedIntegralBasis M d) (A : ℝ),
    ∀ (G : GridModel bg qg Set.univ)
    (P : GridModel (slotBases bg) qs (squareFree t : Set _))
    (R : GridModel bg qg (properInputTags t : Set _))
    (eG : G.group.G →* N.G) (iG : G.group.G →* P.group.G)
    (qG : G.group.G →* R.group.G)
    (hq : Function.Surjective qG) (hlat : G.space.lattice.map qG = R.space.lattice)
    (he : ∀ x : supported L Set.univ, eG (G.expCoordinates x) = N.exp (evaluate L x.val))
    (hi : ∀ x : supported L Set.univ, ∃ y : supported (slotFiltration L) (squareFree t : Set _),
      y.val = substituteTags (L := L) x.val ∧ iG (G.group.exp (G.coordinates x)) = P.group.exp (P.coordinates y))
    (hr : ∀ x : supported L Set.univ, ∃ y : supported L (properInputTags t : Set _),
      y.val = project L (properInputTags t : Set _) x.val ∧ qG (G.group.exp (G.coordinates x)) = R.group.exp (R.coordinates y))
    (hmap : ∀ g ∈ G.space.lattice, eG g ∈ M.lattice ∧ iG g ∈ P.space.lattice)
    (hn : N.lowerCentral (s + 1) = ⊥) (a : N.G)
    (F : M.Quotient → ℂ) (η : L.layer (inputTop t) →ₗ[ℝ] ℝ)
    (hF : HasVerticalFrequency M η F)
    {m : ℕ} (χ : P.space.Quotient → EuclideanSpace ℂ (Fin m))
    (T : Submodule ℝ P.group.Algebra) (ξ : T →ₗ[ℝ] ℝ)
    (hT : ∀ z, z ∈ T ↔ z ∈ P.space.lieLayer (t + 1))
    (hχ : HasVectorVerticalFrequency ξ χ)
    (hξ : ∀ z : T, ∀ w : L.layer (inputTop t),
      (w : N.Algebra) = ((P.coordinates.symm z.val).val (fullTag t) : N.Algebra) →
      ξ z = η w / (t.factorial : ℝ))
    (hA : 2 ≤ A) (hL : ControlledFiltration B A c L)
    (hb : IsControlledBasis bg B A c)
    (hP : ControlledFiltration P.basis A c P.filtration)
    (hR : ControlledFiltration R.basis A c R.filtration)
    (hPB : GridBasisBounds P (Q A (c + 1))) (hRB : GridBasisBounds R (Q A (c + 1)))
    (hnP : P.group.lowerCentral (t + 2) = ⊥)
    (ha : ‖ChartSpec.logCoords B.basis a‖ ≤ Q A c)
    (hFc : ControlledObservable B A c F)
    (hχc : ControlledVectorObservable P.basis A c χ),
    ∃ f : Fin m → R.space.Quotient → ℂ, ControlledObservables R.basis A C f ∧
      ∀ j (g : G.group.G),
      f j (QuotientGroup.mk (qG g)) =
        F (QuotientGroup.mk (a * eG g)) * conjugate (χ (QuotientGroup.mk (iG g)) j)

end

end LocalUniformity.InvPolarizeDescentSpec
