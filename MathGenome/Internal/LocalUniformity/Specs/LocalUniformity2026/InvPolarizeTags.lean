import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarize

open scoped BigOperators

namespace LocalUniformity.InvPolarizeTagsSpec

open InvPolySpec InvMultidegreeDataSpec InvPolarizeSpec GradedSpec

noncomputable section

universe u v

/-- Each slot component uses the input basis at its weight. -/
def slotBases {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} (b : ComponentBases L) :
    ComponentBases (slotFiltration L) where
  dim a := b.dim (weightTag a)
  basis a := b.basis (weightTag a)

set_option linter.checkUnivs false in
def slotBasesType : Type (max (u + 1) (v + 1)) := type_of% @slotBases.{u,v}

def realizedPolarizedTrajectoryStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}
    {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (P : GridModel b q (squareFree t : Set _)) (p : Trajectory L) {A : ℝ} {C : ℕ},
    ControlledFiltration P.basis A C P.filtration →
    ∃ (F : Filtration P.group (subsetDegree t)) (p' : Trajectory F),
      (∀ α, F.layer α = P.filtration.layer α) ∧
      ControlledFiltration P.basis A C F ∧
      ∀ x, (P.coordinates.symm (p'.logPolynomial x)).val = polarizedLog p x

def properProjectionTrajectoryStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}
    {b : ComponentBases L} {q : ℕ}
    (R : GridModel b q (properInputTags t : Set _)) (p : Trajectory L) {A : ℝ} {C : ℕ},
    2 ≤ A → ControlledFiltration R.basis A C R.filtration →
    ∃ (F : Filtration R.group (totalDegreeSet 2 t)) (p' : Trajectory F),
      ControlledFiltration R.basis A C F ∧
      ∀ x, (R.coordinates.symm (p'.logPolynomial x)).val =
        project L (properInputTags t : Set _) (lift p x)

def topEvaluationOfProjectZeroStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)} (x : Model L),
    project L (properInputTags t : Set _) x = 0 →
    evaluate L x = (x (inputTopTag t) : N.Algebra)

def substituteTagsTopStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)} (x : Model L),
    project L (properInputTags t : Set _) x = 0 →
    substituteTags (L := L) x ∈ ordinaryTail (slotFiltration L) (t + 1)

def substituteTagsFullStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)} (x : Model L),
    (substituteTags (L := L) x (fullTag t) : N.Algebra) =
      (t.factorial : ℝ) • (x (inputTopTag t) : N.Algebra)

def slotBasesControlledStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}
    {k d : ℕ} {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (b : ComponentBases L) {A : ℝ} {C : ℕ},
    2 ≤ A → IsControlledBasis b B A C →
    IsControlledBasis (slotBases b) B A (C + Fintype.card (Tag (slotDegree t)))

def substitutionGridStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}
    (b : ComponentBases L) {q r : ℕ}, r ∣ q →
    ∀ x : Model L, x ∈ grid b q → substituteTags (L := L) x ∈ grid (slotBases b) r

set_option maxHeartbeats 1000000 in
def polarizedGroupMapStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}
    {bg : ComponentBases L} {qg qs : ℕ} (G : GridModel bg qg Set.univ)
    (P : GridModel (slotBases bg) qs (squareFree t : Set _)),
    qs ∣ qg →
    ∃ iG : G.group.G →* P.group.G,
      (∀ x : supported L Set.univ,
        ∃ y : supported (slotFiltration L) (squareFree t : Set _),
          y.val = substituteTags (L := L) x.val ∧
          iG (G.expCoordinates x) = P.expCoordinates y) ∧
      ∀ g ∈ G.space.lattice, iG g ∈ P.space.lattice

end

end LocalUniformity.InvPolarizeTagsSpec
