import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeGrids

open scoped BigOperators

namespace LocalUniformity.InvPolarizeUnitVectorsSpec

open InvPolySpec InvMultidegreeDataSpec InvPolarizeSpec InvPolarizeTagsSpec GradedSpec
open InvSizeSpec InvPolarizeGridsSpec InvUnitSpec

noncomputable section

universe u v

section FullTag

variable {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
  {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
  {b : ComponentBases (slotFiltration L)} {q : ℕ}

private def fullValue {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (P : GridModel b q (squareFree t : Set _)) (z : P.group.Algebra) :
    L.layer (inputTop t) :=
  ⟨((P.coordinates.symm z).val (fullTag t) : N.Algebra), by
    rw [← weight_full]
    exact ((P.coordinates.symm z).val (fullTag t)).property⟩

def fullCoordinate (P : GridModel b q (squareFree t : Set _)) :
    P.group.Algebra →ₗ[ℝ] L.layer (inputTop t) where
  toFun := fullValue P
  map_add' u v := by
    apply Subtype.ext
    dsimp [fullValue]
    rw [map_add]
    rfl
  map_smul' r v := by
    apply Subtype.ext
    dsimp [fullValue]
    rw [map_smul]
    rfl

def rescaledFrequency (P : GridModel b q (squareFree t : Set _))
    (T : Submodule ℝ P.group.Algebra) (η : L.layer (inputTop t) →ₗ[ℝ] ℝ)
    (f : ℕ) : T →ₗ[ℝ] ℝ :=
  (f : ℝ)⁻¹ • (η.comp ((fullCoordinate P).comp T.subtype))

set_option linter.checkUnivs false in
def fullCoordinateType := type_of% @fullCoordinate.{u,v}

set_option linter.checkUnivs false in
def rescaledFrequencyType := type_of% @rescaledFrequency.{u,v}

def rescaledFrequencyIntegralStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (P : GridModel b q (squareFree t : Set _))
    (T : Submodule ℝ P.group.Algebra) (η : L.layer (inputTop t) →ₗ[ℝ] ℝ),
    IntegralFrequency M η → ∀ {f r : ℕ}, 0 < f → f * r ∣ q →
    (∀ j, N.exp ((r : ℝ) • (b.basis (fullTag t) j : N.Algebra)) ∈ M.lattice) →
    IntegralFrequency P.space (rescaledFrequency P T η f)

def fullLayerEqOrdinaryStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}
    {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (P : GridModel b q (squareFree t : Set _)) (z : P.group.Algebra),
    z ∈ P.filtration.layer (index (fullTag t)) ↔ z ∈ P.space.lieLayer (t + 1)

def fullLayerCentralStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}
    {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (P : GridModel b q (squareFree t : Set _))
    (z : P.filtration.layer (index (fullTag t))) (w : P.group.Algebra),
    ⁅z.val,w⁆ = 0

def controlledFullBasisStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}
    {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (P : GridModel b q (squareFree t : Set _)) {A : ℝ} {C : ℕ},
    ControlledFiltration P.basis A C P.filtration →
    ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (P.filtration.layer (index (fullTag t)))),
      ControlledCentralBasis P.basis A C a

end FullTag

set_option maxHeartbeats 1500000 in
/-- The two unit vector observables and their frequencies on the supplied square-free model. -/
def unitVectorPairStatement : Prop :=
  ∀ t k c g : ℕ, ∃ C : ℕ,
  ∀ {N : NilpotentLieGroup.{u,v}} {d e : ℕ} {M : FilteredNilmanifold N k}
    {L : Filtration N (inputDegree t)} (B : AdaptedIntegralBasis M d) (A : ℝ)
    (b : ComponentBases L) (btop : Module.Basis (Fin e) ℝ (L.layer (inputTop t)))
    (η : L.layer (inputTop t) →ₗ[ℝ] ℝ) {r q : ℕ}
    (P : GridModel (slotBases b) q (squareFree t : Set _)),
    1 ≤ t → 2 ≤ A → ControlledFiltration B A c L → IsControlledBasis b B A g →
    ControlledCentralBasis B A c btop → IntegralFrequency M η →
    (∀ j, |η (btop j)| ≤ Q A c) →
    (∀ j, N.exp ((r : ℝ) • ((slotBases b).basis (fullTag t) j : N.Algebra)) ∈ M.lattice) →
    (t + 1) * t.factorial * r ∣ q →
    P.group.lowerCentral (t + 2) = ⊥ →
    ControlledFiltration P.basis A g P.filtration → GridBasisBounds P (Q A (g + 1)) →
    let T := P.filtration.layer (index (fullTag t))
    let η₁ := rescaledFrequency P T η t.factorial
    let η₀ := rescaledFrequency P T η ((t + 1) * t.factorial)
    (∀ z, z ∈ T ↔ z ∈ P.space.lieLayer (t + 1)) ∧
    (∀ z : T, ∀ w : L.layer (inputTop t),
      (w : N.Algebra) = ((P.coordinates.symm z.val).val (fullTag t) : N.Algebra) →
      η₁ z = η w / (t.factorial : ℝ) ∧
      η₀ z = η w / (((t + 1) * t.factorial : ℕ) : ℝ)) ∧
    (∃ (l : ℕ) (a : Module.Basis (Fin l) ℝ T),
      ControlledCentralBasis P.basis A C a ∧
      ∀ j, |η₁ (a j)| ≤ Q A C ∧ |η₀ (a j)| ≤ Q A C) ∧
    ∃ (m m₀ : ℕ) (χ : P.space.Quotient → EuclideanSpace ℂ (Fin m))
      (χ₀ : P.space.Quotient → EuclideanSpace ℂ (Fin m₀)),
      ControlledVectorObservable P.basis A C χ ∧ ControlledVectorObservable P.basis A C χ₀ ∧
      IsUnitVectorObservable χ ∧ IsUnitVectorObservable χ₀ ∧
      HasVectorVerticalFrequency η₁ χ ∧ HasVectorVerticalFrequency η₀ χ₀

end

end LocalUniformity.InvPolarizeUnitVectorsSpec
