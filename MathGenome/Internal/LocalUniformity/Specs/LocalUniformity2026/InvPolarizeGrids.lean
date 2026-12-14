import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeTags

open scoped BigOperators

namespace LocalUniformity.InvPolarizeGridsSpec

open InvPolySpec InvMultidegreeDataSpec InvPolarizeSpec InvPolarizeTagsSpec GradedSpec
open InvSizeSpec

noncomputable section

universe u v w z

/-- A bound for a linear map in the sup norms of its source and target coordinates. -/
def CoordinateBound {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι ℝ E) (a : Module.Basis κ ℝ F)
    (f : E →ₗ[ℝ] F) (K : ℝ) : Prop :=
  ∀ x, ‖a.equivFun (f x)‖ ≤ K * ‖b.equivFun x‖

abbrev GridIndex {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
    {L : Filtration N D} (b : ComponentBases L) (S : Set (Fin r → ℕ)) :=
  Σ a : {a : Tag D // index a ∈ S}, Fin (b.dim a.val)

local instance {r : ℕ} {D : DegreeSet r} (S : Set (Fin r → ℕ)) :
    Fintype {a : Tag D // index a ∈ S} := Fintype.ofFinite _

/-- The packed coordinates give one coordinate for each basis vector of each retained tag. -/
private def packedLinear {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
    {L : Filtration N D} (b : ComponentBases L) (S : Set (Fin r → ℕ)) :
    supported L S →ₗ[ℝ] (GridIndex b S → ℝ) :=
  LinearMap.pi fun j => ((LinearMap.proj j.2).comp (b.basis j.1.val).equivFun.toLinearMap).comp
    ((LinearMap.proj j.1.val).comp (supported L S).subtype)

private theorem packedLinear_bijective {N : NilpotentLieGroup.{u,v}} {r : ℕ}
    {D : DegreeSet r} {L : Filtration N D} (b : ComponentBases L) (S : Set (Fin r → ℕ)) :
    Function.Bijective (packedLinear b S) := by
  classical
  have off (x : supported L S) (a : Tag D) (ha : index a ∉ S) : x.val a = 0 := by
    have hx := congrFun (LinearMap.mem_ker.mp x.property) a
    simpa [project, ha] using hx
  constructor
  · intro x y h
    apply Subtype.ext
    funext a
    by_cases ha : index a ∈ S
    · apply (b.basis a).equivFun.injective
      funext i
      exact congrFun h ⟨⟨a, ha⟩, i⟩
    · rw [off x a ha, off y a ha]
  · intro f
    let x : Model L := fun a => if ha : index a ∈ S then
      (b.basis a).equivFun.symm (fun i => f ⟨⟨a, ha⟩, i⟩) else 0
    have hx : x ∈ supported L S := by
      apply LinearMap.mem_ker.mpr
      funext a
      by_cases ha : index a ∈ S <;> simp [project, x, ha]
    refine ⟨⟨x, hx⟩, funext fun j => ?_⟩
    change (b.basis j.1.val).equivFun (x j.1.val) j.2 = f j
    rw [show x j.1.val = _ from dite_eq_left j.1.property, LinearEquiv.apply_symm_apply]

/-- Transport the packed component basis to the Lie algebra of the grid model. -/
def gridBasis {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {q : ℕ} {S : Set (Fin r → ℕ)}
    (P : GridModel b q S) : Module.Basis (GridIndex b S) ℝ P.group.Algebra :=
  (Module.Basis.ofEquivFun (LinearEquiv.ofBijective (packedLinear b S)
    (packedLinear_bijective b S))).map P.coordinates

theorem gridBasis_equivFun_apply {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {q : ℕ} {S : Set (Fin r → ℕ)}
    (P : GridModel b q S) (x : P.group.Algebra) (j : GridIndex b S) :
    (gridBasis P).equivFun x j =
      (b.basis j.1.val).equivFun ((P.coordinates.symm x).val j.1.val) j.2 := by
  simp [gridBasis, Module.Basis.equivFun_apply,
    packedLinear, LinearEquiv.ofBijective_apply]

/-- Both comparisons between adapted integral and packed coordinates. -/
def GridBasisBounds {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {q : ℕ} {S : Set (Fin r → ℕ)}
    (P : GridModel b q S) (H : ℝ) : Prop :=
  CoordinateBound P.basis.basis (gridBasis P) LinearMap.id H ∧
  CoordinateBound (gridBasis P) P.basis.basis LinearMap.id H

set_option linter.checkUnivs false in
def gridBasisType := type_of% @gridBasis.{u,v}

set_option linter.checkUnivs false in
def gridBasisBoundsType := type_of% @GridBasisBounds.{u,v}

set_option linter.checkUnivs false in
def coordinateBoundType := type_of% @CoordinateBound.{u,v,w,z}

set_option maxHeartbeats 1000000 in
def coordinateBoundOfColumnsStatement : Prop :=
  ∀ {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι ℝ E) (a : Module.Basis κ ℝ F)
    (f : E →ₗ[ℝ] F) {H : ℝ},
    0 ≤ H →
    (∀ i j, ‖a.repr (f (b i)) j‖ ≤ H) →
    CoordinateBound b a f ((Fintype.card ι : ℝ) * H)

set_option maxHeartbeats 1000000 in
def packedBasisControlStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r} {J : Filtration N D}
    {S : Set (Fin r → ℕ)} (b : ComponentBases J) (q : ℕ)
    (P : GridModel b q S) (a : Module.Basis (Fin (Fintype.card (GridIndex b S))) ℝ P.group.Algebra)
    (ha : ∀ j, a (Fintype.equivFin _ j) = gridBasis P j)
    {A : ℝ} {C E : ℕ}
    (hA : 2 ≤ A) (hd : ControlledCount A C P.dim)
    (hdR : ControlledCount A C (Fintype.card (GridIndex b S)))
    (hf : ∀ i j, RationalEntryHeightAtMost (a.repr (P.basis.basis i) j) (Q A E))
    (hr : ∀ i j, RationalEntryHeightAtMost (P.basis.basis.repr (a i) j) (Q A E)),
    GridBasisBounds P (Q A (max C E + 1))

set_option maxHeartbeats 1000000 in
def basisPeriodStatement : Prop :=
  ∀ (n k c : ℕ),
    ∃ C : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d e : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) (A : ℝ) (w : Fin e → N.Algebra),
      2 ≤ A → N.lowerCentral (n + 1) = ⊥ →
      ControlledCount A c d → ControlledCount A c e →
      B.structureConstantsHeightAtMost (Q A c) →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (w i) j) (Q A c)) →
      ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ Q A C ∧
        ∀ i, N.exp ((r : ℝ) • w i) ∈ M.lattice

set_option maxHeartbeats 1000000 in
def normalizeControlledStatement : Prop :=
  ∀ (n k c : ℕ),
    ∃ C : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d r : ℕ} {M : FilteredNilmanifold N k}
      {D : DegreeSet r} {L : Filtration N D}
      (B : AdaptedIntegralBasis M d) (A : ℝ) (p : Trajectory L),
      2 ≤ A → N.lowerCentral (n + 1) = ⊥ → ControlledFiltration B A c L →
      ∃ (a γ : N.G) (p' : Trajectory L),
        γ ∈ M.lattice ∧ B.chainDistance 1 a ≤ Q A C ∧
        ‖ChartSpec.logCoords B.basis a‖ ≤ Q A C ∧ p'.logPolynomial 0 = 0 ∧
        ∀ x, p'.eval x = a⁻¹ * p.eval x * γ⁻¹

set_option maxHeartbeats 1000000 in
def compatibleSlotPeriodStatement : Prop :=
  ∀ (t k c : ℕ),
    ∃ C : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {M : FilteredNilmanifold N k}
      {L : Filtration N (inputDegree t)} (B : AdaptedIntegralBasis M d)
      (A : ℝ) (b : ComponentBases (slotFiltration L)) (r : ℕ),
      2 ≤ A → IsControlledBasis b B A c → 0 < r → (r : ℝ) ≤ Q A c →
      ∃ (q : ℕ) (P : GridModel b q (squareFree t : Set _)),
        0 < q ∧ (q : ℝ) ≤ Q A C ∧ r ∣ q ∧
        P.group.lowerCentral (t + 2) = ⊥ ∧
        ControlledFiltration P.basis A C P.filtration ∧ GridBasisBounds P (Q A (C + 1))

set_option maxHeartbeats 1000000 in
def coupledInputGridStatement : Prop :=
  ∀ (t k n c : ℕ),
    ∃ C : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {M : FilteredNilmanifold N k}
      {L : Filtration N (inputDegree t)} (B : AdaptedIntegralBasis M d)
      (A : ℝ) (b : ComponentBases L) (r : ℕ),
      2 ≤ A → ControlledFiltration B A c L → N.lowerCentral (n + 1) = ⊥ →
      IsControlledBasis b B A c → 0 < r → (r : ℝ) ≤ Q A c →
      ∃ (q : ℕ) (G : GridModel b q Set.univ)
        (R : GridModel b q (properInputTags t : Set _))
        (eG : G.group.G →* N.G) (qG : G.group.G →* R.group.G),
        0 < q ∧ (q : ℝ) ≤ Q A C ∧ r ∣ q ∧
        G.group.lowerCentral (t + 2) = ⊥ ∧ R.group.lowerCentral (t + 2) = ⊥ ∧
        ControlledFiltration G.basis A C G.filtration ∧
        ControlledFiltration R.basis A C R.filtration ∧ GridBasisBounds R (Q A (C + 1)) ∧
        (∀ x : supported L Set.univ, eG (G.group.exp (G.coordinates x)) = N.exp (evaluate L x.val)) ∧
        (∀ x : supported L Set.univ, ∃ y : supported L (properInputTags t : Set _),
          y.val = project L (properInputTags t : Set _) x.val ∧
          qG (G.group.exp (G.coordinates x)) = R.group.exp (R.coordinates y)) ∧
        (∀ g ∈ G.space.lattice, eG g ∈ M.lattice) ∧
        Function.Surjective qG ∧ G.space.lattice.map qG = R.space.lattice

set_option maxHeartbeats 5000000 in
/-- A single family of components yields the full, square-free and proper-tag grid
models, with a common period for both rescalings of the full-tag frequency. -/
def commonGridsStatement : Prop :=
  ∀ t k n c : ℕ, ∃ C : ℕ,
  ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {M : FilteredNilmanifold N k}
    {L : Filtration N (inputDegree t)} (B : AdaptedIntegralBasis M d) (A : ℝ),
    2 ≤ A → N.lowerCentral (n + 1) = ⊥ → ControlledFiltration B A c L →
    ∃ (b : ComponentBases L) (r qs qg : ℕ)
      (P : GridModel (slotBases b) qs (squareFree t : Set _))
      (G : GridModel b qg Set.univ) (R : GridModel b qg (properInputTags t : Set _))
      (eG : G.group.G →* N.G) (iG : G.group.G →* P.group.G)
      (qG : G.group.G →* R.group.G),
      IsControlledBasis b B A C ∧ IsControlledBasis (slotBases b) B A C ∧
      0 < r ∧ (r : ℝ) ≤ Q A C ∧
      (∀ j, N.exp ((r : ℝ) • ((slotBases b).basis (fullTag t) j : N.Algebra)) ∈ M.lattice) ∧
      0 < qs ∧ (qs : ℝ) ≤ Q A C ∧ (t + 1) * t.factorial * r ∣ qs ∧
      0 < qg ∧ (qg : ℝ) ≤ Q A C ∧ qs ∣ qg ∧
      P.group.lowerCentral (t + 2) = ⊥ ∧ G.group.lowerCentral (t + 2) = ⊥ ∧
      R.group.lowerCentral (t + 2) = ⊥ ∧
      ControlledFiltration P.basis A C P.filtration ∧ GridBasisBounds P (Q A (C + 1)) ∧
      ControlledFiltration G.basis A C G.filtration ∧
      ControlledFiltration R.basis A C R.filtration ∧ GridBasisBounds R (Q A (C + 1)) ∧
      (∀ x : supported L Set.univ, eG (G.group.exp (G.coordinates x)) = N.exp (evaluate L x.val)) ∧
      (∀ x : supported L Set.univ, ∃ y : supported (slotFiltration L) (squareFree t : Set _),
        y.val = substituteTags (L := L) x.val ∧ iG (G.group.exp (G.coordinates x)) = P.group.exp (P.coordinates y)) ∧
      (∀ x : supported L Set.univ, ∃ y : supported L (properInputTags t : Set _),
        y.val = project L (properInputTags t : Set _) x.val ∧ qG (G.group.exp (G.coordinates x)) = R.group.exp (R.coordinates y)) ∧
      (∀ g ∈ G.space.lattice, eG g ∈ M.lattice) ∧
      (∀ g ∈ G.space.lattice, iG g ∈ P.space.lattice) ∧
      Function.Surjective qG ∧ G.space.lattice.map qG = R.space.lattice

end

end LocalUniformity.InvPolarizeGridsSpec
