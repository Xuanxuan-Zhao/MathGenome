import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_03_Relations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_07_Check

namespace Specs.GEO02.InvariantPresentation

open _root_.JointGeometry JointGeometry.GEO02.Invariants JointGeometry.GEO02.ReynoldsProjection
open JointGeometry.GEO02.IncrementalLinear MvPolynomial
open Specs.GEO02.Division
open _root_.JointGeometry.Specs.VariableBlocks (inclusionValue)

@[instance_reducible] private def colexLinearOrder (r : ℕ) : LinearOrder (Colex (Fin r → ℕ)) :=
  @linearOrderOfSTO _ (· < ·)
    { toIsStrictOrder := Pi.Colex.isStrictOrder
      toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap
        (fun {a b} => @lt_trichotomy _ Pi.Colex.linearOrder a b) }
    (fun a b =>
      show Decidable (∃ i : Fin r, (∀ j : Fin r, i < j →
          (ofColex a : Fin r → ℕ) j = ofColex b j) ∧ ofColex a i < ofColex b i)
        from inferInstance)

private def colexExponent (r : ℕ) : (Fin r →₀ ℕ) ≃+ Colex (Fin r → ℕ) where
  toFun a := toColex a.toFun
  invFun f :=
    ⟨Finset.univ.filter (fun i => (ofColex f : Fin r → ℕ) i ≠ 0), ofColex f, by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  left_inv a := by ext; rfl
  right_inv f := rfl
  map_add' a b := rfl

/-- Lexicographic order with the largest variable index most significant.
In the joint ring all original variables have larger indices than the new generators. -/
def eliminationOrder (r : ℕ) : MonomialOrder (Fin r) where
  syn := Colex (Fin r → ℕ)
  addCommMonoidSyn := inferInstanceAs (AddCommMonoid (Fin r → ℕ))
  linearOrderSyn := colexLinearOrder r
  isOrderedAddMonoid_syn := by
    let _ := colexLinearOrder r
    refine { add_le_add_left := ?_ }
    intro a b h c
    rcases (le_iff_lt_or_eq.mp h) with hlt | rfl
    · apply le_of_lt
      obtain ⟨i, hi, hlt⟩ := hlt
      exact ⟨i, fun j hj => congrArg (· + c j) (hi j hj), Nat.add_lt_add_right hlt _⟩
    · exact le_rfl
  toSyn := colexExponent r
  toSyn_monotone := by
    let _ := colexLinearOrder r
    intro a b h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact le_of_lt (Finsupp.lex_lt_of_lt (fun i j : Fin r => j < i) hlt)
    · exact le_rfl
  wellFoundedLT_syn := by
    let old := MonomialOrder.lex (σ := (Fin r)ᵒᵈ)
    exact InvImage.wf (fun f => old.toSyn ((colexExponent r).symm f)) wellFounded_lt

noncomputable section

def BasisData {k : Type*} [Field k] {n : ℕ} {G : Type*} [Group G]
    {E : EffectiveField k} (input : MatrixGroupInput k n G E) :=
  (d : Fin input.codes.length) → List (Vector (Code E) (degreeExponents n (d.val + 1)).length)

variable {k : Type*} [Field k] {n : ℕ} {G : Type*} [Group G]
variable {E : EffectiveField k} (input : MatrixGroupInput k n G E)

/-- Fixedness, independence and the nullity test for each supplied set of columns. -/
def BasesCorrect (B : BasisData input) : Prop :=
  ∀ d : Fin input.codes.length,
    let L := (stackedMatrix input (d.val + 1)).mulVecLin
    let cols := fun i : Fin (B d).length => vectorValue ((B d).get i)
    (∀ i, L (cols i) = 0) ∧ LinearIndependent k cols ∧
      (B d).length = Module.finrank k (LinearMap.ker L)

def polynomialOfCoordinates {d : ℕ}
    (v : Vector (Code E) (degreeExponents n d).length) : MvPolynomial (Fin n) k :=
  ∑ j : MonomialIndex n d, monomial (exponent j) (vectorValue v j)

def generatorValues (B : BasisData input) : List (MvPolynomial (Fin n) k) :=
  (List.finRange input.codes.length).flatMap fun d =>
    (B d).map (polynomialOfCoordinates (d := d.val + 1))

/-- Evaluation at the generators maps onto the fixed algebra and has the given relation ideal. -/
def IsPresentation {s : ℕ} (f : Fin s → MvPolynomial (Fin n) k)
    (R : Ideal (MvPolynomial (Fin s) k)) : Prop :=
  ∃ hf : ∀ i, f i ∈ fixedSubalgebra input.representation,
    let φ := aeval (fun i => (⟨f i, hf i⟩ : fixedSubalgebra input.representation))
    Function.Surjective φ ∧ RingHom.ker φ.toRingHom = R

/-- A checked, executable presentation procedure on finite scalar codes. -/
structure Algorithms where
  comparison : ∀ r, Comparison (eliminationOrder r)
  bases : BasisData input
  checkBases : BasisData input → Bool
  checkBases_exact : ∀ B, checkBases B = true ↔ BasesCorrect input B
  bases_accepted : checkBases bases = true
  generators : BasisData input → List (Stored E (comparison n).toStorageOrder)
  generators_correct : ∀ B, (generators B).map denote = generatorValues input B
  graph : (F : List (Stored E (comparison n).toStorageOrder)) →
    List (Stored E (comparison (F.length + n)).toStorageOrder)
  graph_correct : ∀ F, Ideal.span {p | p ∈ (graph F).map denote} =
    _root_.JointGeometry.Specs.PolynomialRelations.graphIdealValue (fun i => denote (F.get i))
  computeRelations : (F : List (Stored E (comparison n).toStorageOrder)) →
    List (Stored E (comparison F.length).toStorageOrder)
  computeRelations_correct : ∀ F, RingHom.ker (aeval (fun i : Fin F.length => denote (F.get i))).toRingHom =
    Ideal.span {p | p ∈ (computeRelations F).map denote}
  computeRelations_selected : ∀ F,
    ∃ H : List (MvPolynomial (Fin (F.length + n)) k),
      _root_.Specs.JointGeometry.Groebner.isGroebnerBasisValue (eliminationOrder (F.length + n))
        (Ideal.span {p | p ∈ (graph F).map denote}) H ∧
      ∀ p, p ∈ (computeRelations F).map denote ↔ inclusionValue k F.length n p ∈ H
  verifyRelations : (F : List (Stored E (comparison n).toStorageOrder)) →
    (H : List (Stored E (comparison (F.length + n)).toStorageOrder)) →
    Specs.GEO02.BasisCheck.Certificate (graph F) H →
    Option (List (Stored E (comparison F.length).toStorageOrder))
  verifyRelations_exact : ∀ F H C,
    (verifyRelations F H C).isSome = true ↔ Specs.GEO02.BasisCheck.ValidCertificate (graph F) H C
  verifyRelations_correct : ∀ F H C R, verifyRelations F H C = some R →
    RingHom.ker (aeval (fun i : Fin F.length => denote (F.get i))).toRingHom =
      Ideal.span {p | p ∈ R.map denote}
  verifyRelations_selected : ∀ F H C R, verifyRelations F H C = some R →
    ∀ p, p ∈ R.map denote ↔ inclusionValue k F.length n p ∈ H.map denote
  presentation_correct : ∀ B, checkBases B = true →
    let F := generators B
    IsPresentation input (fun i => denote (F.get i))
      (Ideal.span {p | p ∈ (computeRelations F).map denote})
  certified_presentation : ∀ B, checkBases B = true →
    let F := generators B
    ∀ H C R, verifyRelations F H C = some R →
      IsPresentation input (fun i => denote (F.get i)) (Ideal.span {p | p ∈ R.map denote})

universe u v

def effectivePresentation : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G] {E : EffectiveField k}
    (input : MatrixGroupInput k n G E) {p : ℕ} [CharP k p],
    (p = 0 ∨ input.codes.length < p) → Nonempty (Algorithms input)

end

end Specs.GEO02.InvariantPresentation
