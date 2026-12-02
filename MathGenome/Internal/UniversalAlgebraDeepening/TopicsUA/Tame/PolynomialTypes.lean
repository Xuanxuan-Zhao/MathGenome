import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.PolynomialTypes
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.LocalPolynomials
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Logic.Equiv.Set

/-! The five polynomial types and the finite minimality condition. -/

universe s t u k v

namespace TopicsUA.Tame

open UniversalAlgebra
open scoped BigOperators

variable {S : Signature.{s}} {A : Type u}

/-- A finite algebra of at least two elements whose nonconstant unary
polynomials are permutations. -/
def IsMinimalPolynomialAlgebra (M : Algebra S A) : Prop :=
  PolynomialTypesSpec.minimalPolynomialAlgebraValue M

/-- A constant or a projection followed by a permutation in the given group. -/
def IsPermutationOperation (G : Subgroup (Equiv.Perm A)) {n : Nat}
    (f : (Fin n → A) → A) : Prop :=
  PolynomialTypesSpec.permutationOperationValue G f

/-- An operation of the form of a constant plus a linear combination of the inputs. -/
def IsAffineOperation (K : Type k) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : Nat} (f : (Fin n → V) → V) : Prop :=
  PolynomialTypesSpec.affineOperationValue K f

abbrev permutationSignature (G : Subgroup (Equiv.Perm A)) : Signature.{u} :=
  PolynomialTypesSpec.permutationSignatureValue G

/-- A permutation group acting on its carrier as unary basic operations. -/
def permutationAlgebra (G : Subgroup (Equiv.Perm A)) : Algebra (permutationSignature G) A :=
  PolynomialTypesSpec.permutationAlgebraValue G

abbrev vectorSpaceSignature (K : Type k) : Signature.{k} :=
  PolynomialTypesSpec.vectorSpaceSignatureValue K

/-- Addition and the unary scalar multiplications of a vector space. Its
polynomial operations can also use any constant from the carrier. -/
def vectorSpaceAlgebra (K : Type k) (V : Type v) [Field K] [AddCommGroup V] [Module K V] :
    Algebra (vectorSpaceSignature K) V :=
  PolynomialTypesSpec.vectorSpaceAlgebraValue K V

abbrev twoElementBooleanSignature : Signature :=
  PolynomialTypesSpec.twoElementBooleanSignatureValue

/-- The two-element Boolean algebra with meet, join and complement. -/
def twoElementBooleanAlgebra : Algebra twoElementBooleanSignature Bool :=
  PolynomialTypesSpec.twoElementBooleanAlgebraValue

abbrev twoElementLatticeSignature : Signature :=
  PolynomialTypesSpec.twoElementLatticeSignatureValue

/-- The two-element lattice with meet and join. -/
def twoElementLattice : Algebra twoElementLatticeSignature Bool :=
  PolynomialTypesSpec.twoElementLatticeValue

abbrev twoElementSemilatticeSignature : Signature :=
  PolynomialTypesSpec.twoElementSemilatticeSignatureValue

/-- The two-element semilattice with meet. -/
def twoElementSemilattice : Algebra twoElementSemilatticeSignature Bool :=
  PolynomialTypesSpec.twoElementSemilatticeValue

/-- The polynomial clone of a permutation group together with all constants. -/
def HasPolynomialType1 (M : Algebra S A) : Prop :=
  PolynomialTypesSpec.polynomialType1Value M

/-- The affine polynomial clone of a vector space over a finite field. -/
def HasPolynomialType2 (M : Algebra S A) : Prop :=
  PolynomialTypesSpec.polynomialType2Value M

/-- Polynomial equivalence with the two-element Boolean algebra. -/
def HasPolynomialType3 (M : Algebra S A) : Prop :=
  PolynomialTypesSpec.polynomialType3Value M

/-- Polynomial equivalence with the two-element lattice. -/
def HasPolynomialType4 (M : Algebra S A) : Prop :=
  PolynomialTypesSpec.polynomialType4Value M

/-- Polynomial equivalence with the two-element semilattice. -/
def HasPolynomialType5 (M : Algebra S A) : Prop :=
  PolynomialTypesSpec.polynomialType5Value M

theorem permutation_polynomial_iff (G : Subgroup (Equiv.Perm A)) {n : Nat}
    (f : (Fin n → A) → A) : IsPolynomial (permutationAlgebra G) f ↔
      IsPermutationOperation G f := by
  constructor
  · rintro ⟨m, term, params, heval⟩
    rw [funext heval]
    clear f heval
    induction term with
    | var z =>
      cases z with
      | inl i => exact Or.inr ⟨i, 1, G.one_mem, fun _ => rfl⟩
      | inr j => exact Or.inl ⟨params j, fun _ => rfl⟩
    | app g args ih =>
      rcases ih 0 with ⟨a, ha⟩ | ⟨i, h, hh, heval⟩
      · exact Or.inl ⟨g.val a, fun x => congrArg g.val (ha x)⟩
      · exact Or.inr ⟨i, g.val * h, G.mul_mem g.property hh,
          fun x => congrArg g.val (heval x)⟩
  · rintro (⟨a, ha⟩ | ⟨i, g, hg, heval⟩)
    · rw [funext ha]
      exact IsPolynomial.const _ a
    · rw [funext heval]
      exact IsPolynomial.comp (IsPolynomial.op (permutationAlgebra G) ⟨g, hg⟩)
        (fun _ => IsPolynomial.proj _ i)

section VectorSpace

variable {K : Type k} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable {n : Nat} {f g : (Fin n → V) → V}

private theorem affine_add (hf : IsAffineOperation K f) (hg : IsAffineOperation K g) :
    IsAffineOperation K (fun x => f x + g x) := by
  obtain ⟨c, a, hf⟩ := hf
  obtain ⟨d, b, hg⟩ := hg
  refine ⟨c + d, fun i => a i + b i, fun x => ?_⟩
  simp [hf x, hg x, add_smul, Finset.sum_add_distrib, add_add_add_comm]

private theorem affine_smul (r : K) (hf : IsAffineOperation K f) :
    IsAffineOperation K (fun x => r • f x) := by
  obtain ⟨c, a, hf⟩ := hf
  refine ⟨r • c, fun i => r * a i, fun x => ?_⟩
  simp [hf x, smul_add, Finset.smul_sum, mul_smul]

private theorem vectorSpace_polynomial_add
    (hf : IsPolynomial (vectorSpaceAlgebra K V) f)
    (hg : IsPolynomial (vectorSpaceAlgebra K V) g) :
    IsPolynomial (vectorSpaceAlgebra K V) (fun x => f x + g x) := by
  let args : Fin 2 → (Fin n → V) → V := Fin.cases f (fun _ => g)
  have hargs (i : Fin 2) : IsPolynomial (vectorSpaceAlgebra K V) (args i) :=
    Fin.cases (motive := fun j => IsPolynomial (vectorSpaceAlgebra K V) (args j))
      hf (fun _ => hg) i
  exact IsPolynomial.comp (IsPolynomial.op (vectorSpaceAlgebra K V) none) hargs

private theorem vectorSpace_polynomial_smul (r : K)
    (hf : IsPolynomial (vectorSpaceAlgebra K V) f) :
    IsPolynomial (vectorSpaceAlgebra K V) (fun x => r • f x) :=
  IsPolynomial.comp (IsPolynomial.op (vectorSpaceAlgebra K V) (some r)) (fun _ => hf)

theorem vectorSpace_polynomial_iff (K : Type k) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : Nat} (f : (Fin n → V) → V) :
    IsPolynomial (vectorSpaceAlgebra K V) f ↔ IsAffineOperation K f := by
  constructor
  · rintro ⟨m, term, params, heval⟩
    rw [funext heval]
    clear f heval
    induction term with
    | var z =>
      cases z with
      | inl i =>
        refine ⟨0, fun j => if j = i then 1 else 0, fun x => ?_⟩
        simp
      | inr j =>
        exact ⟨params j, fun _ => 0, fun x => by simp⟩
    | app σ args ih =>
      cases σ with
      | none => exact affine_add (ih 0) (ih 1)
      | some a => exact affine_smul a (ih 0)
  · rintro ⟨c, a, heval⟩
    rw [funext heval]
    have hsum (I : Finset (Fin n)) :
        IsPolynomial (vectorSpaceAlgebra K V) (fun x => ∑ i ∈ I, a i • x i) := by
      induction I using Finset.induction_on with
      | empty => simpa using IsPolynomial.const (vectorSpaceAlgebra K V) (0 : V)
      | insert i I hi ih =>
        simp only [Finset.sum_insert hi]
        exact vectorSpace_polynomial_add
          (vectorSpace_polynomial_smul (a i) (IsPolynomial.proj (vectorSpaceAlgebra K V) i)) ih
    exact vectorSpace_polynomial_add (IsPolynomial.const _ c) (hsum Finset.univ)

end VectorSpace

/-- Transport identifies the polynomial operation sets exactly when it
preserves and reflects polynomiality of each operation. -/
theorem polynomiallyEquivalent_iff_polynomial
    {S : Signature.{s}} {T : Signature.{t}} {A : Type u} {B : Type v}
    (M : Algebra S A) (N : Algebra T B) (e : A ≃ B) :
    PolynomiallyEquivalent M N e ↔
      ∀ (n : Nat) (f : (Fin n → A) → A),
        IsPolynomial M f ↔ IsPolynomial N (transportOperation e f) := by
  unfold PolynomiallyEquivalent LocalPolynomialsSpec.polynomiallyEquivalentValue
  refine forall_congr' fun n => ?_
  let E := Equiv.arrowCongr (Equiv.piCongrRight (fun _ : Fin n => e)) e
  exact (E.eq_preimage_iff_image_eq _ _).symm.trans Set.ext_iff

theorem hasPolynomialType1_iff (M : Algebra S A) :
    HasPolynomialType1 M ↔
      Finite A ∧ Nontrivial A ∧ ∃ G : Subgroup (Equiv.Perm A),
        ∀ (n : Nat) (f : (Fin n → A) → A),
          IsPolynomial M f ↔ IsPermutationOperation G f := by
  change (Finite A ∧ Nontrivial A ∧ ∃ G : Subgroup (Equiv.Perm A),
    PolynomiallyEquivalent M (permutationAlgebra G) (Equiv.refl A)) ↔ _
  simp only [polynomiallyEquivalent_iff_polynomial, permutation_polynomial_iff]
  rfl

theorem hasPolynomialType2_iff (M : Algebra S A) :
    HasPolynomialType2 M ↔
      Finite A ∧ Nontrivial A ∧
        ∃ (K : Type u) (_ : Field K) (_ : Finite K) (V : Type u) (_ : AddCommGroup V)
          (_ : Module K V) (e : A ≃ V),
          ∀ (n : Nat) (f : (Fin n → A) → A),
            IsPolynomial M f ↔ IsAffineOperation K (transportOperation e f) := by
  change (Finite A ∧ Nontrivial A ∧
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (V : Type u) (_ : AddCommGroup V)
      (_ : Module K V) (e : A ≃ V), PolynomiallyEquivalent M (vectorSpaceAlgebra K V) e) ↔ _
  simp only [polynomiallyEquivalent_iff_polynomial, vectorSpace_polynomial_iff]

end TopicsUA.Tame
