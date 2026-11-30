import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Classification
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

universe s u

namespace UniversalAlgebra

variable {S : Signature.{s}}

private def composeIso {A B C : Type u}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}
    (e : AlgIso M N) (f : AlgIso N P) : AlgIso M P where
  toEquiv := e.toEquiv.trans f.toEquiv
  map_op' σ a :=
    (congrArg f.toEquiv (e.map_op' σ a)).trans
      (f.map_op' σ (fun j => e.toEquiv (a j)))

private def binaryProductCongr {A B C D : Type u}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C} {Q : Algebra S D}
    (e : AlgIso M P) (f : AlgIso N Q) :
    AlgIso (M.binaryProduct N) (P.binaryProduct Q) where
  toEquiv := Equiv.prodCongr e.toEquiv f.toEquiv
  map_op' σ a :=
    Prod.ext (e.map_op' σ (fun j => (a j).1)) (f.map_op' σ (fun j => (a j).2))

/-- A pair of tuples gives a tuple on the disjoint union of their indexing types. -/
private def sumProductIso {I J : Type} (B : I → NonemptyAlg.{s, u} S)
    (C : J → NonemptyAlg.{s, u} S) :
    AlgIso ((NonemptyAlg.pi B).val.algebra.binaryProduct (NonemptyAlg.pi C).val.algebra)
      (NonemptyAlg.pi (Sum.elim B C)).val.algebra where
  toEquiv := (Equiv.sumPiEquivProdPi (fun i => (Sum.elim B C i).val.Carrier)).symm
  map_op' _ _ := funext fun i => by cases i <;> rfl

private theorem exists_indecomposable_factors {A : Type u} [Nonempty A] [Finite A]
    (M : Algebra S A) :
    ∃ (I : Type) (_ : Finite I) (B : I → NonemptyAlg.{s, u} S),
      (∀ i, Finite (B i).val.Carrier ∧
        @Algebra.IsDirectlyIndecomposable S (B i).val.Carrier (B i).property (B i).val.algebra) ∧
      Nonempty (AlgIso M (NonemptyAlg.pi B).val.algebra) := by
  classical
  generalize hcard : Nat.card A = n
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases subsingleton_or_nontrivial A with hsub | hnontrivial
    · let B : PEmpty → NonemptyAlg.{s, u} S := PEmpty.elim
      refine ⟨PEmpty, inferInstance, B, fun i => PEmpty.elim i, ⟨?_⟩⟩
      exact {
        toEquiv := {
          toFun := fun _ i => PEmpty.elim i
          invFun := fun _ => Classical.choice ‹Nonempty A›
          left_inv := fun _ => hsub.elim _ _
          right_inv := fun _ => funext fun i => PEmpty.elim i }
        map_op' := fun _ _ => funext fun i => PEmpty.elim i }
    · by_cases hindecomp : M.IsDirectlyIndecomposable
      · let B : PUnit → NonemptyAlg.{s, u} S := fun _ => ⟨⟨A, M⟩, ‹Nonempty A›⟩
        exact ⟨PUnit, inferInstance, B, fun _ => ⟨inferInstance, hindecomp⟩,
          ⟨{ toEquiv := (Equiv.funUnique PUnit A).symm, map_op' := fun _ _ => rfl }⟩⟩
      · have hsplit : ∃ (B C : Type u) (_ : Nontrivial B) (_ : Nontrivial C)
            (N : Algebra S B) (P : Algebra S C), Nonempty (AlgIso M (N.binaryProduct P)) := by
          by_contra h
          exact hindecomp ⟨hnontrivial, fun {B C} hB hC N P e => h ⟨B, C, hB, hC, N, P, e⟩⟩
        obtain ⟨B, C, hB, hC, N, P, ⟨e⟩⟩ := hsplit
        let : Finite B :=
          Finite.of_surjective _ (Prod.fst_surjective.comp e.toEquiv.surjective)
        let : Finite C :=
          Finite.of_surjective _ (Prod.snd_surjective.comp e.toEquiv.surjective)
        have hmul : Nat.card B * Nat.card C = n :=
          (Nat.card_prod B C).symm.trans ((Nat.card_congr e.toEquiv).symm.trans hcard)
        have hltB : Nat.card B < n := by
          rw [← hmul]
          simpa only [Nat.mul_one] using
            Nat.mul_lt_mul_of_pos_left (Finite.one_lt_card (α := C)) (Nat.card_pos (α := B))
        have hltC : Nat.card C < n := by
          rw [← hmul]
          simpa only [Nat.one_mul] using
            Nat.mul_lt_mul_of_pos_right (Finite.one_lt_card (α := B)) (Nat.card_pos (α := C))
        obtain ⟨I, hI, L, hL, ⟨eL⟩⟩ := ih (Nat.card B) hltB N rfl
        obtain ⟨J, hJ, R, hR, ⟨eR⟩⟩ := ih (Nat.card C) hltC P rfl
        refine ⟨I ⊕ J, inferInstance, Sum.elim L R, ?_, ?_⟩
        · intro i
          cases i with
          | inl i => exact hL i
          | inr j => exact hR j
        · exact ⟨composeIso (composeIso e (binaryProductCongr eL eR)) (sumProductIso L R)⟩

/-- A finite nonempty algebra is isomorphic to a finite direct product of finite,
nontrivial, directly indecomposable algebras. The singleton uses the empty product. -/
theorem Algebra.exists_finite_indecomposable_decomposition {A : Type u}
    [Nonempty A] [Finite A] (M : Algebra S A) :
    ∃ (I : Type) (_ : Finite I) (B : I → NonemptyAlg.{s, u} S),
      (∀ i, Finite (B i).val.Carrier ∧
        @IsDirectlyIndecomposable S (B i).val.Carrier (B i).property (B i).val.algebra) ∧
      Nonempty (AlgIso M (NonemptyAlg.pi B).val.algebra) ∧
      (IsEmpty I ↔ Subsingleton A) := by
  obtain ⟨I, hI, B, hB, ⟨e⟩⟩ := exists_indecomposable_factors M
  refine ⟨I, hI, B, hB, ⟨e⟩, ?_⟩
  constructor
  · intro h
    have hprod := (Algebra.pi_empty_carrier (fun i => (B i).val.Carrier)).2
    exact ⟨fun a b => e.toEquiv.injective (hprod.elim (e a) (e b))⟩
  · intro h
    let (i : I) : Nonempty (B i).val.Carrier := (B i).property
    refine ⟨fun i => ?_⟩
    have hsurj := (Function.surjective_eval (β := fun i => (B i).val.Carrier) i).comp
      e.toEquiv.surjective
    exact not_nontrivial_iff_subsingleton.mpr hsurj.subsingleton (hB i).2.1

end UniversalAlgebra
