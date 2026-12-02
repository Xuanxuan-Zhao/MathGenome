import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.UnaryChains
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.LocalPolynomials
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompatibleRelations
import Mathlib.Data.Finset.Piecewise

/-! Unary polynomial preservation and generation of congruences. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

private theorem unary_polynomial_preserves {E : Setoid A} (hE : Compatible M E.r)
    {p : A → A} (hp : IsUnaryPolynomial M p) {a b : A} (hab : E.r a b) :
    E.r (p a) (p b) := by
  obtain ⟨n, term, params, heval⟩ := hp
  rw [heval a, heval b]
  apply hE.eval term
  intro i
  cases i with
  | none => exact hab
  | some j => exact E.refl' (params j)

private theorem unary_polynomial_update_op (M : Algebra S A) (σ : S.Symbol)
    (v : Fin (S.arity σ) → A) (j : Fin (S.arity σ)) :
    IsUnaryPolynomial M (fun w => M.op σ (Function.update v j w)) := by
  apply (isPolynomial_unary_iff M _).1
  refine (IsPolynomial.op M σ).comp
    (g := fun i (x : Fin 1 → A) => Function.update v j (x 0) i) ?_
  intro i
  by_cases hij : i = j
  · subst i
    simpa only [Function.update_self] using IsPolynomial.proj M (0 : Fin 1)
  · simpa only [Function.update_of_ne hij] using IsPolynomial.const M (n := 1) (v i)

private theorem unary_polynomial_comp {p q : A → A}
    (hp : IsUnaryPolynomial M p) (hq : IsUnaryPolynomial M q) :
    IsUnaryPolynomial M (fun a => p (q a)) := by
  apply (isPolynomial_unary_iff M _).1
  exact ((isPolynomial_unary_iff M p).2 hp).comp (g := fun _ x => q (x 0))
    (fun _ => (isPolynomial_unary_iff M q).2 hq)

/-- A setoid is compatible exactly when all unary polynomial operations preserve it. -/
theorem compatible_iff_unary_polynomial [Finite A] [Nonempty A]
    (M : Algebra S A) (E : Setoid A) :
    Compatible M E.r ↔
      ∀ p : A → A, IsUnaryPolynomial M p → ∀ ⦃a b⦄, E.r a b → E.r (p a) (p b) := by
  refine ⟨fun hE _ hp _ _ hab => unary_polynomial_preserves hE hp hab, ?_⟩
  intro h σ a b hab
  -- Replace the entries of a by those of b on a growing set of coordinates.
  have hpartial (I : Finset (Fin (S.arity σ))) :
      E.r (M.op σ a) (M.op σ (I.piecewise b a)) := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.piecewise_empty] using E.refl' (M.op σ a)
    | @insert j I hj ih =>
      let v := I.piecewise b a
      have hv : v j = a j := Finset.piecewise_eq_of_notMem I b a hj
      have hstep := h _ (unary_polynomial_update_op M σ v j) (hab j)
      change E.r (M.op σ (Function.update v j (a j)))
        (M.op σ (Function.update v j (b j))) at hstep
      rw [← hv, Function.update_eq_self, ← Finset.piecewise_insert] at hstep
      exact E.trans' ih hstep
  simpa only [Finset.piecewise_univ] using hpartial Finset.univ

/-- A finite chain of starting congruence pairs or unary polynomial images of
generating pairs, in either orientation and allowing length zero. -/
def unaryPolynomialChain (M : Algebra S A) (R : A → A → Prop) (α : Congruence M) :
    A → A → Prop :=
  UnaryChainsSpec.unaryPolynomialChainValue M R α

/-- Adding a relation to a congruence generates exactly the pairs joined by these chains. -/
theorem generated_union_iff_unary_polynomial_chain [Finite A] [Nonempty A]
    (M : Algebra S A) (R : A → A → Prop) (α : Congruence M) (a b : A) :
    Congruence.generated M (fun x y => α x y ∨ R x y) a b ↔
      unaryPolynomialChain M R α a b := by
  let edge (x y : A) := α x y ∨
    ∃ c d, R c d ∧ ∃ p : A → A, IsUnaryPolynomial M p ∧ x = p c ∧ y = p d
  change _ ↔ Relation.ReflTransGen (Relation.SymmGen edge) a b
  rw [Congruence.generated_rel_iff]
  constructor
  · intro h
    let E : Setoid A :=
      ⟨Relation.ReflTransGen (Relation.SymmGen edge),
        ⟨fun _ => .refl, fun hab => Std.Symm.symm _ _ hab, fun hab hbc => hab.trans hbc⟩⟩
    have hE : Compatible M E.r := by
      apply (compatible_iff_unary_polynomial M E).2
      intro p hp x y hxy
      have mapEdge : ∀ c d, edge c d → edge (p c) (p d) := by
        intro c d hcd
        rcases hcd with hα | ⟨z, w, hR, q, hq, rfl, rfl⟩
        · exact Or.inl (unary_polynomial_preserves α.compatible hp hα)
        · exact Or.inr ⟨z, w, hR, fun z => p (q z), unary_polynomial_comp hp hq, rfl, rfl⟩
      exact Relation.ReflTransGen.lift p
        (fun c d hc => hc.elim (fun hcd => Or.inl (mapEdge c d hcd))
          (fun hdc => Or.inr (mapEdge d c hdc))) x y hxy
    refine h (Congruence.ofSetoid E hE) ?_
    intro x y hxy
    apply Relation.ReflTransGen.single
    apply Relation.SymmGen.of_rel
    rcases hxy with hα | hR
    · exact Or.inl hα
    · have hid : IsUnaryPolynomial M (id : A → A) :=
        (isPolynomial_unary_iff M id).1 (IsPolynomial.proj M (0 : Fin 1))
      exact Or.inr ⟨x, y, hR, id, hid, rfl, rfl⟩
  · intro h θ hθ
    have edge_le : ∀ x y, edge x y → θ x y := by
      intro x y hxy
      rcases hxy with hα | ⟨c, d, hR, p, hp, rfl, rfl⟩
      · exact hθ (Or.inl hα)
      · exact unary_polynomial_preserves θ.compatible hp (hθ (Or.inr hR))
    induction h with
    | refl => exact θ.toSetoid.refl' a
    | @tail x y _ hedge ih =>
      exact θ.toSetoid.trans' ih
        (hedge.elim (edge_le x y) (fun hyx => θ.toSetoid.symm' (edge_le y x hyx)))

end TopicsUA.Tame
