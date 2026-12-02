import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.RetractCongruences
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.UnaryChains
import Batteries.Tactic.OpenPrivate

/-! Congruence restriction to the image of an idempotent unary polynomial. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra

open private unary_polynomial_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.UnaryChains

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- Restrict an ambient congruence to the local polynomial algebra on a subset. -/
private def restrictCongruence (X : Set A) (θ : Congruence M) :
    Congruence (inducedAlgebra M X) := by
  refine Congruence.ofSetoid (Setoid.comap Subtype.val θ.toSetoid) ?_
  intro σ a b hab
  obtain ⟨p, ⟨m, t, params, ht⟩, hp⟩ := σ.2.property
  change θ (σ.2.val a).val (σ.2.val b).val
  rw [hp a, hp b, ht (fun i => (a i).val), ht (fun i => (b i).val)]
  apply θ.eval_rel
  intro i
  cases i with
  | inl j => exact hab j
  | inr j => exact θ.toSetoid.refl' (params j)

private def toRange (e : A → A) (a : A) : Set.range e :=
  ⟨e a, ⟨a, rfl⟩⟩

private theorem toRange_eq (e : A → A) (he : ∀ a, e (e a) = e a) (x : Set.range e) :
    toRange e x.val = x := by
  apply Subtype.ext
  obtain ⟨a, ha⟩ := x.property
  change e x.val = x.val
  rw [← ha, he a]

variable [Finite A] [Nonempty A]

private theorem restrictCongruence_sup (e : A → A) (he : IsUnaryPolynomial M e)
    (he' : ∀ a, e (e a) = e a) (θ φ : Congruence M) :
    restrictCongruence (Set.range e) (θ ⊔ φ) =
      restrictCongruence (Set.range e) θ ⊔ restrictCongruence (Set.range e) φ := by
  apply Congruence.ext
  intro a b
  change (θ ⊔ φ) a.val b.val ↔ _
  simp only [Congruence.sup_rel_iff]
  constructor
  · intro h
    have project (x y : A) (hxy : θ x y ∨ φ x y) :
        restrictCongruence (Set.range e) θ (toRange e x) (toRange e y) ∨
          restrictCongruence (Set.range e) φ (toRange e x) (toRange e y) :=
      hxy.imp
        (fun hθ => (compatible_iff_unary_polynomial M θ.toSetoid).1 θ.compatible e he hθ)
        (fun hφ => (compatible_iff_unary_polynomial M φ.toSetoid).1 φ.compatible e he hφ)
    have projected := Relation.ReflTransGen.lift
      (p := fun x y => restrictCongruence (Set.range e) θ x y ∨
        restrictCongruence (Set.range e) φ x y)
      (toRange e) project a.val b.val h
    simpa only [Function.onFun, toRange_eq e he'] using projected
  · intro h
    refine Relation.ReflTransGen.lift Subtype.val ?_ a b h
    exact fun _ _ hab => hab

private theorem restrictCongruence_surjective (e : A → A) (he : IsUnaryPolynomial M e)
    (he' : ∀ a, e (e a) = e a) :
    Function.Surjective (restrictCongruence (M := M) (Set.range e)) := by
  intro ξ
  let E : Setoid A :=
    ⟨fun a b => ∀ p : A → A, IsUnaryPolynomial M p → ξ (toRange e (p a)) (toRange e (p b)),
      ⟨fun a p _ => ξ.toSetoid.refl' (toRange e (p a)),
        fun hab p hp => ξ.toSetoid.symm' (hab p hp),
        fun hab hbc p hp => ξ.toSetoid.trans' (hab p hp) (hbc p hp)⟩⟩
  have hE : Compatible M E.r := by
    apply (compatible_iff_unary_polynomial M E).2
    intro q hq a b hab p hp
    exact hab (fun x => p (q x)) (unary_polynomial_comp hp hq)
  refine ⟨Congruence.ofSetoid E hE, Congruence.ext (fun a b => ?_)⟩
  change E.r a.val b.val ↔ ξ a b
  constructor
  · intro hab
    have hid : IsUnaryPolynomial M (id : A → A) :=
      (isPolynomial_unary_iff M id).1 (IsPolynomial.proj M (0 : Fin 1))
    have h := hab id hid
    change ξ (toRange e a.val) (toRange e b.val) at h
    simpa only [toRange_eq e he'] using h
  · intro hab p hp
    let f (x : Fin 1 → Set.range e) : Set.range e := toRange e (p (x 0).val)
    have hf : IsLocalPolynomial M (Set.range e) f :=
      ⟨fun x => e (p (x 0)), (isPolynomial_unary_iff M _).2 (unary_polynomial_comp he hp),
        fun _ => rfl⟩
    exact ξ.compatible ⟨1, ⟨f, hf⟩⟩ (fun _ => a) (fun _ => b) (fun _ => hab)

/-- Restriction to the range of an idempotent unary polynomial is a surjective lattice homomorphism. -/
theorem congruence_restriction_to_retract (M : Algebra S A) (e : A → A)
    (he : IsUnaryPolynomial M e) (he' : ∀ a, e (e a) = e a) :
    ∃ ρ : LatticeHom (Congruence M) (Congruence (inducedAlgebra M (Set.range e))),
      (∀ (θ : Congruence M) (a b : Set.range e), ρ θ a b ↔ θ a.val b.val) ∧
        Function.Surjective ρ := by
  let ρ : LatticeHom (Congruence M) (Congruence (inducedAlgebra M (Set.range e))) :=
    { toFun := restrictCongruence (Set.range e)
      map_sup' := restrictCongruence_sup e he he'
      map_inf' := by
        intro θ φ
        apply Congruence.ext
        intro a b
        exact (Congruence.inf_rel_iff θ φ a.val b.val).trans
          (Congruence.inf_rel_iff (restrictCongruence (Set.range e) θ)
            (restrictCongruence (Set.range e) φ) a b).symm }
  exact ⟨ρ, fun _ _ _ => Iff.rfl, restrictCongruence_surjective e he he'⟩

end TopicsUA.Tame
