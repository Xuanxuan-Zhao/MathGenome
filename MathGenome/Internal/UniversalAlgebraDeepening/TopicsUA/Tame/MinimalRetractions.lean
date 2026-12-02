import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalImages
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.UnaryChains
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Batteries.Tactic.OpenPrivate

/-! Idempotent retractions onto minimal sets and separation of prescribed pairs. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra

open private IsUnaryPolynomial.map_rel from
  MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.PrincipalChains
open private unary_polynomial_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.UnaryChains

variable {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
  {M : Algebra S A} {α β : Congruence M} {U : Set A}

omit [Finite A] [Nonempty A] in
private theorem generated_with_pair_eq (h : IsPrimeInterval α β) {a b : A}
    (hab : β a b) (hnot : ¬ α a b) :
    Congruence.generated M (fun x y => α x y ∨ (x = a ∧ y = b)) = β := by
  let R (x y : A) := α x y ∨ (x = a ∧ y = b)
  let γ := Congruence.generated M R
  have hαγ : α ≤ γ := Congruence.le_iff.mpr (by
    intro x y hxy
    exact Congruence.rel_le_generated M R (Or.inl hxy))
  have hγβ : γ ≤ β := (Congruence.generated_le_iff M R β).mpr (by
    rintro x y (hxy | ⟨rfl, rfl⟩)
    · exact Congruence.le_iff.mp h.1.le hxy
    · exact hab)
  have hγα : ¬ γ ≤ α := fun hle =>
    hnot (Congruence.le_iff.mp hle (Congruence.rel_le_generated M R (Or.inr ⟨rfl, rfl⟩)))
  exact hγβ.eq_of_not_lt (h.2 (lt_of_le_not_ge hαγ hγα))

private theorem exists_composite_separating_pair (h : IsPrimeInterval α β)
    {p : A → A} (hp : IsSeparatingPolynomial α β p) {a b : A}
    (hab : β a b) (hnot : ¬ α a b) :
    ∃ q : A → A, IsUnaryPolynomial M q ∧ ¬ α (p (q a)) (p (q b)) := by
  classical
  by_contra! hcollapse
  obtain ⟨hpoly, c, d, hcd, hsep⟩ := hp
  have hgen : Congruence.generated M (fun x y => α x y ∨ (x = a ∧ y = b)) c d := by
    rw [generated_with_pair_eq h hab hnot]
    exact hcd
  have hchain :=
    (generated_union_iff_unary_polynomial_chain M (fun x y => x = a ∧ y = b) α c d).mp hgen
  let edge (x y : A) := α x y ∨
    ∃ z w, (z = a ∧ w = b) ∧ ∃ q : A → A, IsUnaryPolynomial M q ∧ x = q z ∧ y = q w
  change Relation.ReflTransGen (Relation.SymmGen edge) c d at hchain
  have hEdge (x y : A) (hxy : edge x y) : α (p x) (p y) := by
    rcases hxy with hα | ⟨z, w, ⟨rfl, rfl⟩, q, hq, rfl, rfl⟩
    · exact IsUnaryPolynomial.map_rel hpoly α hα
    · exact hcollapse q hq
  apply hsep
  clear hsep hcd hgen
  induction hchain with
  | refl => exact α.toSetoid.refl' (p c)
  | @tail x y _ hxy ih =>
    exact α.toSetoid.trans' ih
      (hxy.elim (hEdge x y) (fun hyx => α.toSetoid.symm' (hEdge y x hyx)))

/-- Every pair in the prime interval outside the lower congruence can be separated
by a unary polynomial with the specified minimal image. -/
theorem IsMinimalSet.exists_polynomial_separating_pair (h : IsPrimeInterval α β)
    (hU : IsMinimalSet α β U) {a b : A} (hab : β a b) (hnot : ¬ α a b) :
    ∃ p : A → A, IsUnaryPolynomial M p ∧ Set.range p = U ∧ ¬ α (p a) (p b) := by
  obtain ⟨p, hp, hprange⟩ := hU.1
  obtain ⟨q, hq, hsep⟩ := exists_composite_separating_pair h hp hab hnot
  have hpq : IsUnaryPolynomial M (p ∘ q) := unary_polynomial_comp (p := p) (q := q) hp.1 hq
  have hrange : Set.range (p ∘ q) ⊆ U := by
    rw [← hprange]
    exact Set.range_comp_subset_range q p
  have hmem : Set.range (p ∘ q) ∈ separatingImages α β :=
    ⟨p ∘ q, ⟨hpq, a, b, hab, hsep⟩, rfl⟩
  exact ⟨p ∘ q, hpq, Minimal.eq_of_subset hU hmem hrange, hsep⟩

omit [Finite A] [Nonempty A] in
private theorem unary_polynomial_iterate {f : A → A} (hf : IsUnaryPolynomial M f) (n : ℕ) :
    IsUnaryPolynomial M f^[n] := by
  induction n with
  | zero => exact (isPolynomial_unary_iff M id).mp (IsPolynomial.proj M 0)
  | succ n ih =>
    rw [Function.iterate_succ]
    exact unary_polynomial_comp (p := f^[n]) (q := f) ih hf

/-- A minimal set is the image of an idempotent unary polynomial fixing it pointwise. -/
theorem IsMinimalSet.exists_idempotent_polynomial (h : IsPrimeInterval α β)
    (hU : IsMinimalSet α β U) :
    ∃ e : A → A, IsUnaryPolynomial M e ∧ Set.range e = U ∧
      (∀ x, e (e x) = e x) ∧ ∀ x ∈ U, e x = x := by
  obtain ⟨p, ⟨hp, a, b, hab, hsep⟩, hprange⟩ := hU.1
  obtain ⟨g, hg, hgrange, hgsep⟩ := hU.exists_polynomial_separating_pair h
    (IsUnaryPolynomial.map_rel hp β hab) hsep
  have hgp : IsUnaryPolynomial M (g ∘ p) := unary_polynomial_comp (p := g) (q := p) hg hp
  have hinto : ∀ x, g x ∈ U := fun x => hgrange ▸ Set.mem_range_self x
  have hmem : Set.range (g ∘ p) ∈ separatingImages α β :=
    ⟨g ∘ p, ⟨hgp, a, b, hab, hgsep⟩, rfl⟩
  have hgprange : Set.range (g ∘ p) = U :=
    Minimal.eq_of_subset hU hmem (Set.range_subset_iff.mpr fun x => hinto (p x))
  have hmap : Set.MapsTo g U U := fun x _ => hinto x
  have hsurj : Function.Surjective (hmap.restrict g U U) := by
    intro y
    have hy : (y : A) ∈ Set.range (g ∘ p) := by
      rw [hgprange]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨⟨p x, hprange ▸ Set.mem_range_self x⟩, Subtype.ext hx⟩
  let := Fintype.ofFinite U
  let n := (Fintype.card U).factorial
  have hpos : 0 < n := Nat.factorial_pos _
  have hpower : (hmap.restrict g U U)^[n] = id :=
    Function.injective_iff_iterate_factorial_card_eq_id.mp
      (Finite.injective_iff_surjective.mpr hsurj)
  have hfix (x : A) (hx : x ∈ U) : g^[n] x = x := by
    rw [hmap.iterate_restrict] at hpower
    exact congrArg Subtype.val (congrFun hpower ⟨x, hx⟩)
  have heinto (x : A) : g^[n] x ∈ U := by
    rw [← Function.comp_iterate_pred_of_pos g hpos]
    exact hinto (g^[n.pred] x)
  exact ⟨g^[n], unary_polynomial_iterate hg n,
    Set.Subset.antisymm (Set.range_subset_iff.mpr heinto) (fun x hx => ⟨x, hfix x hx⟩),
    fun x => hfix _ (heinto x), hfix⟩

end TopicsUA.Tame
