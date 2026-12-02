import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MalcevTypes
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.PrimeTypes
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalRetractions
import Batteries.Tactic.OpenPrivate

/-! A Mal'cev polynomial restricts the types of all prime intervals. -/

universe s t u v

namespace TopicsUA.Tame

open UniversalAlgebra

open private polynomial_monotone boolMeet_monotone boolJoin_monotone from
  MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalClassification

/-- The two Mal'cev identities for a ternary operation. -/
def SatisfiesMalcevIdentities {A : Type u} (m : (Fin 3 → A) → A) : Prop :=
  MalcevTypesSpec.satisfiesMalcevIdentitiesValue m

private theorem map_triple {A : Type u} {B : Type v} (f : A → B) (x y z : A) :
    (fun i => f (![x, y, z] i)) = ![f x, f y, f z] := by
  funext i
  fin_cases i <;> rfl

private theorem polynomial_preserves_congruence
    {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {n : Nat} {p : (Fin n → A) → A} (hp : IsPolynomial M p)
    (θ : Congruence M) {x y : Fin n → A} (hxy : ∀ i, θ (x i) (y i)) :
    θ (p x) (p y) := by
  obtain ⟨k, term, params, heval⟩ := hp
  rw [heval, heval]
  apply θ.compatible.eval term
  intro i
  cases i with
  | inl j => exact hxy j
  | inr j => exact θ.toSetoid.refl' (params j)

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- Composing with a minimal-set retraction gives a ternary polynomial on the
trace whose quotient operation still satisfies both Mal'cev identities. -/
theorem IsTrace.exists_malcev_polynomial [Finite A] [Nonempty A]
    {M : Algebra S A} {α β : Congruence M} {U N : Set A} {m : (Fin 3 → A) → A}
    (hN : IsTrace α β U N) (h : IsPrimeInterval α β) (hU : IsMinimalSet α β U)
    (hm : IsPolynomial M m) (hmId : SatisfiesMalcevIdentities m) :
    ∃ (e : A → A) (g : (Fin 3 → TraceQuotient α N) → TraceQuotient α N),
      IsUnaryPolynomial M e ∧ Set.range e = U ∧ (∀ a ∈ U, e a = a) ∧
      IsPolynomial (traceQuotientAlgebra α N) g ∧ SatisfiesMalcevIdentities g ∧
      ∃ f : (Fin 3 → N) → N, ∀ x : Fin 3 → N,
        (f x : A) = e (m (fun i => (x i : A))) ∧
        (traceCongruence α N).quotientMap (f x) =
          g (fun i => (traceCongruence α N).quotientMap (x i)) := by
  obtain ⟨e, he, hrange, _, hfix⟩ := hU.exists_idempotent_polynomial h
  let p (x : Fin 3 → A) : A := e (m x)
  have hp : IsPolynomial M p :=
    ((isPolynomial_unary_iff M e).mpr he).comp (fun _ => hm)
  obtain ⟨a, ha, _⟩ := hN.exists_pair
  have hclass := hN.eq_class ha
  have hmem (b : A) : b ∈ N ↔ b ∈ U ∧ β a b :=
    Set.ext_iff.mp hclass b
  have hpDiag : p (fun _ => a) = a := by
    have htuple : (fun _ : Fin 3 => a) = ![a, a, a] := by
      funext i
      fin_cases i <;> rfl
    change e (m (fun _ => a)) = a
    rw [htuple, hmId.1, hfix a ((hmem a).mp ha).1]
  have hclosed (x : Fin 3 → N) : p (fun i => (x i : A)) ∈ N := by
    apply (hmem _).mpr
    refine ⟨hrange ▸ Set.mem_range_self _, ?_⟩
    rw [← hpDiag]
    exact polynomial_preserves_congruence hp β fun i => ((hmem _).mp (x i).property).2
  let f (x : Fin 3 → N) : N := ⟨p (fun i => (x i : A)), hclosed x⟩
  have hf : IsLocalPolynomial M N f := ⟨p, hp, fun _ => rfl⟩
  have hfId : SatisfiesMalcevIdentities f := by
    constructor
    · intro x y
      apply Subtype.ext
      change e (m (fun i => ((![x, y, y] i : N) : A))) = (x : A)
      rw [map_triple Subtype.val, hmId.1, hfix _ ((hmem _).mp x.property).1]
    · intro x y
      apply Subtype.ext
      change e (m (fun i => ((![y, y, x] i : N) : A))) = (x : A)
      rw [map_triple Subtype.val, hmId.2, hfix _ ((hmem _).mp x.property).1]
  let θ := traceCongruence α N
  let op : (inducedSignature M N).Symbol := ⟨3, ⟨f, hf⟩⟩
  let g : (Fin 3 → TraceQuotient α N) → TraceQuotient α N :=
    (traceQuotientAlgebra α N).op op
  have hcomm (x : Fin 3 → N) :
      θ.quotientMap (f x) = g (fun i => θ.quotientMap (x i)) :=
    θ.quotientMap.map_op' op x
  have hgId : SatisfiesMalcevIdentities g := by
    constructor
    · intro x y
      obtain ⟨a, rfl⟩ := θ.quotientMap_surjective x
      obtain ⟨b, rfl⟩ := θ.quotientMap_surjective y
      simpa only [map_triple (fun z : N => θ.quotientMap z), hfId.1] using
        (hcomm ![a, b, b]).symm
    · intro x y
      obtain ⟨a, rfl⟩ := θ.quotientMap_surjective x
      obtain ⟨b, rfl⟩ := θ.quotientMap_surjective y
      simpa only [map_triple (fun z : N => θ.quotientMap z), hfId.2] using
        (hcomm ![b, b, a]).symm
  exact ⟨e, g, he, hrange, hfix, IsPolynomial.op _ op, hgId, f, fun x => ⟨rfl, hcomm x⟩⟩

private theorem malcev_excludes_type1 {m : (Fin 3 → A) → A}
    (hm : IsPolynomial M m) (hId : SatisfiesMalcevIdentities m) :
    ¬ HasPolynomialType1 M := by
  intro h
  obtain ⟨_, hnt, _, hclone⟩ := (hasPolynomialType1_iff M).mp h
  obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
  have hfirst : m ![a, b, b] ≠ m ![b, b, b] := by
    rw [hId.1, hId.1]
    exact hab
  have hthird : m ![a, a, a] ≠ m ![a, a, b] := by
    rw [hId.2, hId.2]
    exact hab
  rcases (hclone 3 m).mp hm with ⟨c, hc⟩ | ⟨i, p, _, hp⟩
  · exact hfirst ((hc _).trans (hc _).symm)
  · fin_cases i
    · apply hthird
      rw [hp, hp]
      rfl
    · apply hthird
      rw [hp, hp]
      rfl
    · apply hfirst
      rw [hp, hp]
      rfl

private theorem malcev_excludes_monotone_model
    {T : Signature.{t}} {L : Algebra T Bool} (hops : ∀ σ, Monotone (L.op σ))
    {m : (Fin 3 → A) → A} (hm : IsPolynomial M m) (hId : SatisfiesMalcevIdentities m)
    {e : A ≃ Bool} (he : PolynomiallyEquivalent M L e) : False := by
  let g := transportOperation e m
  have hg : IsPolynomial L g := ((polynomiallyEquivalent_iff_polynomial _ _ _).mp he 3 m).mp hm
  have hle : (![false, false, true] : Fin 3 → Bool) ≤ ![false, true, true] := by
    intro i
    fin_cases i <;> decide
  have hleft : g ![false, false, true] = true := by
    change e (m (fun i => e.symm (![false, false, true] i))) = true
    rw [map_triple, hId.2, Equiv.apply_symm_apply]
  have hright : g ![false, true, true] = false := by
    change e (m (fun i => e.symm (![false, true, true] i))) = false
    rw [map_triple, hId.1, Equiv.apply_symm_apply]
  have hbad := polynomial_monotone hops hg hle
  rw [hleft, hright] at hbad
  exact (by decide : ¬ true ≤ false) hbad

/-- A single ambient Mal'cev polynomial suffices for every prime interval to
have type 2 or type 3. These types have indices 1 and 2 of `Fin 5`. -/
theorem primeIntervalType_eq_two_or_three_of_malcev_polynomial [Finite A] [Nonempty A]
    {M : Algebra S A} {m : (Fin 3 → A) → A}
    (hm : IsPolynomial M m) (hId : SatisfiesMalcevIdentities m)
    {α β : Congruence M} (h : IsPrimeInterval α β) :
    primeIntervalType h = 1 ∨ primeIntervalType h = 2 := by
  obtain ⟨U, hU⟩ := exists_minimalSet h
  obtain ⟨N, hN⟩ := hU.exists_trace
  obtain ⟨_, g, _, _, _, hg, hgId, _⟩ := hN.exists_malcev_polynomial h hU hm hId
  generalize hi : primeIntervalType h = i
  have ht := (hasPrimeType_iff_trace h hU hN).mp ((primeIntervalType_eq_iff h i).mp hi)
  fin_cases i
  · exact (malcev_excludes_type1 hg hgId ht).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · change HasPolynomialType4 (traceQuotientAlgebra α N) at ht
    obtain ⟨e, he⟩ := ht
    exact (malcev_excludes_monotone_model (L := twoElementLattice)
      (fun σ => by cases σ; exacts [boolMeet_monotone, boolJoin_monotone]) hg hgId he).elim
  · change HasPolynomialType5 (traceQuotientAlgebra α N) at ht
    obtain ⟨e, he⟩ := ht
    exact (malcev_excludes_monotone_model (L := twoElementSemilattice)
      (fun _ => boolMeet_monotone) hg hgId he).elim

end TopicsUA.Tame
