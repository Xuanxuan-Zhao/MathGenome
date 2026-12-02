import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompatibleRelations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FullOutputTerms

/-! Linked subdirect products of finite absorption-free Taylor algebras. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v x

variable {S : Signature.{s}} {A : Type u} {B : Type v} {X : Type x}
  {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)}

private theorem compatible_eval (hR : IsCompatibleRelation M N R)
    (t : Term S X) (a : X → A) (b : X → B) (hab : ∀ i, (a i, b i) ∈ R) :
    (t.eval M a, t.eval N b) ∈ R := by
  let z : X → A × B := fun i => (a i, b i)
  have hmem := IsSubuniverse.eval_mem hR t z hab
  have hfst : (t.eval (M.prod N) z).1 = t.eval M a := (Hom.prodFst M N).map_eval z t
  have hsnd : (t.eval (M.prod N) z).2 = t.eval N b := (Hom.prodSnd M N).map_eval z t
  rwa [← hfst, ← hsnd, Prod.eta]

private def commonRightNeighbors (R : Set (A × B)) (U : Set A) : Set B :=
  {b | ∀ a ∈ U, (a, b) ∈ R}

private theorem commonRightNeighbors_closed (hR : IsCompatibleRelation M N R)
    (hM : IsIdempotentAlgebra M) (U : Set A) :
    IsSubuniverse N (commonRightNeighbors R U) := by
  intro σ b hb a ha
  have h := hR σ (fun i => (a, b i)) (fun i => hb i a ha)
  change (M.op σ (fun _ => a), N.op σ b) ∈ R at h
  rwa [(hM σ).2 a] at h

private theorem commonRightNeighbors_generated (hR : IsCompatibleRelation M N R)
    (hN : IsIdempotentAlgebra N) {U : Set A} {b : B}
    (hb : b ∈ commonRightNeighbors R U) :
    b ∈ commonRightNeighbors R (generatedSubuniverse M U) := by
  let V : Set A := {a | (a, b) ∈ R}
  have hV : IsSubuniverse M V := by
    intro σ a ha
    have h := hR σ (fun i => (a i, b)) ha
    change (M.op σ a, N.op σ (fun _ => b)) ∈ R at h
    rwa [(hN σ).2 b] at h
  exact generatedSubuniverse_least hV hb

/-- The case in which every two left vertices already share a neighbor. -/
private theorem eq_univ_of_common_neighbors [Finite A] [Nonempty A]
    (hM : IsIdempotentAlgebra M) (hN : IsIdempotentAlgebra N)
    (hfreeM : ∀ U : Set A, Absorbs M U → U = Set.univ)
    (hfreeN : ∀ V : Set B, Absorbs N V → V = Set.univ)
    {n : Nat} {t : Term S (Fin n)} (ht : HasFullOutput M t)
    (hR : IsCompatibleRelation M N R)
    (hright : ∀ b : B, ∃ a : A, (a, b) ∈ R)
    (hcommon : ∀ a c : A, ∃ b : B, (a, b) ∈ R ∧ (c, b) ∈ R) :
    R = Set.univ := by
  classical
  let good (U : Set A) : Prop := ∀ c : A, ∃ b ∈ commonRightNeighbors R U, (c, b) ∈ R
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hsingle : good ({a₀} : Set A) := by
    intro c
    obtain ⟨b, hab, hcb⟩ := hcommon a₀ c
    exact ⟨b, fun a ha => (Set.mem_singleton_iff.mp ha) ▸ hab, hcb⟩
  obtain ⟨U, h₀U, hUmax⟩ :=
    Set.Finite.exists_le_maximal (s := {U : Set A | good U})
      (Set.toFinite _) (a := {a₀}) hsingle
  have hU : good U := hUmax.1
  have hgenerated : good (generatedSubuniverse M U) := by
    intro c
    obtain ⟨b, hb, hcb⟩ := hU c
    exact ⟨b, commonRightNeighbors_generated hR hN hb, hcb⟩
  have hclosed : IsSubuniverse M U := by
    have heq : generatedSubuniverse M U = U :=
      Set.Subset.antisymm (hUmax.2 hgenerated (subset_generatedSubuniverse M U))
        (subset_generatedSubuniverse M U)
    exact heq ▸ generatedSubuniverse_isSubuniverse M U
  have hAbsU : AbsorbsWith M U t := by
    refine ⟨ht.1, fun j a ha => ?_⟩
    let w := t.eval M a
    have hinsert : good (insert w U) := by
      intro c
      obtain ⟨d, hdj, hdc⟩ := ht.2 j (a j) c
      choose e heU hed using fun i => hU (d i)
      have he : t.eval N e ∈ commonRightNeighbors R U :=
        (commonRightNeighbors_closed hR hM U).eval_mem t e heU
      have hwe : (w, t.eval N e) ∈ R := by
        apply compatible_eval hR t a e
        intro i
        by_cases hi : i = j
        · subst i
          rw [← hdj]
          exact hed j
        · exact heU i (a i) (ha i hi)
      have hce := compatible_eval hR t d e hed
      rw [hdc] at hce
      refine ⟨t.eval N e, ?_, hce⟩
      intro a' ha'
      rcases Set.mem_insert_iff.mp ha' with rfl | ha'
      · exact hwe
      · exact he a' ha'
    exact hUmax.2 hinsert (Set.subset_insert w U) (Set.mem_insert w U)
  have hUfull : U = Set.univ :=
    hfreeM U ⟨hclosed, ⟨a₀, h₀U (Set.mem_singleton a₀)⟩, n, t, hAbsU⟩
  let V := commonRightNeighbors R (Set.univ : Set A)
  have hVne : V.Nonempty := by
    obtain ⟨b, hb, _⟩ := hU a₀
    refine ⟨b, ?_⟩
    change b ∈ commonRightNeighbors R Set.univ
    rwa [← hUfull]
  have hAbsV : AbsorbsWith N V t := by
    refine ⟨ht.1, fun j e he c _ => ?_⟩
    obtain ⟨a, ha⟩ := hright (e j)
    obtain ⟨d, hdj, hdc⟩ := ht.2 j a c
    rw [← hdc]
    apply compatible_eval hR t d e
    intro i
    by_cases hi : i = j
    · subst i
      rw [hdj]
      exact ha
    · exact he i hi (d i) (Set.mem_univ _)
  have hVfull : V = Set.univ :=
    hfreeN V ⟨commonRightNeighbors_closed hR hM _, hVne, n, t, hAbsV⟩
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  have hb : b ∈ V := hVfull ▸ Set.mem_univ b
  exact hb a (Set.mem_univ a)

private def sharesNeighbor (R : Set (A × B)) (a c : A) : Prop :=
  ∃ b : B, (a, b) ∈ R ∧ (c, b) ∈ R

private theorem sharesNeighbor_compatible (hR : IsCompatibleRelation M N R) :
    Compatible M (sharesNeighbor R) := by
  classical
  intro σ a c hac
  choose b hab hcb using hac
  exact ⟨N.op σ b, hR σ (fun i => (a i, b i)) hab, hR σ (fun i => (c i, b i)) hcb⟩

private theorem sharesNeighbor_reaches (hR : IsLinked R)
    (hright : ∀ b : B, ∃ a : A, (a, b) ∈ R) (a c : A) :
    Relation.ReflTransGen (sharesNeighbor R) a c := by
  classical
  choose f hf using hright
  let project : A ⊕ B → A := Sum.elim id f
  have hadj : ∀ p q : A ⊕ B, (bipartiteGraph R).Adj p q →
      sharesNeighbor R (project p) (project q) := by
    rintro (a | b) (c | d) h
    · exact False.elim h
    · exact ⟨d, h, hf d⟩
    · exact ⟨b, hf b, h⟩
    · exact False.elim h
  have hwalk := ((bipartiteGraph R).reachable_iff_reflTransGen (.inl a) (.inl c)).mp
    (hR.preconnected (.inl a) (.inl c))
  exact Relation.ReflTransGen.lift project hadj (.inl a) (.inl c) hwalk

/-- The iterated squares of a relation, starting with the relation itself. -/
private def relationSquares (P : A → A → Prop) : Nat → A → A → Prop
  | 0 => P
  | k + 1 => Relation.Comp (relationSquares P k) (relationSquares P k)

private theorem relationSquares_refl {P : A → A → Prop} (hP : ∀ a, P a a) (k : Nat) :
    ∀ a, relationSquares P k a a := by
  induction k with
  | zero => exact hP
  | succ k ih => exact fun a => ⟨a, ih a, ih a⟩

private theorem relationSquares_symm {P : A → A → Prop} (hP : ∀ ⦃a c⦄, P a c → P c a) (k : Nat) :
    ∀ ⦃a c⦄, relationSquares P k a c → relationSquares P k c a := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rintro a c ⟨b, hab, hbc⟩
    exact ⟨b, ih hbc, ih hab⟩

private theorem relationSquares_compatible {P : A → A → Prop} (hP : Compatible M P) (k : Nat) :
    Compatible M (relationSquares P k) := by
  induction k with
  | zero => exact hP
  | succ k ih => exact ih.comp ih

/-- On a finite carrier, if the reflexive transitive closure is full then some
iterated square is full. -/
private theorem exists_full_square [Finite A] [Nonempty A] {P : A → A → Prop}
    (hP : ∀ a, P a a) (hReach : ∀ a c, Relation.ReflTransGen P a c) :
    ∃ k, ∀ a c, relationSquares P k a c := by
  classical
  have hmono : Monotone (relationSquares P) :=
    monotone_nat_of_le_succ fun k a c hac => ⟨c, hac, relationSquares_refl hP k c⟩
  have hPair (a c : A) : ∃ k, relationSquares P k a c := by
    induction hReach a c with
    | refl => exact ⟨0, hP a⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, hab⟩ := ih
      exact ⟨k + 1, b, hab, hmono (Nat.zero_le k) b c hbc⟩
  choose k hk using fun p : A × A => hPair p.1 p.2
  obtain ⟨p, hp⟩ := Finite.exists_max k
  exact ⟨k p, fun a c => hmono (hp (a, c)) a c (hk (a, c))⟩

/-- A linked subdirect compatible relation between finite idempotent algebras
with a common Taylor term and no proper absorbers is the full product. -/
theorem eq_univ_of_linked_subdirect [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (M : Algebra S A) (N : Algebra S B) (R : Set (A × B))
    (hM : IsIdempotentAlgebra M) (hN : IsIdempotentAlgebra N)
    (htaylor : HasCommonTaylorTerm M N)
    (hfreeM : ∀ U : Set A, Absorbs M U → U = Set.univ)
    (hfreeN : ∀ V : Set B, Absorbs N V → V = Set.univ)
    (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R) (hlink : IsLinked R) :
    R = Set.univ := by
  classical
  obtain ⟨_, _, ht, _⟩ := exists_commonFullOutputTerm M N hM hN htaylor hfreeM hfreeN
  obtain ⟨hleft, hright⟩ := (isSubdirect_iff R).mp hsub
  have hprefl : ∀ a, sharesNeighbor R a a := by
    intro a
    obtain ⟨b, hab⟩ := hleft a
    exact ⟨b, hab, hab⟩
  have hpsymm : ∀ ⦃a c⦄, sharesNeighbor R a c → sharesNeighbor R c a := by
    rintro a c ⟨b, hab, hcb⟩
    exact ⟨b, hcb, hab⟩
  obtain ⟨k, hk⟩ := exists_full_square hprefl (sharesNeighbor_reaches hlink hright)
  -- Descend from the full square to the original common-neighbor relation.
  have hdescend (k : Nat) (hfull : ∀ a c, relationSquares (sharesNeighbor R) k a c) :
      ∀ a c, sharesNeighbor R a c := by
    induction k with
    | zero => exact hfull
    | succ k ih =>
      apply ih
      let T : Set (A × A) := {p | relationSquares (sharesNeighbor R) k p.1 p.2}
      have hQ := relationSquares_compatible (sharesNeighbor_compatible hR) k
      have hT : IsCompatibleRelation M M T :=
        fun σ z hz => hQ σ (fun i => (z i).1) (fun i => (z i).2) hz
      have hTrefl := relationSquares_refl hprefl k
      have hTsymm := relationSquares_symm hpsymm k
      have hcommon (a c : A) : sharesNeighbor T a c := by
        obtain ⟨b, hab, hbc⟩ := hfull a c
        exact ⟨b, hab, hTsymm hbc⟩
      have hTeq := eq_univ_of_common_neighbors hM hM hfreeM hfreeM ht hT
        (fun a => ⟨a, hTrefl a⟩) hcommon
      intro a c
      change (a, c) ∈ T
      rw [hTeq]
      exact Set.mem_univ _
  exact eq_univ_of_common_neighbors hM hN hfreeM hfreeN ht hR hright (hdescend k hk)

end TopicsUA.CSP
