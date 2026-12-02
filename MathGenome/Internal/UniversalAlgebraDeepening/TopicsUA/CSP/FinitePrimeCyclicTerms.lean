import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicCounterexample
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicOverlapLoop
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicPrefixLinked

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u

open private minimalAbsorber_preimage_of_bijective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicPrefixLinked

private theorem oneCoordinateRectangle
    {S : Signature.{s}} {A : Type u} [Finite A] {p : ℕ}
    {M : Algebra S A} {R : Set (Fin p → A)} (hR : IsCyclicObstruction M R)
    (h : 1 ≤ p) (I : Fin 1 → Set A) (hI : ∀ i, IsMinimalAbsorber M (I i)) :
    IsCyclicPrefixRectangle hR.subuniverse h I := by
  refine ⟨fun a _ => (hR.prefix_one h).symm ▸ Set.mem_univ a, ?_⟩
  obtain ⟨e, he⟩ := hR.prefix_one_iso h
  have hpreimage :
      e.toHom ⁻¹' I 0 = {a : cyclicPrefix R h | ∀ i, a.val i ∈ I i} := by
    ext a
    change (e a ∈ I 0) ↔ ∀ i, a.val i ∈ I i
    rw [he a]
    exact ⟨fun ha i => (Subsingleton.elim (0 : Fin 1) i) ▸ ha, fun ha => ha 0⟩
  rw [← hpreimage]
  exact minimalAbsorber_preimage_of_bijective (hI 0) e.toHom e.toEquiv.bijective

private theorem IsCyclicObstruction.impossible
    {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {p : ℕ}
    {M : Algebra S A} {R : Set (Fin p → A)} (hR : IsCyclicObstruction M R)
    (hsimple : M.IsSimple)
    (htaylor : ∃ (n : ℕ) (t : Term S (Fin n)), Tame.IsTaylorTerm M t) : False := by
  have hcommon : HasCommonTaylorTerm M M := by
    obtain ⟨n, t, htidem, hwords⟩ := htaylor
    refine ⟨n, t, htidem, htidem, fun i => ?_⟩
    obtain ⟨l, r, hdiff, heq⟩ := hwords i
    exact ⟨l, r, hdiff, heq, heq⟩
  have invariants (n : ℕ) (hn : 0 < n) (h : n ≤ p) :
      CyclicPrefixDiagonalInvariant hR.subuniverse h ∧
        CyclicPrefixRectangleInvariant hR.subuniverse h := by
    induction n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n ih =>
      by_cases hn' : 0 < n
      · obtain ⟨hdiag, hrect⟩ := ih hn' (Nat.le_trans (Nat.le_succ n) h)
        obtain ⟨I, hI, hIn⟩ := hdiag
        have hlink := hR.prefixExtension_linked hsimple hcommon hn' h hI hIn hrect
        have hnext := hR.nextPrefix_rectangleInvariant hcommon h hrect hlink
        exact ⟨hR.diagonalInvariant_next hsimple htaylor hn' h ⟨I, hI, hIn⟩ hrect hnext, hnext⟩
      · have : n = 0 := Nat.eq_zero_of_not_pos hn'
        subst n
        obtain ⟨I, _, hI⟩ := (absorbs_univ M).exists_minimalAbsorber_subset
        exact ⟨⟨I, hI, oneCoordinateRectangle hR h _ (fun _ => hI)⟩,
          fun J hJ _ => oneCoordinateRectangle hR h J hJ⟩
  obtain ⟨I, hI, hfull, _⟩ := (invariants p hR.prime.pos (le_refl p)).1
  obtain ⟨a, ha⟩ := hI.1.2.1
  have hconst := hfull (fun _ => a) (fun _ => ha)
  rw [cyclicPrefix_full] at hconst
  exact hR.no_constant a hconst

/-- A finite nonempty idempotent algebra with a Taylor term has a cyclic term
of each prime arity larger than its cardinality (CS15). -/
theorem exists_cyclicTerm_of_prime_arity
    {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
    (M : Algebra S A) {p : ℕ} (hM : IsIdempotentAlgebra M)
    (htaylor : ∃ (n : ℕ) (t : Term S (Fin n)), Tame.IsTaylorTerm M t)
    (hp : p.Prime) (hcard : Nat.card A < p) :
    ∃ c : Term S (Fin p), IsCyclic (fun a => c.eval M a) := by
  classical
  by_contra hcounter
  obtain ⟨n, t, htidem, hwords⟩ := htaylor
  choose left right hdiff heq using hwords
  obtain ⟨B, hFinite, hNonempty, N, _, _, hNt, _, _, _, _, hsimple, R, hR, _, _⟩ :=
    exists_smallest_cyclic_counterexample M t left right hp hcard hdiff hM ⟨htidem, heq⟩ hcounter
  exact IsCyclicObstruction.impossible hR hsimple
    ⟨n, t, hNt.1, fun i => ⟨left i, right i, hdiff i, hNt.2 i⟩⟩

end TopicsUA.CSP
