import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.ChangeOfDomain
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.LocalBinaryAbsorption

/-! Simultaneous full neighbors in a linked relation (SA10). -/

namespace TopicsUA.CSP

open UniversalAlgebra

open private specialWNU_of_injective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.ChangeOfDomain

universe s u v

variable {S : Signature.{s}} {A : Type u} {B : Type v}

section

variable {M : Algebra S A} {N : Algebra S B} {w : S.Symbol} {R : Set (A × B)}

private def restrictRight (R : Set (A × B)) (D : Set B) : Set (A × D) :=
  {p | (p.1, p.2.val) ∈ R}

private theorem compatible_restrictRight (hR : IsCompatibleRelation M N R)
    {D : Set B} (hD : IsSubuniverse N D) :
    IsCompatibleRelation M hD.algebra (restrictRight R D) :=
  fun σ a ha => hR σ (fun i => ((a i).1, (a i).2.val)) ha

private theorem row_isSubuniverse (hR : IsCompatibleRelation M N R)
    (hM : ∀ σ a, M.op σ (fun _ => a) = a) (a : A) :
    IsSubuniverse N {b | (a, b) ∈ R} := by
  intro σ b hb
  have h := hR σ (fun i => (a, b i)) hb
  change (M.op σ (fun _ => a), N.op σ b) ∈ R at h
  change (a, N.op σ b) ∈ R
  rwa [hM] at h

private theorem center_fullColumns [Finite A] [Finite B] [Nonempty A]
    (hN : ∀ σ b, N.op σ (fun _ => b) = b)
    (hwM : IsSpecialWNU (M.op w)) (hwN : IsSpecialWNU (N.op w))
    (hMba : HasNoProperBinaryAbsorber M)
    (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R) :
    IsCenter N w {b | ∀ a, (a, b) ∈ R} := by
  let Q : Set (B × A) := Prod.swap ⁻¹' R
  have hQ : IsCompatibleRelation N M Q :=
    fun σ a ha => hR σ (fun i => (a i).swap) ha
  obtain ⟨hleft, hright⟩ := (isSubdirect_iff R).mp hsub
  have hQsub : IsSubdirect Q := (isSubdirect_iff Q).mpr ⟨hright, hleft⟩
  exact isCenter_of_witness hN hwN hwM hMba hQ hQsub

/-- The restriction of the relation to a binary absorber of the right factor
still projects onto the entire left factor. -/
private theorem left_surjective_of_binaryAbsorber
    (hMba : HasNoProperBinaryAbsorber M)
    (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R)
    {K : Set B} (hK : IsBinaryAbsorber N K) :
    ∀ a : A, ∃ b ∈ K, (a, b) ∈ R := by
  let fst : Hom hR.algebra M := (Hom.prodFst M N).comp hR.inclusion
  let snd : Hom hR.algebra N := (Hom.prodSnd M N).comp hR.inclusion
  obtain ⟨hKclosed, hKne, t, ht⟩ := hK
  obtain ⟨hpre, hprene, hpret⟩ :=
    binaryAbsorption_preimage_of_surjective snd hsub.2 hKclosed hKne ht
  obtain ⟨himg, himgne, himgt⟩ := binaryAbsorption_image fst hsub.1 hpre hprene hpret
  have hfull : fst '' (snd ⁻¹' K) = Set.univ :=
    hMba _ ⟨himg, himgne, t, himgt⟩
  intro a
  have ha : a ∈ fst '' (snd ⁻¹' K) := hfull ▸ Set.mem_univ a
  obtain ⟨⟨⟨a', b⟩, hab⟩, hb, heq⟩ := ha
  change a' = a at heq
  subst a'
  exact ⟨b, hb, hab⟩

private theorem fullColumns_nonempty_of_commonNeighbors [Finite A] [Finite B] [Nonempty A]
    (hM : ∀ σ a, M.op σ (fun _ => a) = a)
    (hwM : IsSpecialWNU (M.op w)) (hwN : IsSpecialWNU (N.op w))
    (hMba : HasNoProperBinaryAbsorber M) (hMc : HasNoProperCenter M w)
    (hR : IsCompatibleRelation M N R)
    (hpair : ∀ a a' : A, ∃ b : B, (a, b) ∈ R ∧ (a', b) ∈ R) :
    ({b : B | ∀ a : A, (a, b) ∈ R} : Set B).Nonempty := by
  classical
  let a₀ : A := Classical.choice inferInstance
  let Row : Set B := {b | (a₀, b) ∈ R}
  -- Minimize the size of a subalgebra of this row whose left projection is full.
  let Eligible (D : Set B) :=
    IsSubuniverse N D ∧ D ⊆ Row ∧ ∀ a : A, ∃ b ∈ D, (a, b) ∈ R
  have hRow : Eligible Row := ⟨row_isSubuniverse hR hM a₀, le_rfl, hpair a₀⟩
  obtain ⟨D, ⟨hD, hDrow, hDleft⟩, hDmin⟩ :=
    exists_minimalFor_of_wellFoundedLT Eligible Set.ncard ⟨Row, hRow⟩
  have hDsub : IsSubdirect (restrictRight R D) := by
    refine (isSubdirect_iff _).mpr ⟨?_, fun b => ⟨a₀, hDrow b.property⟩⟩
    intro a
    obtain ⟨b, hb, hab⟩ := hDleft a
    exact ⟨⟨b, hb⟩, hab⟩
  have hRD := compatible_restrictRight hR hD
  have hDba : HasNoProperBinaryAbsorber hD.algebra := by
    intro K hK
    by_contra hKproper
    let E : Set B := Subtype.val '' K
    have hED : E ⊆ D := by
      rintro b ⟨c, _, rfl⟩
      exact c.property
    have hEs : E ⊂ D := by
      refine lt_of_le_of_ne hED ?_
      intro hEq
      apply hKproper
      apply Set.eq_univ_of_forall
      intro d
      have hd : d.val ∈ E := by
        rw [hEq]
        exact d.property
      obtain ⟨e, he, heq⟩ := hd
      exact (Subtype.ext heq : e = d) ▸ he
    have hE : Eligible E := by
      refine ⟨hD.inclusion.isSubuniverse_image hK.1, hED.trans hDrow, ?_⟩
      intro a
      obtain ⟨b, hb, hab⟩ := left_surjective_of_binaryAbsorber hMba hRD hDsub hK a
      exact ⟨b.val, ⟨b, hb, rfl⟩, hab⟩
    have hlt := Set.ncard_lt_ncard hEs
    exact (not_lt_of_ge (hDmin hE hlt.le)) hlt
  obtain ⟨b, hb, _⟩ := hDleft a₀
  let : Nonempty D := ⟨⟨b, hb⟩⟩
  have hwD := specialWNU_of_injective hD.inclusion Subtype.val_injective hwN
  have hC := isCenter_of_witness hM hwM hwD hDba hRD hDsub
  have hfull := hMc _ hC ⟨a₀, fun d => hDrow d.property⟩
  refine ⟨b, fun a => ?_⟩
  have ha : a ∈ fullRows (restrictRight R D) := hfull ▸ Set.mem_univ a
  exact ha ⟨b, hb⟩

private def commonNeighbors (R : Set (A × B)) : Set (A × A) :=
  {p | ∃ b : B, (p.1, b) ∈ R ∧ (p.2, b) ∈ R}

private theorem compatible_commonNeighbors (hR : IsCompatibleRelation M N R) :
    IsCompatibleRelation M M (commonNeighbors R) := by
  classical
  intro σ a ha
  have hwitness (i : Fin (S.arity σ)) :
      ∃ b : B, ((a i).1, b) ∈ R ∧ ((a i).2, b) ∈ R := ha i
  choose b h₁ h₂ using hwitness
  exact ⟨N.op σ b, hR σ (fun i => ((a i).1, b i)) h₁, hR σ (fun i => ((a i).2, b i)) h₂⟩

private theorem commonNeighbors_symm (a a' : A) :
    (a, a') ∈ commonNeighbors R → (a', a) ∈ commonNeighbors R :=
  fun ⟨b, hab, ha'b⟩ => ⟨b, ha'b, hab⟩

/-- Starting at a symmetric relation, taking common neighbors squares the relation. -/
private def iteratedCommonNeighbors (P : Set (A × A)) : Nat → Set (A × A)
  | 0 => P
  | n + 1 => commonNeighbors (iteratedCommonNeighbors P n)

private theorem iteratedCommonNeighbors_refl
    (hleft : ∀ a : A, ∃ b : B, (a, b) ∈ R) (n : Nat) (a : A) :
    (a, a) ∈ iteratedCommonNeighbors (commonNeighbors R) n := by
  induction n with
  | zero =>
    obtain ⟨b, hab⟩ := hleft a
    exact ⟨b, hab, hab⟩
  | succ n ih => exact ⟨a, ih, ih⟩

private theorem exists_iteratedCommonNeighbors_full [Finite A]
    (hsub : IsSubdirect R) (hlinked : IsLinked R) :
    ∃ n, iteratedCommonNeighbors (commonNeighbors R) n = Set.univ := by
  classical
  let P := commonNeighbors R
  let Q := iteratedCommonNeighbors P
  obtain ⟨hleft, hright⟩ := (isSubdirect_iff R).mp hsub
  have hrefl := iteratedCommonNeighbors_refl hleft
  have hsymm (n : Nat) (a b : A) : (a, b) ∈ Q n → (b, a) ∈ Q n := by
    cases n with
    | zero => exact commonNeighbors_symm a b
    | succ n => exact commonNeighbors_symm a b
  have hmono : Monotone Q := monotone_nat_of_le_succ (fun n p hp => ⟨p.2, hp, hrefl n p.2⟩)
  have hchain {a b : A} (h : Relation.ReflTransGen (fun a b => (a, b) ∈ P) a b) :
      ∃ n, (a, b) ∈ Q n := by
    induction h with
    | refl => exact ⟨0, hrefl 0 a⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, b, hn, hsymm n b c (hmono (Nat.zero_le n) hbc)⟩
  -- Send each right vertex to one of its left neighbors. Every graph edge then
  -- maps to a pair of left vertices with a common neighbor.
  choose neighbor hneighbor using hright
  let f : A ⊕ B → A := Sum.elim id neighbor
  have hmap : ∀ x y, (bipartiteGraph R).Adj x y → (f x, f y) ∈ P := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact False.elim h
      | inr b => exact ⟨b, h, hneighbor b⟩
    | inr b =>
      cases y with
      | inl a => exact ⟨b, hneighbor b, h⟩
      | inr b' => exact False.elim h
  have hpairs (p : A × A) : ∃ n, p ∈ Q n := by
    obtain ⟨a, b⟩ := p
    have hconn : (bipartiteGraph R).Connected := hlinked
    have hwalk := ((bipartiteGraph R).reachable_iff_reflTransGen (.inl a) (.inl b)).mp
      (hconn (.inl a) (.inl b))
    exact hchain (Relation.ReflTransGen.lift f hmap (.inl a) (.inl b) hwalk)
  choose index hindex using hpairs
  let : Fintype A := Fintype.ofFinite A
  refine ⟨Finset.univ.sup index, Set.eq_univ_of_forall (fun p => ?_)⟩
  exact hmono (Finset.le_sup (Finset.mem_univ p)) (hindex p)

private theorem fullColumns_nonempty_of_linked [Finite A] [Finite B] [Nonempty A]
    (hM : ∀ σ a, M.op σ (fun _ => a) = a)
    (hwM : IsSpecialWNU (M.op w)) (hwN : IsSpecialWNU (N.op w))
    (hMba : HasNoProperBinaryAbsorber M) (hMc : HasNoProperCenter M w)
    (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R) (hlinked : IsLinked R) :
    ({b : B | ∀ a : A, (a, b) ∈ R} : Set B).Nonempty := by
  let P := commonNeighbors R
  let Q := iteratedCommonNeighbors P
  obtain ⟨hleft, _⟩ := (isSubdirect_iff R).mp hsub
  have hrefl := iteratedCommonNeighbors_refl hleft
  have hcompat (n : Nat) : IsCompatibleRelation M M (Q n) := by
    induction n with
    | zero => exact compatible_commonNeighbors hR
    | succ n ih => exact compatible_commonNeighbors ih
  have hdescend (n : Nat) : Q n = Set.univ → P = Set.univ := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hnext
      have hpair (a a' : A) : ∃ b : A, (a, b) ∈ Q n ∧ (a', b) ∈ Q n := by
        have h : (a, a') ∈ Q (n + 1) := hnext ▸ Set.mem_univ _
        exact h
      have hne := fullColumns_nonempty_of_commonNeighbors hM hwM hwM hMba hMc (hcompat n) hpair
      have hQsub : IsSubdirect (Q n) :=
        (isSubdirect_iff _).mpr ⟨fun a => ⟨a, hrefl n a⟩, fun a => ⟨a, hrefl n a⟩⟩
      have hC := center_fullColumns hM hwM hwM hMba (hcompat n) hQsub
      have hfull := hMc _ hC hne
      apply ih
      apply Set.eq_univ_of_forall
      rintro ⟨a, b⟩
      have hb : b ∈ {b : A | ∀ a : A, (a, b) ∈ Q n} := hfull ▸ Set.mem_univ b
      exact hb a
  obtain ⟨n, hn⟩ := exists_iteratedCommonNeighbors_full hsub hlinked
  have hP := hdescend n hn
  apply fullColumns_nonempty_of_commonNeighbors hM hwM hwN hMba hMc hR
  intro a a'
  have h : (a, a') ∈ P := hP ▸ Set.mem_univ _
  exact h

end

/-- The full columns of a linked compatible subdirect relation are nonempty,
binary absorbing, and central when the left algebra has neither proper type. -/
theorem linked_fullColumns [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    {M : Algebra S A} {N : Algebra S B} {w : S.Symbol} {R : Set (A × B)}
    (hM : ∀ σ a, M.op σ (fun _ => a) = a)
    (hN : ∀ σ b, N.op σ (fun _ => b) = b)
    (hwM : IsSpecialWNU (M.op w)) (hwN : IsSpecialWNU (N.op w))
    (hMba : HasNoProperBinaryAbsorber M) (hMc : HasNoProperCenter M w)
    (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R) (hlinked : IsLinked R) :
    let U : Set B := {b | ∀ a : A, (a, b) ∈ R}
    U.Nonempty ∧ IsBinaryAbsorber N U ∧ IsCenter N w U := by
  classical
  let U : Set B := {b | ∀ a : A, (a, b) ∈ R}
  change U.Nonempty ∧ IsBinaryAbsorber N U ∧ IsCenter N w U
  have hne := fullColumns_nonempty_of_linked hM hwM hwN hMba hMc hR hsub hlinked
  have hC : IsCenter N w U := center_fullColumns hN hwM hwN hMba hR hsub
  refine ⟨hne, hC.isBinaryAbsorber_of_local hne ?_, hC⟩
  intro b hb c hc
  obtain ⟨a, hab⟩ := ((isSubdirect_iff R).mp hsub).2 b
  let H := generatedSubuniverse N ({b, c} : Set B)
  have hH : IsSubuniverse N H := generatedSubuniverse_isSubuniverse N {b, c}
  have hbH : b ∈ H := subset_generatedSubuniverse N _ (by simp)
  have hcH : c ∈ H := subset_generatedSubuniverse N _ (by simp)
  let : Nonempty H := ⟨⟨b, hbH⟩⟩
  have hrow : H ⊆ {d : B | (a, d) ∈ R} := by
    apply generatedSubuniverse_least (row_isSubuniverse hR hM a)
    simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using
      (show b ∈ {d : B | (a, d) ∈ R} ∧ c ∈ {d : B | (a, d) ∈ R} from ⟨hab, hc a⟩)
  have hRHsub : IsSubdirect (restrictRight R H) :=
    (isSubdirect_iff _).mpr ⟨fun a' => ⟨⟨c, hcH⟩, hc a'⟩, fun d => ⟨a, hrow d.property⟩⟩
  by_contra hlocal
  have hHba : HasNoProperBinaryAbsorber hH.algebra :=
    fun K hK => by_contra fun hKproper => hlocal ⟨K, hK, hKproper⟩
  have hwH := specialWNU_of_injective hH.inclusion Subtype.val_injective hwN
  have hCH := isCenter_of_witness hM hwM hwH hHba (compatible_restrictRight hR hH) hRHsub
  have hfull := hMc _ hCH ⟨a, fun d => hrow d.property⟩
  apply hb
  intro a'
  have ha' : a' ∈ fullRows (restrictRight R H) := hfull ▸ Set.mem_univ a'
  exact ha' ⟨b, hbH⟩

end TopicsUA.CSP
