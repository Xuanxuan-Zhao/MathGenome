import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CompatibleLoop
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LinkedProduct
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.SmoothAbsorberDescent
import Mathlib.SetTheory.Cardinal.NatCard

namespace TopicsUA.CSP

open UniversalAlgebra TopicsUA.Tame SmoothWalks BalancedFences SmoothAbsorberDescent

universe s u

open private fence_succ fence_one fence_add length_forwards wordWalk_exists_source
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BalancedFences
open private wordImage mem_wordImage wordImage_subuniverse wordWalk_map
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.SmoothAbsorberDescent

section
variable {A : Type u} {E : A → A → Prop} {a b c : A}

private abbrev forwardWord (n : ℕ) : Word := List.replicate n .forward

private abbrev ForwardWalk (E : A → A → Prop) (n : ℕ) : A → A → Prop :=
  wordWalk E (forwardWord n)

private theorem forward_succ {n : ℕ} :
    ForwardWalk E (n + 1) a b ↔ ∃ c, E a c ∧ ForwardWalk E n c b := Iff.rfl

private theorem forward_one : ForwardWalk E 1 a b ↔ E a b := by
  change (∃ c, E a c ∧ c = b) ↔ _
  simp

private theorem forward_add {m n : ℕ} (hab : ForwardWalk E m a b)
    (hbc : ForwardWalk E n b c) : ForwardWalk E (m + n) a c := by
  change wordWalk E (List.replicate (m + n) .forward) a c
  rw [List.replicate_add]
  exact wordWalk_append_of hab hbc

private theorem forward_exists_target (hs : smooth E) (n : ℕ) (a : A) :
    ∃ b, ForwardWalk E n a b := by
  induction n generalizing a with
  | zero => exact ⟨a, rfl⟩
  | succ n ih =>
    obtain ⟨c, hac⟩ := (hs a).2
    obtain ⟨b, hcb⟩ := ih c
    exact ⟨b, forward_succ.mpr ⟨c, hac, hcb⟩⟩

private theorem fence_one_iff {k : ℕ} :
    wordWalk E (fence k 1) a b ↔ ∃ c, ForwardWalk E k a c ∧ ForwardWalk E k b c := by
  rw [fence_one, wordWalk_append]
  have hback {x y : A} :
      wordWalk E (List.replicate k .backward) x y ↔ ForwardWalk E k y x := by
    constructor <;> intro h <;>
      simpa [reverseWord, Orientation.flip] using wordWalk_reverse h
  simp only [hback]

private theorem fence_zero_height (r : ℕ) : fence 0 r = [] := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

private theorem forward_linked (hs : smooth E) {k r : ℕ} {a : A}
    (hall : ∀ b, wordWalk E (fence k r) a b) :
    IsLinked {p | ForwardWalk E k p.1 p.2} := by
  let R : Set (A × A) := {p | ForwardWalk E k p.1 p.2}
  let G := bipartiteGraph R
  change G.Connected
  have hleft {n : ℕ} {x y : A} (h : wordWalk E (fence k n) x y) :
      G.Reachable (.inl x) (.inl y) := by
    induction n generalizing x y with
    | zero =>
      change x = y at h
      subst y
      exact .rfl
    | succ n ih =>
      rw [fence_add] at h
      obtain ⟨z, hxz, hzy⟩ := (wordWalk_append (fence k n) (fence k 1)).mp h
      obtain ⟨d, hzd, hyd⟩ := fence_one_iff.mp hzy
      have hz : G.Adj (.inl z) (.inr d) := hzd
      have hy : G.Adj (.inr d) (.inl y) := hyd
      exact (ih hxz).trans (hz.reachable.trans hy.reachable)
  have hroot : ∀ v, G.Reachable (.inl a) v := by
    rintro (b | b)
    · exact hleft (hall b)
    · obtain ⟨x, hx⟩ := wordWalk_exists_source hs (forwardWord k) b
      have hxb : G.Adj (.inl x) (.inr b) := hx
      exact (hleft (hall x)).trans hxb.reachable
  have : Nonempty (A ⊕ A) := ⟨.inl a⟩
  exact ⟨fun x y => (hroot x).symm.trans (hroot y)⟩

private theorem forward_subdirect (hs : smooth E) (k : ℕ) :
    IsSubdirect {p | ForwardWalk E k p.1 p.2} :=
  (isSubdirect_iff _).mpr ⟨forward_exists_target hs k, wordWalk_exists_source hs (forwardWord k)⟩

private theorem closed_walk_of_different_lengths {m : ℕ}
    (hshort : ForwardWalk E m a b) (hlong : ForwardWalk E (m + 1) a b) :
    ∃ w, algebraicLength w = 1 ∧ wordWalk E w a a := by
  refine ⟨forwardWord (m + 1) ++ reverseWord (forwardWord m), ?_,
    wordWalk_append_of hlong (wordWalk_reverse hshort)⟩
  rw [algebraicLength_append, algebraicLength_reverseWord, length_forwards, length_forwards]
  omega

/-- A forward walk belongs to the induced graph if the starting vertex and
every possible proper suffix start belong to the set. -/
private theorem within_of_forward_suffixes {U : Set A} {n : ℕ}
    (ha : a ∈ U) (hab : ForwardWalk E n a b)
    (hU : ∀ j < n, ∀ x, ForwardWalk E j x b → x ∈ U) :
    ForwardWalk (within E U) n a b := by
  induction n generalizing a with
  | zero => exact hab
  | succ n ih =>
    obtain ⟨c, hac, hcb⟩ := forward_succ.mp hab
    have hc := hU n (Nat.lt_succ_self n) c hcb
    exact forward_succ.mpr ⟨c, ⟨hac, ha, hc⟩, ih hc hcb
      (fun j hj => hU j (Nat.lt_trans hj (Nat.lt_succ_self n)))⟩

end

section
variable {S : Signature.{s}} {A : Type u} {M : Algebra S A} {E : A → A → Prop}

private theorem forward_compatible (hE : IsCompatibleRelation M M {p | E p.1 p.2}) (k : ℕ) :
    IsCompatibleRelation M M {p | ForwardWalk E k p.1 p.2} := by
  have h : Compatible M (ForwardWalk E k) := by
    induction k with
    | zero =>
      intro σ x y hxy
      exact congrArg (M.op σ) (funext hxy)
    | succ k ih =>
      have he : Compatible M E := fun σ x y hxy => hE σ (fun i => (x i, y i)) hxy
      exact he.comp ih
  exact fun σ x hx => h σ (fun i => (x i).1) (fun i => (x i).2) hx

/-- On a finite carrier, the union of the fence images from a fixed start is
one of those images. -/
private theorem stabilized_fence [Finite A] (hs : smooth E) (k : ℕ) (a : A) :
    ∃ r, ∀ b, wordWalk E (fence k r) a b ↔ ∃ n, wordWalk E (fence k n) a b := by
  classical
  let U : Set A := {b | ∃ n, wordWalk E (fence k n) a b}
  have : Nonempty U := ⟨⟨a, 0, rfl⟩⟩
  choose n hn using fun b : U => b.property
  obtain ⟨z, hz⟩ := Finite.exists_max n
  refine ⟨n z, fun b => ⟨fun hb => ⟨_, hb⟩, ?_⟩⟩
  intro hb
  let x : U := ⟨b, hb⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hz x)
  rw [hd, fence_add]
  exact wordWalk_append_of (hn x)
    (wordWalk_self_of_algebraicLength_zero hs (algebraicLength_fence k d) b)

/-- If all length-`m + 1` walks are available, pruning a nonempty set closed
under height-`m` fences preserves two walks with lengths differing by one. -/
private theorem core_of_full_forward [Finite A] (hs : smooth E)
    {U : Set A} (hne : U.Nonempty) {m : ℕ}
    (hclosed : ∀ ⦃b c d⦄, b ∈ U → ForwardWalk E m b d → ForwardWalk E m c d → c ∈ U)
    (hfull : ∀ b c, ForwardWalk E (m + 1) b c) :
    ∃ (b : smoothCore E U) (w : Word), algebraicLength w = 1 ∧
      wordWalk (induced E (smoothCore E U)) w b b := by
  let B := smoothCore E U
  have hbne : B.Nonempty := by
    apply core_nonempty_of_one_sided hne
    right
    intro b hb
    obtain ⟨d, hbd⟩ := forward_exists_target hs m b
    obtain ⟨c, hbc, hcd⟩ := forward_succ.mp (hfull b d)
    exact ⟨c, hclosed hb hbd hcd, hbc⟩
  have ⟨hBU, hBs⟩ := coreSmooth E U
  obtain ⟨b, hb⟩ := hbne
  let x : B := ⟨b, hb⟩
  obtain ⟨y, hxy⟩ := forward_exists_target hBs m x
  have hshort_suffix {j : ℕ} (hj : j ≤ m) {c : A} (hc : ForwardWalk E j c y.val) : c ∈ U := by
    obtain ⟨z, hyz⟩ := forward_exists_target hBs (m - j) y
    obtain ⟨v, hvz⟩ := wordWalk_exists_source hBs (forwardWord m) z
    have hext : ForwardWalk E (m - j) y.val z.val :=
      wordWalk_map Subtype.val (fun _ _ h => h) hyz
    have hcz : ForwardWalk E m c z.val := by
      simpa only [Nat.add_sub_of_le hj] using forward_add hc hext
    exact hclosed (hBU v.property) (wordWalk_map Subtype.val (fun _ _ h => h) hvz) hcz
  have hwithin : ForwardWalk (within E U) (m + 1) x.val y.val :=
    within_of_forward_suffixes (hBU x.property) (hfull x.val y.val)
      (fun j hj _ hc => hshort_suffix (Nat.le_of_lt_succ hj) hc)
  have hlong : ForwardWalk (induced E B) (m + 1) x y :=
    wordWalk_induced_iff.mpr (coreRetainsWalk x.property y.property hwithin)
  obtain ⟨w, hw, hwalk⟩ := closed_walk_of_different_lengths hxy hlong
  exact ⟨x, w, hw, hwalk⟩

private theorem taylor_self
    (ht : ∃ (n : ℕ) (t : Term S (Fin n)), IsTaylorTerm M t) :
    HasCommonTaylorTerm M M := by
  obtain ⟨n, t, hi, hw⟩ := ht
  refine ⟨n, t, hi, hi, fun i => ?_⟩
  obtain ⟨l, r, hne, h⟩ := hw i
  exact ⟨l, r, hne, h, h⟩

/-- In a single qualifying component without proper absorbers, the least full
fence height either gives a loop or yields a strictly smaller smooth subalgebra
with a closed walk of algebraic length one. -/
private theorem absorber_free_descent [Finite A]
    (hM : IsIdempotentAlgebra M)
    (ht : ∃ (n : ℕ) (t : Term S (Fin n)), IsTaylorTerm M t)
    (hE : IsCompatibleRelation M M {p | E p.1 p.2}) (hs : smooth E)
    (hfree : ∀ I : Set A, Absorbs M I → I = Set.univ)
    {a : A} {q : Word} (hq : algebraicLength q = 1) (hw : wordWalk E q a a)
    (hH : weakComponent E a = Set.univ) :
    (∃ x, E x x) ∨
      ∃ B : Set A, B ⊂ Set.univ ∧ IsSubuniverse M B ∧ smooth (induced E B) ∧
        ∃ (b : B) (w : Word), algebraicLength w = 1 ∧ wordWalk (induced E B) w b b := by
  classical
  have : Nonempty A := ⟨a⟩
  let P (k : ℕ) := 0 < k ∧ ∃ (c : A) (r : ℕ), ∀ b, wordWalk E (fence k r) c b
  have hex : ∃ k, P k := by
    obtain ⟨c, _, k, r, hreach⟩ := fenceReach hs hq hw
    have hall (b : A) := (hreach b).mpr (hH ▸ Set.mem_univ b)
    cases k with
    | zero =>
      refine ⟨1, Nat.zero_lt_one, c, 0, fun b => ?_⟩
      rw [fence_zero_height] at hall
      exact hall b
    | succ k => exact ⟨k + 1, Nat.succ_pos _, c, r, hall⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k, P k ∧ ∀ j < k, ¬P j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hj => Nat.find_min hex hj⟩
  obtain ⟨hkpos, c, r, hall⟩ := hk
  let R : Set (A × A) := {p | ForwardWalk E k p.1 p.2}
  have hR : R = Set.univ :=
    eq_univ_of_linked_subdirect M M R hM hM (taylor_self ht) hfree hfree
      (forward_compatible hE k) (forward_subdirect hs k) (forward_linked hs hall)
  have hfull (b d : A) : ForwardWalk E k b d :=
    show (b, d) ∈ R from hR ▸ Set.mem_univ (b, d)
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hkpos).elim
  | succ m =>
    by_cases hm : m = 0
    · subst m
      exact .inl ⟨a, forward_one.mp (hfull a a)⟩
    right
    let U : Set A := {b | ∃ n, wordWalk E (fence m n) a b}
    obtain ⟨n, hn⟩ := stabilized_fence hs m a
    have hproper : U ⊂ Set.univ := by
      apply lt_of_le_of_ne (Set.subset_univ _)
      intro heq
      have hreach (b : A) : wordWalk E (fence m n) a b :=
        (hn b).mpr (show b ∈ U from heq ▸ Set.mem_univ b)
      exact hmin m (Nat.lt_succ_self _) ⟨Nat.pos_of_ne_zero hm, a, n, hreach⟩
    have hU : IsSubuniverse M U := by
      have himage : wordImage E (fence m n) {a} = U := by
        ext b
        rw [mem_wordImage, Set.mem_ofPred_eq, ← hn b]
        simp
      have ha : IsSubuniverse M {a} := by
        intro σ x hx
        simp only [Set.mem_singleton_iff] at hx ⊢
        rw [show x = fun _ => a from funext hx]
        exact (hM σ).2 a
      rw [← himage]
      exact wordImage_subuniverse hE _ ha
    have hclosed {b d e : A} (hb : b ∈ U)
        (hbe : ForwardWalk E m b e) (hde : ForwardWalk E m d e) : d ∈ U := by
      obtain ⟨j, hj⟩ := hb
      refine ⟨j + 1, ?_⟩
      rw [fence_add]
      exact wordWalk_append_of hj (fence_one_iff.mpr ⟨e, hbe, hde⟩)
    have ⟨hsub, hsm⟩ := coreSmooth E U
    exact ⟨smoothCore E U, lt_of_le_of_lt hsub hproper, coreSubuniverse hE hU, hsm,
      core_of_full_forward (U := U) hs ⟨a, 0, rfl⟩ (fun _ _ _ hb hbe hde => hclosed hb hbe hde) hfull⟩

private theorem subuniverse_idempotent {U : Set A} (hU : IsSubuniverse M U)
    (hM : IsIdempotentAlgebra M) : IsIdempotentAlgebra hU.algebra :=
  fun σ => ⟨(hM σ).1, fun x => Subtype.ext ((hM σ).2 x.val)⟩

private theorem subuniverse_taylor {U : Set A} (hU : IsSubuniverse M U)
    (ht : ∃ (n : ℕ) (t : Term S (Fin n)), IsTaylorTerm M t) :
    ∃ (n : ℕ) (t : Term S (Fin n)), IsTaylorTerm hU.algebra t := by
  obtain ⟨n, t, hi, hw⟩ := ht
  refine ⟨n, t, ⟨hi.1, satisfiesIdentity_subuniverse hU hi.2⟩, fun i => ?_⟩
  obtain ⟨l, r, hne, h⟩ := hw i
  exact ⟨l, r, hne, satisfiesIdentity_subuniverse hU h⟩

private theorem card_lt_of_proper [Finite A] {U : Set A} (hU : U ⊂ Set.univ) :
    Nat.card U < Nat.card A := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ U := by
    by_contra! h
    exact hU.ne (Set.eq_univ_of_forall h)
  exact Finite.card_subtype_lt ha

private theorem minimalAbsorber_image {B : Set A} (hB : Absorbs M B)
    {K : Set B} (hK : IsMinimalAbsorber hB.1.algebra K) :
    IsMinimalAbsorber M (Subtype.val '' K) := by
  refine ⟨Absorbs.trans hB.1 hB hK.1, ?_⟩
  intro V hV hVa
  have hne : (Subtype.val ⁻¹' V : Set B).Nonempty := by
    obtain ⟨v, hv⟩ := hVa.2.1
    obtain ⟨x, _, rfl⟩ := hV hv
    exact ⟨x, hv⟩
  have hpre : (Subtype.val ⁻¹' V : Set B) ⊆ K := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hV hx
    exact (Subtype.ext heq : y = x) ▸ hy
  have hk := hK.2 _ hpre (hVa.restrict hB.1 hne)
  rintro _ ⟨y, hy, rfl⟩
  exact hk hy

end

private abbrev LoopConclusions {S : Signature.{s}} {A : Type u} (M : Algebra S A)
    (E : A → A → Prop) (a : A) : Prop :=
  (∃ x ∈ weakComponent E a, E x x) ∧
    ((∃ I, Absorbs M I ∧ I ⊆ weakComponent E a) →
      ∃ J, IsMinimalAbsorber M J ∧ J ⊆ weakComponent E a ∧ ∃ x ∈ J, E x x)

private theorem loop_induction (n : ℕ) :
    ∀ {S : Signature.{s}} {A : Type u} [Finite A], Nat.card A = n →
      ∀ {M : Algebra S A} {E : A → A → Prop}, IsIdempotentAlgebra M →
        (∃ (k : ℕ) (t : Term S (Fin k)), IsTaylorTerm M t) →
        IsCompatibleRelation M M {p | E p.1 p.2} → smooth E →
        ∀ {a : A} {q : Word}, algebraicLength q = 1 → wordWalk E q a a →
          LoopConclusions M E a := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S A inst hcard M E hM ht hE hs a q hq hw
    let H := weakComponent E a
    have ha : a ∈ H := Relation.ReflTransGen.refl
    have descend {U : Set A} (hU : IsSubuniverse M U) (hproper : U ⊂ Set.univ)
        (hsU : smooth (induced E U)) {b : U} {w : Word}
        (hl : algebraicLength w = 1) (hwU : wordWalk (induced E U) w b b) :
        LoopConclusions hU.algebra (induced E U) b :=
      ih (Nat.card U) (hcard ▸ card_lt_of_proper hproper) rfl
        (subuniverse_idempotent hU hM) (subuniverse_taylor hU ht)
        (inducedCompatible hE hU) hsU hl hwU
    by_cases hproperAbs : ∃ I : Set A, Absorbs M I ∧ I ⊂ Set.univ ∧ I ⊆ H
    · obtain ⟨I, hI, hIproper, hIH⟩ := hproperAbs
      obtain ⟨B, hB, hBproper, hBH, hBs, hconn, b, w, hwl, hwb⟩ :=
        properAbsorberDescent hM hE hs hq hw hI hIproper hIH
      have : Nonempty B := ⟨b⟩
      obtain ⟨K, hK, _, x, hx, hloop⟩ :=
        (descend hB.1 hBproper hBs hwl hwb).2
          ⟨Set.univ, absorbs_univ _, fun y _ => hconn b y⟩
      refine ⟨⟨x.val, hBH x.property, hloop⟩, fun _ => ?_⟩
      exact ⟨Subtype.val '' K, minimalAbsorber_image hB hK,
        fun _ ⟨y, _, hy⟩ => hy ▸ hBH y.property, x.val, ⟨x, hx, rfl⟩, hloop⟩
    by_cases hH : H = Set.univ
    · have : Nonempty A := ⟨a⟩
      have hfree (I : Set A) (hI : Absorbs M I) : I = Set.univ := by
        by_contra hIne
        exact hproperAbs ⟨I, hI, lt_of_le_of_ne (Set.subset_univ _) hIne,
          hH ▸ Set.subset_univ I⟩
      have hmin : IsMinimalAbsorber M Set.univ :=
        ⟨absorbs_univ M, fun I _ hI => (hfree I hI).symm.le⟩
      have finish (x : A) (hx : E x x) : LoopConclusions M E a :=
        ⟨⟨x, show x ∈ H from hH ▸ Set.mem_univ x, hx⟩,
          fun _ => ⟨Set.univ, hmin, show Set.univ ⊆ H from hH ▸ Set.Subset.rfl,
            x, Set.mem_univ x, hx⟩⟩
      rcases absorber_free_descent hM ht hE hs hfree hq hw hH with
        ⟨x, hx⟩ | ⟨B, hBproper, hB, hBs, b, w, hwl, hwb⟩
      · exact finish x hx
      · obtain ⟨x, _, hx⟩ := (descend hB hBproper hBs hwl hwb).1
        exact finish x.val hx
    · have hHproper : H ⊂ Set.univ := lt_of_le_of_ne (Set.subset_univ H) hH
      have hsub := componentSubuniverse hM hE hs hq hw
      let b : H := ⟨a, ha⟩
      have hb : wordWalk (induced E H) q b b := componentWordWalk hw
      obtain ⟨x, _, hx⟩ := (descend hsub hHproper (componentSmooth hs a) hq hb).1
      refine ⟨⟨x.val, x.property, hx⟩, ?_⟩
      rintro ⟨I, hI, hIH⟩
      exact (hproperAbs ⟨I, hI, lt_of_le_of_lt hIH hHproper, hIH⟩).elim

/-- A smooth compatible digraph has a loop in each weak component that has a
closed walk of algebraic length one. -/
theorem exists_loop_in_component {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {E : A → A → Prop} (hM : IsIdempotentAlgebra M)
    (ht : ∃ (n : ℕ) (t : Term S (Fin n)), IsTaylorTerm M t)
    (hE : IsCompatibleRelation M M {p | E p.1 p.2}) (hs : smooth E)
    {a : A} {q : Word} (hq : algebraicLength q = 1) (hw : wordWalk E q a a) :
    ∃ x ∈ weakComponent E a, E x x :=
  (loop_induction (Nat.card A) rfl hM ht hE hs hq hw).1

/-- A qualifying component that contains an absorber contains a loop in a
minimal absorber of the ambient algebra. -/
theorem exists_loop_in_minimal_absorber {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {E : A → A → Prop} (hM : IsIdempotentAlgebra M)
    (ht : ∃ (n : ℕ) (t : Term S (Fin n)), IsTaylorTerm M t)
    (hE : IsCompatibleRelation M M {p | E p.1 p.2}) (hs : smooth E)
    {a : A} {q : Word} (hq : algebraicLength q = 1) (hw : wordWalk E q a a)
    {I : Set A} (hI : Absorbs M I) (hIH : I ⊆ weakComponent E a) :
    ∃ J : Set A, IsMinimalAbsorber M J ∧ J ⊆ weakComponent E a ∧ ∃ x ∈ J, E x x :=
  (loop_induction (Nat.card A) rfl hM ht hE hs hq hw).2 ⟨I, hI, hIH⟩

end TopicsUA.CSP
