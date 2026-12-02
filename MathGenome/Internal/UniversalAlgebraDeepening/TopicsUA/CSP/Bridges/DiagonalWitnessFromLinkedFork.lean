import Batteries.Tactic.OpenPrivate
import Mathlib.SetTheory.Cardinal.NatCard
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.DiagonalWitnessFromLinkedFork
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.CenterAbsorption
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.LinkedFullNeighbors
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.LinkingRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.Projections

/-! A linked fork in a compatible quaternary relation yields a nondiagonal pair (V205). -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra
open DiagonalWitnessFromLinkedForkSpec (forkIncidence)

universe s u

variable {A : Type u} {n : Nat} {w : (Fin n → A) → A}
variable {R : Set ((A × A) × (A × A))}

local notation "Alg" => oneOperationAlgebra

private theorem mem_const (h : IsReflexive R) (a : A) : ((a, a), (a, a)) ∈ R :=
  h (show (a, a) ∈ Set.diagonal A from rfl)

private theorem eval_quad {S : Signature.{s}} {M : Algebra S A}
    (hR : IsCompatibleRelation (M.prod M) (M.prod M) R)
    {r : Nat} (t : Term S (Fin r)) (q : Fin r → (A × A) × (A × A))
    (hq : ∀ i, q i ∈ R) :
    ((t.eval M (fun i => (q i).1.1), t.eval M (fun i => (q i).1.2)),
      (t.eval M (fun i => (q i).2.1), t.eval M (fun i => (q i).2.2))) ∈ R := by
  have evalPair {X Y : Type u} (N : Algebra S X) (L : Algebra S Y) (v : Fin r → X × Y) :
      t.eval (N.prod L) v = (t.eval N (fun i => (v i).1), t.eval L (fun i => (v i).2)) :=
    Prod.ext ((Hom.prodFst N L).map_eval v t) ((Hom.prodSnd N L).map_eval v t)
  simpa only [evalPair] using hR.eval_mem t q hq

private def restrictQuad (R : Set ((A × A) × (A × A))) (C : Set A) :
    Set ((C × C) × (C × C)) :=
  {q | (((q.1.1 : A), (q.1.2 : A)), ((q.2.1 : A), (q.2.2 : A))) ∈ R}

private theorem right_reachable_restrict
    (hR : IsCompatibleRelation ((Alg w).prod (Alg w)) ((Alg w).prod (Alg w)) R)
    (hconst : IsReflexive R)
    (hpair : ∀ p ∈ leftProjection R, (p, p) ∈ R)
    (hlink : ∀ b c : A, (bipartiteGraph (forkIncidence R)).Reachable (.inr b) (.inr c))
    (hw : IsIdempotentAlgebra (Alg w)) {C : Set A} (hC : IsSubuniverse (Alg w) C)
    {r : Nat} {t : Term (oneOperationSignature n) (Fin r)} (ht : AbsorbsWith (Alg w) C t) :
    ∀ b c : C, (bipartiteGraph (forkIncidence (restrictQuad R C))).Reachable
      (.inr b) (.inr c) := by
  classical
  let value (a : Fin r → C) : C :=
    ⟨t.eval (Alg w) (fun j => (a j).val), hC.eval_mem t _ (fun j => (a j).property)⟩
  have updateReachable (a : Fin r → C) (i : Fin r) (c : C) :
      (bipartiteGraph (forkIncidence (restrictQuad R C))).Reachable
        (.inr (value a)) (.inr (value (Function.update a i c))) := by
    let xs (x : A) := Function.update (fun j => (a j).val) i x
    let entry (x : A) : C :=
      ⟨t.eval (Alg w) (xs x), ht.2 i _ (fun j hj => by simp [xs, hj])⟩
    have quad (x y z d : A) (h : ((x, y), (z, d)) ∈ R) :
        ((entry x, entry y), (entry z, entry d)) ∈ restrictQuad R C := by
      apply eval_quad hR t (fun j => ((xs x j, xs y j), (xs z j, xs d j)))
      intro j
      by_cases hj : j = i
      · subst j
        simpa [xs] using h
      · simpa [xs, hj] using mem_const hconst (a j).val
    let pair (p : leftProjection R) : leftProjection (restrictQuad R C) :=
      ⟨(entry p.val.1, entry p.val.2), mem_leftProjection.2
        ⟨_, quad _ _ _ _ (hpair p.val p.property)⟩⟩
    have edge (p : leftProjection R) (z : A) (hz : (p, z) ∈ forkIncidence R) :
        (pair p, entry z) ∈ forkIncidence (restrictQuad R C) := by
      obtain ⟨d, hd⟩ := hz
      exact ⟨entry d, quad _ _ _ _ hd⟩
    let f : bipartiteGraph (forkIncidence R) →g
        bipartiteGraph (forkIncidence (restrictQuad R C)) :=
      { toFun := Sum.map pair entry
        map_rel' := by
          rintro (p | z) (p' | z') h
          · exact h.elim
          · exact edge p z' h
          · exact edge p' z h
          · exact h.elim }
    have entry_eq (b : C) : entry b.val = value (Function.update a i b) := by
      apply Subtype.ext
      exact congrArg (t.eval (Alg w)) (Function.comp_update Subtype.val a i b).symm
    have hp := (hlink (a i).val c.val).map f
    change (bipartiteGraph (forkIncidence (restrictQuad R C))).Reachable
      (.inr (entry (a i).val)) (.inr (entry c.val)) at hp
    simpa only [entry_eq, Function.update_eq_self] using hp
  intro b c
  let mixed (J : Finset (Fin r)) (j : Fin r) : C := if j ∈ J then c else b
  have partialWalk (J : Finset (Fin r)) :
      (bipartiteGraph (forkIncidence (restrictQuad R C))).Reachable
        (.inr (value (fun _ => b))) (.inr (value (mixed J))) := by
    induction J using Finset.induction_on with
    | empty => simp [mixed]
    | @insert i J _ ih =>
      have hupdate : mixed (insert i J) = Function.update (mixed J) i c := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mixed]
        · simp [mixed, hj]
      rw [hupdate]
      exact ih.trans (updateReachable (mixed J) i c)
  have diag (z : C) : value (fun _ => z) = z := Subtype.ext (hw.eval_diagonal t z.val)
  simpa only [mixed, Finset.mem_univ, ite_true, diag] using partialWalk Finset.univ

private def thirdRow (R : Set ((A × A) × (A × A))) (a : A) : Set A :=
  {c | ∃ b d : A, ((a, b), (c, d)) ∈ R}

private theorem exists_ne_mem_thirdRow [Nontrivial A]
    (hswap : ∀ p q, (p, q) ∈ R → (q, p) ∈ R)
    (hlink : ∀ b c : A, (bipartiteGraph (forkIncidence R)).Reachable (.inr b) (.inr c))
    (a : A) : ∃ c ∈ thirdRow R a, c ≠ a := by
  by_contra! h
  let atA : leftProjection R ⊕ A → Prop := Sum.elim (fun p => p.val.1 = a) (· = a)
  have edge (p : leftProjection R) (c : A) (hp : (p, c) ∈ forkIncidence R) :
      p.val.1 = a ↔ c = a := by
    obtain ⟨d, hd⟩ := hp
    constructor
    · intro he
      apply h c
      exact ⟨p.val.2, d, he ▸ hd⟩
    · intro he
      apply h p.val.1
      exact ⟨d, p.val.2, he ▸ hswap _ _ hd⟩
  have preserves {x y : leftProjection R ⊕ A}
      (hxy : (bipartiteGraph (forkIncidence R)).Adj x y) : atA x ↔ atA y := by
    rcases x with p | c <;> rcases y with p' | c'
    · exact hxy.elim
    · exact edge p c' hxy
    · exact (edge p' c hxy).symm
    · exact hxy.elim
  have walk {x y : leftProjection R ⊕ A}
      (p : (bipartiteGraph (forkIncidence R)).Walk x y) : atA x ↔ atA y := by
    induction p with
    | nil => rfl
    | cons hxy _ ih => exact (preserves hxy).trans ih
  obtain ⟨c, hc⟩ := exists_ne a
  obtain ⟨path⟩ := hlink a c
  exact hc ((walk path).mp rfl)

private theorem thirdRow_restriction [Finite A] (hw : IsSpecialWNU w)
    (hR : IsCompatibleRelation ((Alg w).prod (Alg w)) ((Alg w).prod (Alg w)) R)
    (hconst : IsReflexive R) (a : A)
    (ha : IsBinaryAbsorber (Alg w) ({a} : Set A) ∨ IsOneOperationCenter w ({a} : Set A)) :
    IsBinaryAbsorber (Alg w) (thirdRow R a) ∨ IsOneOperationCenter w (thirdRow R a) := by
  let T : Set (Fin 2 → A) := {v | ∃ b d : A, ((v 0, b), (v 1, d)) ∈ R}
  let K : Set (Fin 2) := {0}
  let U : Fin 2 → Set A := fun _ => {a}
  have hT : IsSubuniverse (Algebra.pi (fun _ : Fin 2 => Alg w)) T := by
    intro σ v hv
    change ∀ i, ∃ b d, (((v i) 0, b), ((v i) 1, d)) ∈ R at hv
    choose b d hb using hv
    exact ⟨w b, w d, hR σ (fun i => (((v i) 0, b i), ((v i) 1, d i))) hb⟩
  have honto (c : A) : ∃ v ∈ T, v 1 = c := ⟨fun _ => c, ⟨c, c, mem_const hconst c⟩, rfl⟩
  have hne : (T ∩ K.pi U).Nonempty :=
    ⟨fun _ => a, ⟨a, a, mem_const hconst a⟩, fun _ _ => rfl⟩
  have hproj : (fun v : Fin 2 → A => v 1) '' (T ∩ K.pi U) = thirdRow R a := by
    ext c
    constructor
    · rintro ⟨v, ⟨⟨b, d, hv⟩, hmem⟩, rfl⟩
      have he : v 0 = a := hmem 0 (by simp [K])
      exact ⟨b, d, he ▸ hv⟩
    · rintro ⟨b, d, hc⟩
      refine ⟨![a, c], ⟨⟨b, d, hc⟩, ?_⟩, rfl⟩
      intro i hi
      have : i = 0 := hi
      subst i
      rfl
  rw [← hproj]
  rcases ha with ⟨hclosed, _, t, ht⟩ | hc
  · obtain ⟨hP, hneP, htP⟩ :=
      restrictedProjection_absorbsWith (fun _ : Fin 2 => w) T K U 1 t
        (fun _ => hw.1.2.1) hT honto hne (fun _ _ => hclosed) (fun _ _ => ht)
    exact Or.inl ⟨hP, hneP, t, htP⟩
  · exact Or.inr (restrictedProjection_isCenter (fun _ : Fin 2 => w) T K U 1
      (fun _ => hw) hT honto hne (fun _ _ => hc))

private theorem singleton_fork_impossible
    (hR : IsCompatibleRelation ((Alg w).prod (Alg w)) ((Alg w).prod (Alg w)) R)
    (hconst : IsReflexive R)
    (heq : ∀ p q, (p, q) ∈ R → (p.1 = p.2 ↔ q.1 = q.2))
    (hw : IsIdempotentAlgebra (Alg w)) {a b e f : A} (hba : b ≠ a)
    (hab : ((a, e), (b, f)) ∈ R) (hbaR : ((b, a), (b, a)) ∈ R)
    {r : Nat} {t : Term (oneOperationSignature n) (Fin r)}
    (ht : AbsorbsWith (Alg w) ({a} : Set A) t) : False := by
  classical
  let mixed (J : Finset (Fin r)) (j : Fin r) : A := if j ∈ J then b else a
  have eval_eq (J : Finset (Fin r)) : t.eval (Alg w) (mixed J) = a := by
    induction J using Finset.induction_on with
    | empty => simpa [mixed] using hw.eval_diagonal t a
    | @insert i J hi ih =>
      let q := Function.update (fun j => ((mixed J j, a), (mixed J j, a))) i ((a, e), (b, f))
      have hq (j : Fin r) : q j ∈ R := by
        by_cases hj : j = i
        · subst j
          simpa [q] using hab
        · by_cases hJ : j ∈ J
          · simpa [q, hj, mixed, hJ] using hbaR
          · simpa [q, hj, mixed, hJ] using mem_const hconst a
      have first : (fun j => (q j).1.1) = mixed J := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [q, mixed, hi]
        · simp [q, hj]
      have third : (fun j => (q j).2.1) = mixed (insert i J) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [q, mixed]
        · simp [q, mixed, hj]
      have second : t.eval (Alg w) (fun j => (q j).1.2) = a :=
        ht.2 i _ (fun j hj => by simp [q, hj])
      have fourth : t.eval (Alg w) (fun j => (q j).2.2) = a :=
        ht.2 i _ (fun j hj => by simp [q, hj])
      have hm := eval_quad hR t q hq
      rw [first, second, third, fourth] at hm
      exact (heq _ _ hm).mp ih
  exact hba ((hw.eval_diagonal t b).symm.trans (by simpa [mixed] using eval_eq Finset.univ))

open private specialWNU_of_injective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.ChangeOfDomain

private theorem specialWNU_prod (hw : IsSpecialWNU w) :
    IsSpecialWNU (((Alg w).prod (Alg w)).op ()) := by
  let op (v : Fin n → A × A) := (w (fun j => (v j).1), w (fun j => (v j).2))
  change IsSpecialWNU op
  have left (i : Fin n) (p q : A × A) :
      (fun j => (oneException i p q j).1) = oneException i p.1 q.1 := by
    funext j
    by_cases h : j = i <;> simp [oneException, h]
  have right (i : Fin n) (p q : A × A) :
      (fun j => (oneException i p q j).2) = oneException i p.2 q.2 := by
    funext j
    by_cases h : j = i <;> simp [oneException, h]
  refine ⟨⟨hw.1.1, ⟨hw.1.2.1.1, fun p => Prod.ext (hw.1.2.1.2 p.1) (hw.1.2.1.2 p.2)⟩,
    ?_⟩, ?_⟩
  · intro p q i j
    apply Prod.ext
    · change w (fun k => (oneException i p q k).1) = w (fun k => (oneException j p q k).1)
      rw [left, left, hw.1.2.2]
    · change w (fun k => (oneException i p q k).2) = w (fun k => (oneException j p q k).2)
      rw [right, right, hw.1.2.2]
  · intro i p q
    apply Prod.ext
    · change w (fun j => (oneException i p (op (oneException i p q)) j).1) =
        w (fun j => (oneException i p q j).1)
      rw [left, left]
      change w (oneException i p.1 (w (fun j => (oneException i p q j).1))) =
        w (oneException i p.1 q.1)
      rw [left, hw.2]
    · change w (fun j => (oneException i p (op (oneException i p q)) j).2) =
        w (fun j => (oneException i p q j).2)
      rw [right, right]
      change w (oneException i p.2 (w (fun j => (oneException i p q j).2))) =
        w (oneException i p.2 q.2)
      rw [right, hw.2]

private theorem diagonal_of_no_proper_restriction [Finite A] [Nontrivial A]
    (hw : IsSpecialWNU w)
    (hR : IsCompatibleRelation ((Alg w).prod (Alg w)) ((Alg w).prod (Alg w)) R)
    (hconst : IsReflexive R)
    (heq : ∀ p q, (p, q) ∈ R → (p.1 = p.2 ↔ q.1 = q.2))
    (hlink : ∀ b c : A, (bipartiteGraph (forkIncidence R)).Reachable (.inr b) (.inr c))
    (hba : HasNoProperBinaryAbsorber (Alg w)) (hc : HasNoProperCenter (Alg w) ()) :
    ∃ a b : A, a ≠ b ∧ (a, b) ∈ diagonal R := by
  let P := leftProjection R
  let hP := leftProjection_compatible hR
  let T : Set (A × P) := {q | (q.2, q.1) ∈ forkIncidence R}
  have diagP (a : A) : (a, a) ∈ P := mem_leftProjection.2 ⟨_, mem_const hconst a⟩
  have hT : IsCompatibleRelation (Alg w) hP.algebra T := by
    intro σ q hq
    change ∀ i, ∃ d, ((q i).2.val, ((q i).1, d)) ∈ R at hq
    choose d hd using hq
    exact ⟨w d, hR σ (fun i => ((q i).2.val, ((q i).1, d i))) hd⟩
  have hsub : IsSubdirect T := (isSubdirect_iff T).mpr ⟨
    fun a => ⟨⟨(a, a), diagP a⟩, a, mem_const hconst a⟩,
    fun p => by
      obtain ⟨⟨c, d⟩, h⟩ := mem_leftProjection.1 p.property
      exact ⟨c, d, h⟩⟩
  let swap : bipartiteGraph (forkIncidence R) →g bipartiteGraph T :=
    { toFun := Equiv.sumComm P A
      map_rel' := by
        rintro (p | a) (q | b) h
        · exact h.elim
        · exact h
        · exact h
        · exact h.elim }
  have hTlink : IsLinked T := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    change (bipartiteGraph T).Connected
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨.inl a, ?_⟩
    have onLeft (b : A) : (bipartiteGraph T).Reachable (.inl a) (.inl b) := (hlink a b).map swap
    rintro (b | p)
    · exact onLeft b
    · obtain ⟨b, hb⟩ := ((isSubdirect_iff T).mp hsub).2 p
      exact (onLeft b).trans (show (bipartiteGraph T).Adj (.inl b) (.inr p) from hb).reachable
  have : Nonempty P := Nonempty.map (fun a => ⟨(a, a), diagP a⟩) (inferInstance : Nonempty A)
  have hwP : IsSpecialWNU (hP.algebra.op ()) :=
    specialWNU_of_injective hP.inclusion Subtype.val_injective (specialWNU_prod hw)
  obtain ⟨_, ⟨hU, hUne, ht⟩, _⟩ :=
    linked_fullColumns (w := ()) (fun _ => hw.1.2.1.2) (fun _ => hwP.1.2.1.2) hw hwP
      hba hc hT hsub hTlink
  obtain ⟨a, ha⟩ := exists_diagonal_mem_binary_absorber (fun _ => hw.1.2.1) hP diagP hU hUne ht
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨d, hd⟩ := ha b
  have hbd : b = d := (heq (a, a) (b, d) hd).mp rfl
  exact ⟨a, b, hb.symm, hbd ▸ hd⟩

private theorem diagonal_of_linked_fork_by_card {n : Nat} (k : Nat) :
    ∀ {A : Type u} [Finite A] [Nontrivial A] {w : (Fin n → A) → A}
      {R : Set ((A × A) × (A × A))},
      Nat.card A = k →
      IsSpecialWNU w →
      IsCompatibleRelation ((Alg w).prod (Alg w)) ((Alg w).prod (Alg w)) R →
      IsReflexive R →
      (∀ p q, (p, q) ∈ R → (p.1 = p.2 ↔ q.1 = q.2)) →
      (∀ p q, (p, q) ∈ R → (q, p) ∈ R) →
      (∀ p ∈ leftProjection R, (p, p) ∈ R ∧ (p.swap, p.swap) ∈ R) →
      (∀ b c : A, (bipartiteGraph (forkIncidence R)).Reachable (.inr b) (.inr c)) →
      ∃ a b : A, a ≠ b ∧ (a, b) ∈ diagonal R := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A _ _ w R hcard hw hR hconst heq hswap hpair hlink
    have idempotent : IsIdempotentAlgebra (Alg w) := fun _ => hw.1.2.1
    have absorbs (C : Set A) (hne : C.Nonempty)
        (hC : IsBinaryAbsorber (Alg w) C ∨ IsOneOperationCenter w C) : Absorbs (Alg w) C := by
      rcases hC with ⟨h, hne, t, ht⟩ | hc
      · exact ⟨h, hne, 2, t, ht⟩
      · exact hc.absorbs hne
    by_cases hlarge : ∃ C : Set A, C ≠ Set.univ ∧ C.Nontrivial ∧
          (IsBinaryAbsorber (Alg w) C ∨ IsOneOperationCenter w C)
    · obtain ⟨C, hproper, hnt, hC⟩ := hlarge
      obtain ⟨hCclosed, _, r, t, ht⟩ := absorbs C hnt.nonempty hC
      let wC (v : Fin n → C) : C := hCclosed.algebra.op () v
      have hwC : IsSpecialWNU wC :=
        specialWNU_of_injective hCclosed.inclusion Subtype.val_injective hw
      have hRC : IsCompatibleRelation ((Alg wC).prod (Alg wC)) ((Alg wC).prod (Alg wC))
          (restrictQuad R C) := by
        intro σ q hq
        exact hR σ (fun j =>
          ((((q j).1.1 : A), ((q j).1.2 : A)), (((q j).2.1 : A), ((q j).2.2 : A)))) hq
      have hcRC : IsReflexive (restrictQuad R C) := by
        rintro ⟨a, b⟩ hab
        have h : a = b := hab
        subst b
        exact mem_const hconst a.val
      have heRC (p q : C × C) (hpq : (p, q) ∈ restrictQuad R C) :
          p.1 = p.2 ↔ q.1 = q.2 := by
        simpa only [Subtype.val_inj] using heq (p.1.val, p.2.val) (q.1.val, q.2.val) hpq
      have hsRC (p q : C × C) (hpq : (p, q) ∈ restrictQuad R C) :
          (q, p) ∈ restrictQuad R C :=
        hswap (p.1.val, p.2.val) (q.1.val, q.2.val) hpq
      have hpRC (p : C × C) (hp : p ∈ leftProjection (restrictQuad R C)) :
          (p, p) ∈ restrictQuad R C ∧ (p.swap, p.swap) ∈ restrictQuad R C := by
        obtain ⟨q, hq⟩ := mem_leftProjection.1 hp
        exact hpair (p.1.val, p.2.val) (mem_leftProjection.2 ⟨(q.1.val, q.2.val), hq⟩)
      have hlinkC := right_reachable_restrict hR hconst (fun p hp => (hpair p hp).1)
        hlink idempotent hCclosed ht
      have : Nontrivial C := by
        obtain ⟨x, hx, y, hy, hxy⟩ := hnt
        exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun he => hxy (congrArg Subtype.val he)⟩⟩
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem C).mp hproper
      have hlt : Nat.card C < k := hcard ▸ Finite.card_subtype_lt (p := fun a => a ∈ C) hx
      obtain ⟨a, b, hab, hm⟩ :=
        ih (Nat.card C) hlt rfl hwC hRC hcRC heRC hsRC hpRC hlinkC
      exact ⟨a.val, b.val, fun h => hab (Subtype.ext h), hm⟩
    by_cases hproper : ∃ C : Set A, C ≠ Set.univ ∧ C.Nonempty ∧
          (IsBinaryAbsorber (Alg w) C ∨ IsOneOperationCenter w C)
    · obtain ⟨C, hCproper, ⟨a, ha⟩, hC⟩ := hproper
      have heC : C = {a} := by
        apply Set.eq_singleton_iff_unique_mem.mpr
        exact ⟨ha, fun c hc => by
          by_contra hca
          exact hlarge ⟨C, hCproper, Set.nontrivial_of_exists_ne ha ⟨c, hc, hca⟩, hC⟩⟩
      rw [heC] at hC
      have haRow : a ∈ thirdRow R a := ⟨a, a, mem_const hconst a⟩
      obtain ⟨c, ⟨b, d, hcd⟩, hca⟩ := exists_ne_mem_thirdRow hswap hlink a
      have hcRow : c ∈ thirdRow R a := ⟨b, d, hcd⟩
      have hfull : thirdRow R a = Set.univ := by
        by_contra hne
        exact hlarge ⟨_, hne, Set.nontrivial_of_exists_ne haRow ⟨c, hcRow, hca⟩,
          thirdRow_restriction hw hR hconst a hC⟩
      by_cases hba : b = a
      · subst b
        have he : c = d := (heq (a, a) (c, d) hcd).mp rfl
        exact ⟨a, c, hca.symm, he ▸ hcd⟩
      · have hbRow : b ∈ thirdRow R a := hfull ▸ Set.mem_univ b
        obtain ⟨e, f, hbf⟩ := hbRow
        have hrefl := (hpair (a, b) (mem_leftProjection.2 ⟨(c, d), hcd⟩)).2
        obtain ⟨_, _, r, t, ht⟩ := absorbs {a} ⟨a, rfl⟩ hC
        exact (singleton_fork_impossible hR hconst heq idempotent hba hbf hrefl ht).elim
    have noBinary : HasNoProperBinaryAbsorber (Alg w) :=
      fun C hC => by_contra fun h => hproper ⟨C, h, hC.2.1, Or.inl hC⟩
    have noCenter : HasNoProperCenter (Alg w) () :=
      fun C hC hne => by_contra fun h => hproper ⟨C, h, hne, Or.inr hC⟩
    exact diagonal_of_no_proper_restriction hw hR hconst heq hlink noBinary noCenter

/-- Right-side connectivity of the first-three-coordinate incidence graph forces
a tuple with two distinct diagonal pairs. -/
theorem exists_ne_mem_diagonal_of_linked_fork :
    DiagonalWitnessFromLinkedForkSpec.exists_ne_mem_diagonal_of_linked_fork := by
  intro A _ _ n w R hw
  exact diagonal_of_linked_fork_by_card (Nat.card A) rfl hw

end TopicsUA.CSP.Bridges
