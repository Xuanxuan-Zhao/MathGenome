import Mathlib.GroupTheory.Perm.Cycle.Type
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicPrefixLinked
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicEndpointRelations
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MinimalAbsorberRectangles

/-! Linked prefix extensions in the cyclic term argument. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B} {p n : ℕ} {R : Set (Fin p → A)}

open Fin.NatCast in
private theorem card_dvd_of_cyclicObstruction [Finite A] (hR : IsCyclicObstruction M R) :
    p ∣ Nat.card R := by
  classical
  let := Fintype.ofFinite R
  let : NeZero p := ⟨hR.prime.ne_zero⟩
  let : Fact p.Prime := ⟨hR.prime⟩
  let f : Function.End R := fun a => ⟨a.val ∘ finRotate p, hR.rotate_mem a.property⟩
  have hpow (k : ℕ) (a : R) (i : Fin p) :
      ((f ^ k) a).val i = a.val (i + (Nat.cast k : Fin p)) := by
    induction k generalizing i with
    | zero =>
      change a.val i = a.val (i + Nat.cast 0)
      simp
    | succ k ih =>
      rw [pow_succ']
      change ((f ^ k) a).val (finRotate p i) = _
      rw [ih (finRotate p i), finRotate_apply, Nat.cast_succ]
      ac_rfl
  have horder : f ^ p ^ 1 = 1 := by
    rw [pow_one]
    funext a
    apply Subtype.ext
    funext i
    rw [hpow]
    change a.val (i + Nat.cast p) = a.val i
    simp
  have hempty : IsEmpty f.fixedPoints := by
    constructor
    intro ⟨a, ha⟩
    have hfix : f a = a := ha
    have hk (k : ℕ) : (f ^ k) a = a := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ']
        change f ((f ^ k) a) = a
        rw [ih, hfix]
    apply hR.no_constant (a.val 0)
    convert a.property using 1
    funext i
    have heq := congrArg (fun b : R => b.val 0) (hk i.val)
    rw [hpow] at heq
    simpa using heq.symm
  have hcard := Equiv.Perm.card_fixedPoints_modEq horder
  rw [Fintype.card_eq_zero (α := f.fixedPoints), ← Nat.card_eq_fintype_card] at hcard
  exact Nat.modEq_zero_iff_dvd.mp hcard

private theorem prefix_injective_of_unique_extension [Finite A]
    (hR : IsCyclicObstruction M R) (h : n + 1 ≤ p)
    (hunique : ∀ (x : cyclicPrefix R (Nat.le_trans (Nat.le_succ n) h)) (b c : A),
      (x, b) ∈ cyclicPrefixExtension R h → (x, c) ∈ cyclicPrefixExtension R h → b = c) :
    Function.Injective (fun a : R => fun i : Fin n => a.val (Fin.castLE (by omega) i)) := by
  let : NeZero p := ⟨hR.prime.ne_zero⟩
  intro a b hab
  -- Recover the entry at k from the preceding n entries of its consecutive block.
  have heq (k : ℕ) (hk : k < p) : a.val ⟨k, hk⟩ = b.val ⟨k, hk⟩ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hkn : k < n
      · exact congrFun hab ⟨k, hkn⟩
      let start : Fin p := ⟨k - n, by omega⟩
      let x := cyclicBlock start h a.val
      let y := cyclicBlock start h b.val
      have hx : x ∈ cyclicPrefix R h :=
        cyclicBlock_image_eq_prefix hR.rotate_mem h start ▸ ⟨a.val, a.property, rfl⟩
      have hy : y ∈ cyclicPrefix R h :=
        cyclicBlock_image_eq_prefix hR.rotate_mem h start ▸ ⟨b.val, b.property, rfl⟩
      have hindex (i : Fin (n + 1)) :
          finCycle start (Fin.castLE h i) = ⟨k - n + i.val, by omega⟩ := by
        apply Fin.ext
        change (i.val + (k - n)) % p = k - n + i.val
        rw [Nat.mod_eq_of_lt (by omega)]
        exact Nat.add_comm _ _
      obtain ⟨c, hc, hxc⟩ := hx
      let z : cyclicPrefix R (Nat.le_trans (Nat.le_succ n) h) :=
        ⟨Fin.init x, c, hc, fun i => hxc i.castSucc⟩
      have hyz (i : Fin n) : y i.castSucc = z.val i := by
        change b.val (finCycle start (Fin.castLE h i.castSucc)) =
          a.val (finCycle start (Fin.castLE h i.castSucc))
        rw [hindex]
        exact (ih _ (by simp only [Fin.val_castSucc]; omega) _).symm
      have hlast := hunique z (x (Fin.last n)) (y (Fin.last n))
        ⟨x, ⟨c, hc, hxc⟩, fun _ => rfl, rfl⟩ ⟨y, hy, hyz, rfl⟩
      change a.val (finCycle start (Fin.castLE h (Fin.last n))) =
        b.val (finCycle start (Fin.castLE h (Fin.last n))) at hlast
      rw [hindex] at hlast
      have hlastIndex : (⟨k - n + (Fin.last n).val, by omega⟩ : Fin p) = ⟨k, hk⟩ :=
        Fin.ext (by change k - n + n = k; omega)
      rwa [hlastIndex] at hlast
  exact Subtype.ext (funext fun i => heq i.val i.isLt)

private theorem prefix_fork_of_full_prefix [Finite A] (hR : IsCyclicObstruction M R)
    (h : n + 1 ≤ p)
    (hfull : ∀ a : Fin n → A, a ∈ cyclicPrefix R (Nat.le_trans (Nat.le_succ n) h)) :
    ∃ x b c, b ≠ c ∧ (x, b) ∈ cyclicPrefixExtension R h ∧
      (x, c) ∈ cyclicPrefixExtension R h := by
  classical
  by_contra hfork
  push Not at hfork
  let f (a : R) (i : Fin n) := a.val (Fin.castLE (by omega : n ≤ p) i)
  have hf : Function.Bijective f := by
    refine ⟨prefix_injective_of_unique_extension hR h (fun x b c hb hc => ?_), ?_⟩
    · by_contra hne
      exact hfork x b c hne hb hc
    · intro a
      obtain ⟨b, hb, hab⟩ := hfull a
      exact ⟨⟨b, hb⟩, (funext hab).symm⟩
  have heq := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_fun, Nat.card_fin] at heq
  have hdiv := hR.prime.dvd_of_dvd_pow (heq ▸ card_dvd_of_cyclicObstruction hR)
  have := hR.nonempty_carrier
  exact (Nat.not_dvd_of_pos_of_lt Nat.card_pos hR.card_lt) hdiv

private theorem minimalAbsorber_restrict_to_absorber {U C : Set A}
    (hU : Absorbs M U) (hC : IsMinimalAbsorber M C) (hCU : C ⊆ U) :
    IsMinimalAbsorber hU.1.algebra (Subtype.val ⁻¹' C : Set U) := by
  obtain ⟨c, hc⟩ := hC.1.2.1
  refine ⟨hC.1.restrict hU.1 ⟨⟨c, hCU hc⟩, hc⟩, ?_⟩
  intro D hDsub hD a ha
  have hsub : (Subtype.val '' D : Set A) ⊆ C := by
    rintro _ ⟨b, hb, rfl⟩
    exact hDsub hb
  obtain ⟨b, hb, hba⟩ := hC.2 _ hsub (hU.trans hU.1 hD) ha
  exact Subtype.ext hba ▸ hb

private theorem walk_end_eq_of_adj {V L : Type*} {G : SimpleGraph V} {good : V → Prop}
    {label : V → L} {a b : V} (w : G.Walk a b) (hw : ∀ v ∈ w.support, good v)
    (hstep : ∀ ⦃x y⦄, G.Adj x y → good x → good y → label x = label y) :
    label a = label b := by
  induction w with
  | nil => rfl
  | cons hxy w ih =>
    have htail : ∀ v ∈ w.support, good v :=
      fun v hv => hw v (SimpleGraph.Walk.support_subset_support_cons w hxy hv)
    exact (hstep hxy (hw _ (by simp)) (htail _ (by simp))).trans (ih htail)

private theorem prefix_fork_of_restricted_endpoints [Finite A] (hR : IsCyclicObstruction M R)
    (h : n + 1 ≤ p) {I W V : Set A}
    (hV : IsMinimalAbsorber M V) (hdisj : Disjoint I V)
    (hrect : CyclicPrefixRectangleInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h))
    (hI : IsMinimalAbsorber M I) (hW : IsMinimalAbsorber M W)
    {w u v : A} (hw : w ∈ W) (hu : u ∈ I) (hv : v ∈ V)
    (hwu : (w, u) ∈ cyclicRestrictedEndpointPairs R h I)
    (hwv : (w, v) ∈ cyclicRestrictedEndpointPairs R h I) :
    ∃ x b c, b ≠ c ∧ (x, b) ∈ cyclicPrefixExtension R h ∧
      (x, c) ∈ cyclicPrefixExtension R h := by
  obtain ⟨a, ha, ha0, halast, hain⟩ := hwu
  obtain ⟨b, hb, hb0, hblast, hbin⟩ := hwv
  let C (i : Fin n) := if i.val = 0 then W else I
  let L : Set (cyclicPrefix R (Nat.le_trans (Nat.le_succ n) h)) :=
    {x | ∀ i, x.val i ∈ C i}
  have hfactor (i : Fin n) : IsMinimalAbsorber M (C i) := by
    by_cases hi : i.val = 0 <;> simp [C, hi, hI, hW]
  have hin (c : Fin (n + 1) → A) (hc0 : c 0 = w)
      (hc : ∀ i : Fin (n + 1), 0 < i.val → i.val < n → c i ∈ I)
      (i : Fin n) : Fin.init c i ∈ C i := by
    by_cases hi : i.val = 0
    · have hi0 : i.castSucc = (0 : Fin (n + 1)) := Fin.ext (by simpa using hi)
      simpa only [C, ite_eq_left hi, Fin.init, hi0, hc0] using hw
    · simpa only [C, ite_eq_right hi, Fin.init] using hc i.castSucc (Nat.pos_of_ne_zero hi) i.isLt
  obtain ⟨d, hd, had⟩ := ha
  obtain ⟨e, he, hbe⟩ := hb
  let x : cyclicPrefix R (Nat.le_trans (Nat.le_succ n) h) :=
    ⟨Fin.init a, d, hd, fun i => had i.castSucc⟩
  let y : cyclicPrefix R (Nat.le_trans (Nat.le_succ n) h) :=
    ⟨Fin.init b, e, he, fun i => hbe i.castSucc⟩
  have hx : x ∈ L := hin a ha0 hain
  have hy : y ∈ L := hin b hb0 hbin
  have hL : IsMinimalAbsorber (cyclicPrefixAlgebra hR.subuniverse
      (Nat.le_trans (Nat.le_succ n) h)) L :=
    (hrect C hfactor ⟨x.val, x.property, hx⟩).2
  have hxedge : (x, u) ∈ cyclicPrefixExtension R h := ⟨a, ⟨d, hd, had⟩, fun _ => rfl, halast⟩
  have hyedge : (y, v) ∈ cyclicPrefixExtension R h := ⟨b, ⟨e, he, hbe⟩, fun _ => rfl, hblast⟩
  have hsub := isSubdirect_restrict_minimalAbsorbers
    (cyclicPrefixExtension_compatible hR.subuniverse h) (hR.prefixExtension_subdirect h)
    hL hV ⟨(y, v), hyedge, hy, hv⟩
  obtain ⟨v', hv'⟩ := (isSubdirect_iff _).mp hsub |>.1 ⟨x, hx⟩
  exact ⟨x, u, v'.val, fun heq => Set.disjoint_left.mp hdisj hu (heq ▸ v'.property),
    hxedge, hv'⟩


open private idempotent_subuniverse commonTaylor_subuniverses
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MinimalAbsorberRectangles

private theorem prefix_fork_of_proper_absorber [Finite A] [Nonempty A]
    (hR : IsCyclicObstruction M R) (hsimple : M.IsSimple) (ht : HasCommonTaylorTerm M M)
    (hn : 0 < n) (h : n + 1 ≤ p) {I : Set A} (hI : IsMinimalAbsorber M I)
    (hproper : I ≠ Set.univ)
    (hfull : ∀ a : Fin n → A, (∀ i, a i ∈ I) → a ∈ cyclicPrefix R (by omega : n ≤ p))
    (hrect : CyclicPrefixRectangleInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h)) :
    ∃ x b c, b ≠ c ∧ (x, b) ∈ cyclicPrefixExtension R h ∧
      (x, c) ∈ cyclicPrefixExtension R h := by
  classical
  let Q := cyclicRestrictedEndpointPairs R h I
  let L : Set A := Prod.fst '' Q
  let D : Set A := Prod.snd '' Q
  let T : Set (L × D) := relationOnProjections Q
  obtain ⟨_, hlink, hL, hD, _, hID⟩ := hR.restrictedEndpointProperties hsimple hn h hI hfull
    (cyclicEndpointPairs_compatible hR.subuniverse h)
  obtain ⟨J, _, hJ, _, hJI, _, ⟨⟨x, y⟩, hxy, _, hy⟩, _⟩ :=
    hR.restrictedEndpointEdges hn h hI hproper hfull
  have hyD : y ∈ D := ⟨(x, y), hxy, rfl⟩
  have hJD : J ⊆ D := hJ.subset_of_inter_nonempty hD ⟨y, hy, hyD⟩
  obtain ⟨z, hz⟩ := hI.1.2.1
  have hzD := hID hz
  have hcompatible : IsCompatibleRelation hL.1.algebra hD.1.algebra T := by
    intro σ a ha
    exact cyclicRestrictedEndpointPairs_compatible hR.subuniverse hI.1.1 h σ
      (fun i => ((a i).1.val, (a i).2.val)) ha
  have hsub : IsSubdirect T := by
    refine (isSubdirect_iff T).2 ⟨?_, ?_⟩
    · rintro ⟨a, ⟨⟨a', b⟩, hab, rfl⟩⟩
      exact ⟨⟨b, (a', b), hab, rfl⟩, hab⟩
    · rintro ⟨b, ⟨⟨a, b'⟩, hab, rfl⟩⟩
      exact ⟨⟨a, (a, b'), hab, rfl⟩, hab⟩
  let good : L ⊕ D → Prop :=
    Sum.elim (fun a => ∃ U, IsMinimalAbsorber hL.1.algebra U ∧ a ∈ U)
      (fun b => ∃ V, IsMinimalAbsorber hD.1.algebra V ∧ b ∈ V)
  -- Label right vertices by membership in I and left vertices by adjacency to I.
  let label : L ⊕ D → Prop :=
    Sum.elim (fun a => ∃ b ∈ I, (a.val, b) ∈ Q) (fun b => b.val ∈ I)
  let zD : D := ⟨z, hzD⟩
  let yD : D := ⟨y, hyD⟩
  obtain ⟨walk, hwalk⟩ := exists_walk_through_minimalAbsorbers hcompatible
    (idempotent_subuniverse hR.idempotent hL.1) (idempotent_subuniverse hR.idempotent hD.1)
    (commonTaylor_subuniverses ht hL.1 hD.1) hsub hlink (.inr zD) (.inr yD)
    (show good (.inr zD) from ⟨_, minimalAbsorber_restrict_to_absorber hD hI hID, hz⟩)
    (show good (.inr yD) from ⟨_, minimalAbsorber_restrict_to_absorber hD hJ hJD, hy⟩)
  -- Without a prefix fork, the label is constant along this walk.
  by_contra hnofork
  have hstep (a : L) (b : D) (hab : (a.val, b.val) ∈ Q)
      (ha : good (.inl a)) (hb : good (.inr b)) : label (.inl a) = label (.inr b) := by
    apply propext
    constructor
    · rintro ⟨u, hu, hau⟩
      change b.val ∈ I
      by_contra hbI
      obtain ⟨W, hW, haW⟩ := ha
      obtain ⟨V, hV, hbV⟩ := hb
      have hW' := hW.of_absorber hL.1 hL
      have hV' := hV.of_absorber hD.1 hD
      have hbV' : b.val ∈ Subtype.val '' V := ⟨b, hbV, rfl⟩
      have hd : Disjoint I (Subtype.val '' V) := (hI.disjoint_or_eq hV').resolve_right
        (fun heq => hbI (heq ▸ hbV'))
      exact hnofork (prefix_fork_of_restricted_endpoints hR h hV' hd hrect hI hW'
        ⟨a, haW, rfl⟩ hu hbV' hau hab)
    · intro hbI
      exact ⟨b.val, hbI, hab⟩
  have heq := walk_end_eq_of_adj (label := label) walk hwalk (by
    intro a b hab ha hb
    cases a <;> cases b
    · exact False.elim hab
    · exact hstep _ _ hab ha hb
    · exact (hstep _ _ hab hb ha).symm
    · exact False.elim hab)
  have hyI : y ∈ I := Eq.mp heq hz
  have hd := (hJ.disjoint_or_eq hI).resolve_right hJI
  exact Set.disjoint_left.mp hd hy hyI

/-- The split of the next prefix into the old prefix and last coordinate is linked. -/
theorem IsCyclicObstruction.prefixExtension_linked {S : Signature.{s}} {A : Type u}
    [Finite A] [Nonempty A] {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)}
    {I : Set A} (hR : IsCyclicObstruction M R) (hsimple : M.IsSimple)
    (ht : HasCommonTaylorTerm M M) (hn : 0 < n) (h : n + 1 ≤ p)
    (hI : IsMinimalAbsorber M I)
    (hdiag : IsCyclicPrefixRectangle hR.subuniverse (Nat.le_trans (Nat.le_succ n) h) (fun _ => I))
    (hrect : CyclicPrefixRectangleInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h)) :
    IsLinked (cyclicPrefixExtension R h) := by
  apply isLinked_of_fork (cyclicPrefixExtension_compatible hR.subuniverse h)
    (hR.prefixExtension_subdirect h) hsimple
  by_cases hIuniv : I = Set.univ
  · exact prefix_fork_of_full_prefix hR h (fun a => hdiag.1 a (fun _ => by simp [hIuniv]))
  · exact prefix_fork_of_proper_absorber hR hsimple ht hn h hI hIuniv hdiag.1 hrect

private theorem minimalAbsorber_preimage_of_bijective {U : Set B}
    (hU : IsMinimalAbsorber N U) (f : Hom M N) (hf : Function.Bijective f) :
    IsMinimalAbsorber M (f ⁻¹' U) := by
  have hne : (f ⁻¹' U).Nonempty := by
    obtain ⟨b, hb⟩ := hU.1.2.1
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨a, hb⟩
  refine ⟨hU.1.comap f hne, ?_⟩
  intro V hVsub hV a ha
  have hsub : f '' V ⊆ U := by
    rintro _ ⟨b, hb, rfl⟩
    exact hVsub hb
  obtain ⟨b, hb, hba⟩ := hU.2 _ hsub (hV.map f hf.2) ha
  exact hf.1 hba ▸ hb

private theorem cyclicPrefix_idempotent
    (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R) (h : n ≤ p)
    (hM : IsIdempotentAlgebra M) : IsIdempotentAlgebra (cyclicPrefixAlgebra hR h) :=
  idempotent_subuniverse
    (fun σ => ⟨(hM σ).1, fun a => funext fun i => (hM σ).2 (a i)⟩)
    (cyclicPrefix_isSubuniverse hR h)

private theorem cyclicPrefix_commonTaylor
    (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R) (h : n ≤ p)
    (ht : HasCommonTaylorTerm M M) : HasCommonTaylorTerm (cyclicPrefixAlgebra hR h) M := by
  obtain ⟨m, t, hid, hid', ht⟩ := ht
  let embed := cyclicPrefix_isSubuniverse hR h
  refine ⟨m, t, ⟨hid.1, satisfiesIdentity_subuniverse embed
    (Algebra.satisfiesIdentity_pi _ (fun _ => hid.2))⟩, hid', ?_⟩
  intro i
  obtain ⟨l, r, hne, hlr, hlr'⟩ := ht i
  exact ⟨l, r, hne, satisfiesIdentity_subuniverse embed
    (Algebra.satisfiesIdentity_pi _ (fun _ => hlr)), hlr'⟩

/-- Every minimal-absorber rectangle meeting the next prefix is a minimal absorber there. -/
theorem IsCyclicObstruction.nextPrefix_rectangleInvariant {S : Signature.{s}} {A : Type u}
    [Finite A] {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)}
    (hR : IsCyclicObstruction M R) (ht : HasCommonTaylorTerm M M) (h : n + 1 ≤ p)
    (hrect : CyclicPrefixRectangleInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h))
    (hlink : IsLinked (cyclicPrefixExtension R h)) :
    CyclicPrefixRectangleInvariant hR.subuniverse h := by
  intro I hI
  rintro ⟨a, ha, haI⟩
  let hn := Nat.le_trans (Nat.le_succ n) h
  let C : Set (cyclicPrefix R hn) := {x | ∀ i, x.val i ∈ I i.castSucc}
  let D : Set A := I (Fin.last n)
  let T := cyclicPrefixExtension R h
  let hT := cyclicPrefixExtension_compatible hR.subuniverse h
  have hinit {b : Fin (n + 1) → A} (hb : b ∈ cyclicPrefix R h) :
      Fin.init b ∈ cyclicPrefix R hn := by
    obtain ⟨c, hc, hbc⟩ := hb
    exact ⟨c, hc, fun i => hbc i.castSucc⟩
  have hC := hrect (fun i => I i.castSucc) (fun i => hI i.castSucc)
    ⟨Fin.init a, hinit ha, fun i => haI i.castSucc⟩
  let a' : cyclicPrefix R hn := ⟨Fin.init a, hinit ha⟩
  have hmeet : (T ∩ (C ×ˢ D)).Nonempty :=
    ⟨(a', a (Fin.last n)), ⟨a, ha, fun _ => rfl, rfl⟩,
      fun i => haI i.castSucc, haI (Fin.last n)⟩
  obtain ⟨hfill, hmin⟩ := minimalAbsorber_rectangle hT
    (cyclicPrefix_idempotent hR.subuniverse hn hR.idempotent) hR.idempotent
    (cyclicPrefix_commonTaylor hR.subuniverse hn ht) (hR.prefixExtension_subdirect h)
    hlink hC.2 (hI (Fin.last n)) hmeet
  refine ⟨?_, ?_⟩
  · intro b hb
    let b' : cyclicPrefix R hn :=
      ⟨Fin.init b, hC.1 (Fin.init b) (fun i => hb i.castSucc)⟩
    have hbT := (cyclicPrefixExtension_mem_iff R h (b', b (Fin.last n))).mp
      (hfill ⟨fun i => hb i.castSucc, hb (Fin.last n)⟩)
    exact Fin.snoc_init_self b ▸ hbT
  · let f : Hom (cyclicPrefixAlgebra hR.subuniverse h) hT.algebra :=
      { toFun := fun b => ⟨(⟨Fin.init b.val, hinit b.property⟩, b.val (Fin.last n)),
          b.val, b.property, fun _ => rfl, rfl⟩
        map_op' := fun _ _ => rfl }
    have hf : Function.Bijective f := by
      constructor
      · intro b c hbc
        have hi : Fin.init b.val = Fin.init c.val :=
          congrArg (fun x : T => x.val.1.val) hbc
        have hl : b.val (Fin.last n) = c.val (Fin.last n) :=
          congrArg (fun x : T => x.val.2) hbc
        apply Subtype.ext
        exact funext fun i => Fin.lastCases hl (congrFun hi) i
      · intro b
        let c : cyclicPrefix R h :=
          ⟨Fin.snoc b.val.1.val b.val.2, (cyclicPrefixExtension_mem_iff R h b.val).mp b.property⟩
        refine ⟨c, Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩
        · change Fin.init c.val = b.val.1.val
          exact @Fin.init_snoc n (fun _ => A) b.val.2 b.val.1.val
        · change c.val (Fin.last n) = b.val.2
          exact @Fin.snoc_last n (fun _ => A) b.val.2 b.val.1.val
    have heq : f ⁻¹' {b : T | b.val ∈ C ×ˢ D} =
        {b : cyclicPrefix R h | ∀ i, b.val i ∈ I i} := by
      ext b
      change ((∀ i : Fin n, b.val i.castSucc ∈ I i.castSucc) ∧
        b.val (Fin.last n) ∈ I (Fin.last n)) ↔ _
      exact ⟨fun hb i => Fin.lastCases hb.2 hb.1 i, fun hb => ⟨fun i => hb i.castSucc, hb _⟩⟩
    rw [← heq]
    exact minimalAbsorber_preimage_of_bijective hmin f hf

end TopicsUA.CSP
