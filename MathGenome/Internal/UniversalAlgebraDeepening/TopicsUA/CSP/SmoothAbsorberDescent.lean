import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SmoothAbsorberDescent
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AbsorberRules
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BalancedFences
import Mathlib.Data.Fintype.Pigeonhole
import Batteries.Tactic.OpenPrivate

/-! Smooth pruning and the proper-absorber case of the compatible digraph loop proof. -/

namespace TopicsUA.CSP.SmoothAbsorberDescent

open UniversalAlgebra SmoothWalks

universe s u v

abbrev induced {A : Type u} := @Spec.induced A
abbrev within {A : Type u} := @Spec.within A
abbrev pruneStep {A : Type u} := @Spec.pruneStep A
abbrev pruneStage {A : Type u} := @Spec.pruneStage A
abbrev smoothCore {A : Type u} := @Spec.smoothCore A

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}
variable {E : A → A → Prop} {U : Set A}

private theorem mem_smoothCore {a : A} :
    a ∈ smoothCore E U ↔ ∀ n, a ∈ pruneStage E U n :=
  Set.mem_iInter

theorem core_subset (E : A → A → Prop) (U : Set A) : smoothCore E U ⊆ U :=
  fun _ ha => (mem_smoothCore.mp ha) 0

private theorem descending_step_eq [Finite A] {X : ℕ → Set A} (hX : Antitone X) :
    ∃ n, X (n + 1) = X n := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite X
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, le_antisymm (hX (Nat.le_succ _)) (heq ▸ hX h)⟩
  · exact ⟨j, le_antisymm (hX (Nat.le_succ _)) (heq.symm ▸ hX h)⟩

private theorem stages_antitone (E : A → A → Prop) (U : Set A) :
    Antitone (pruneStage E U) :=
  antitone_nat_of_succ_le fun _ _ ha => ha.1

theorem coreStabilizes [Finite A] (E : A → A → Prop) (U : Set A) :
    ∃ n, smoothCore E U = pruneStage E U n ∧
      pruneStage E U (n + 1) = pruneStage E U n := by
  have hX := stages_antitone E U
  obtain ⟨n, hn⟩ := descending_step_eq hX
  refine ⟨n, le_antisymm (fun _ ha => (mem_smoothCore.mp ha) n) ?_, hn⟩
  have hstable (k : ℕ) : pruneStage E U (n + k) = pruneStage E U n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change pruneStep E (pruneStage E U (n + k)) = pruneStage E U n
      rw [ih]
      exact hn
  intro a ha
  apply mem_smoothCore.mpr
  intro k
  rcases le_total k n with h | h
  · exact hX h ha
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hstable]
    exact ha

theorem coreSmooth [Finite A] (E : A → A → Prop) (U : Set A) :
    smoothCore E U ⊆ U ∧ smooth (induced E (smoothCore E U)) := by
  refine ⟨core_subset E U, ?_⟩
  obtain ⟨n, hcore, hstable⟩ := coreStabilizes E U
  have hfixed : pruneStep E (smoothCore E U) = smoothCore E U := by
    rw [hcore]
    exact hstable
  intro a
  have ha : (a : A) ∈ pruneStep E (smoothCore E U) := hfixed.symm ▸ a.property
  obtain ⟨_, ⟨b, hb, hba⟩, c, hc, hac⟩ := ha
  exact ⟨⟨⟨b, hb⟩, hba⟩, ⟨⟨c, hc⟩, hac⟩⟩

private abbrev edges (E : A → A → Prop) : Set (A × A) := {p | E p.1 p.2}

/-- Restricting the carrier to a subuniverse preserves compatibility of the induced graph. -/
theorem inducedCompatible (hE : IsCompatibleRelation M M {p | E p.1 p.2})
    (hU : IsSubuniverse M U) :
    IsCompatibleRelation hU.algebra hU.algebra {p | induced E U p.1 p.2} :=
  fun σ a ha => hE σ (fun i => ((a i).1.val, (a i).2.val)) ha

private theorem pruneStep_eq_inter (E : A → A → Prop) (U : Set A) :
    pruneStep E U = U ∩ (rightNeighbors (edges E) U ∩ leftNeighbors (edges E) U) :=
  rfl

theorem stageSubuniverse (hE : IsCompatibleRelation M M (edges E))
    (hU : IsSubuniverse M U) (n : ℕ) : IsSubuniverse M (pruneStage E U n) := by
  induction n with
  | zero => exact hU
  | succ n ih =>
    change IsSubuniverse M (pruneStep E (pruneStage E U n))
    rw [pruneStep_eq_inter]
    have hp := isSubuniverse_rightNeighbors hE ih
    have hs := isSubuniverse_leftNeighbors hE ih
    exact fun σ a ha => ⟨ih σ a (fun i => (ha i).1),
      hp σ a (fun i => (ha i).2.1), hs σ a (fun i => (ha i).2.2)⟩

theorem coreSubuniverse (hE : IsCompatibleRelation M M (edges E))
    (hU : IsSubuniverse M U) : IsSubuniverse M (smoothCore E U) :=
  IsSubuniverse.iInter _ (stageSubuniverse hE hU)

private theorem subdirect_of_smooth (hE : smooth E) : IsSubdirect (edges E) :=
  (isSubdirect_iff _).2 ⟨fun a => (hE a).2, fun a => (hE a).1⟩

theorem stageAbsorbs (hE : IsCompatibleRelation M M (edges E)) (hs : smooth E)
    (hU : Absorbs M U) (n : ℕ) (hne : (pruneStage E U n).Nonempty) :
    Absorbs M (pruneStage E U n) := by
  induction n with
  | zero => exact hU
  | succ n ih =>
    obtain ⟨a, ha⟩ := hne
    have hOld := ih ⟨a, ha.1⟩
    have hsub := subdirect_of_smooth hs
    have hp := hOld.rightNeighbors hE hsub
    have hn := hOld.leftNeighbors hE hsub
    change Absorbs M (pruneStep E (pruneStage E U n))
    rw [pruneStep_eq_inter]
    exact hOld.inter (hp.inter hn ⟨a, ha.2⟩) ⟨a, ha⟩

theorem coreAbsorbs {S : Signature.{s}} {A : Type u} [Finite A] {M : Algebra S A}
    {E : A → A → Prop} {U : Set A}
    (hE : IsCompatibleRelation M M (edges E)) (hs : smooth E)
    (hU : Absorbs M U) (hne : (smoothCore E U).Nonempty) :
    Absorbs M (smoothCore E U) := by
  obtain ⟨n, h, _⟩ := coreStabilizes E U
  rw [h] at hne ⊢
  exact stageAbsorbs hE hs hU n hne

private theorem prune_forward {n : ℕ} {a b : A}
    (ha : a ∈ pruneStep E U) (hb : b ∈ pruneStep E U)
    (hwalk : wordWalk (within E U) (List.replicate n .forward) a b) :
    wordWalk (within E (pruneStep E U)) (List.replicate n .forward) a b := by
  induction n generalizing a with
  | zero => exact hwalk
  | succ n ih =>
    obtain ⟨c, ⟨hac, hUa, hUc⟩, hcb⟩ := hwalk
    have hc : c ∈ pruneStep E U := by
      cases n with
      | zero =>
        change c = b at hcb
        exact hcb ▸ hb
      | succ n =>
        obtain ⟨d, ⟨hcd, _, hUd⟩, _⟩ := hcb
        exact ⟨hUc, ⟨a, hUa, hac⟩, d, hUd, hcd⟩
    exact ⟨c, ⟨hac, ha, hc⟩, ih hc hcb⟩

theorem coreRetainsWalk {A : Type u} [Finite A] {E : A → A → Prop} {U : Set A}
    {n : ℕ} {a b : A}
    (ha : a ∈ smoothCore E U) (hb : b ∈ smoothCore E U)
    (hwalk : wordWalk (within E U) (List.replicate n .forward) a b) :
    wordWalk (within E (smoothCore E U)) (List.replicate n .forward) a b := by
  have hstage (k : ℕ) : wordWalk (within E (pruneStage E U k)) (List.replicate n .forward) a b := by
    induction k with
    | zero => exact hwalk
    | succ k ih =>
      exact prune_forward (mem_smoothCore.mp ha (k + 1)) (mem_smoothCore.mp hb (k + 1)) ih
  obtain ⟨k, h, _⟩ := coreStabilizes E U
  rw [h]
  exact hstage k

private theorem prune_cycle {n : ℕ} {a : A}
    (hwalk : wordWalk (within E U) (List.replicate (n + 1) .forward) a a) :
    a ∈ pruneStep E U ∧ wordWalk (within E (pruneStep E U))
      (List.replicate (n + 1) .forward) a a := by
  have hfirst := hwalk
  obtain ⟨b, ⟨hab, ha, hb⟩, _⟩ := hfirst
  have hlast : wordWalk (within E U) (List.replicate n .forward ++ [.forward]) a a := by
    rw [← List.replicate_one (a := Orientation.forward), ← List.replicate_add]
    exact hwalk
  obtain ⟨c, _, d, ⟨hcd, hc, _⟩, hda⟩ := (wordWalk_append _ _).mp hlast
  change d = a at hda
  subst d
  have hs : a ∈ pruneStep E U := ⟨ha, ⟨c, hc, hcd⟩, b, hb, hab⟩
  exact ⟨hs, prune_forward hs hs hwalk⟩

theorem coreRetainsCycle {A : Type u} [Finite A] {E : A → A → Prop} {U : Set A}
    {n : ℕ} {a : A} (hn : 0 < n)
    (hwalk : wordWalk (within E U) (List.replicate n .forward) a a) :
    a ∈ smoothCore E U ∧ wordWalk (within E (smoothCore E U)) (List.replicate n .forward) a a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hstage (k : ℕ) : wordWalk (within E (pruneStage E U k))
      (List.replicate (n + 1) .forward) a a := by
    induction k with
    | zero => exact hwalk
    | succ k ih => exact (prune_cycle ih).2
  have ha : a ∈ smoothCore E U := mem_smoothCore.mpr fun k => (prune_cycle (hstage k)).1.1
  exact ⟨ha, coreRetainsWalk ha ha hwalk⟩

/-- Every smooth induced subgraph in the starting domain survives pruning. -/
theorem subset_core_of_smooth {V : Set A} (hVU : V ⊆ U) (hV : smooth (induced E V)) :
    V ⊆ smoothCore E U := by
  have hstage (n : ℕ) : V ⊆ pruneStage E U n := by
    induction n with
    | zero => exact hVU
    | succ n ih =>
      intro a ha
      obtain ⟨⟨b, hba⟩, c, hac⟩ := hV ⟨a, ha⟩
      exact ⟨ih ha, ⟨b, ih b.property, hba⟩, c, ih c.property, hac⟩
  exact fun _ ha => mem_smoothCore.mpr fun n => hstage n ha

/-- Successor images inside the starting set stay nonempty and stabilize on a smooth set. -/
private theorem core_nonempty_of_successors [Finite A] (hne : U.Nonempty)
    (hs : ∀ a ∈ U, ∃ b ∈ U, E a b) : (smoothCore E U).Nonempty := by
  let step (V : Set A) := U ∩ rightNeighbors (edges E) V
  let T (n : ℕ) := step^[n] U
  have ht (n : ℕ) : T (n + 1) = step (T n) := Function.iterate_succ_apply' _ _ _
  have hmono : Monotone step := fun _ _ h _ ⟨ha, b, hb, hba⟩ => ⟨ha, b, h hb, hba⟩
  have hdesc (n : ℕ) : T (n + 1) ⊆ T n := by
    induction n with
    | zero => exact fun _ ha => ha.1
    | succ n ih =>
      rw [ht (n + 1), ht n]
      rw [ht n] at ih
      exact hmono ih
  have hU (n : ℕ) : T n ⊆ U := (antitone_nat_of_succ_le hdesc) (Nat.zero_le n)
  have hneT (n : ℕ) : (T n).Nonempty := by
    induction n with
    | zero => exact hne
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb, hab⟩ := hs a (hU n ha)
      rw [ht]
      exact ⟨b, hb, a, ha, hab⟩
  obtain ⟨n, hn⟩ := descending_step_eq (antitone_nat_of_succ_le hdesc)
  have hfix : step (T n) = T n := (ht n).symm.trans hn
  have hsT : smooth (induced E (T n)) := by
    intro a
    have ha : (a : A) ∈ step (T n) := hfix.symm ▸ a.property
    obtain ⟨haU, b, hb, hba⟩ := ha
    obtain ⟨c, hc, hac⟩ := hs a haU
    have hcT : c ∈ step (T n) := ⟨hc, a, a.property, hac⟩
    exact ⟨⟨⟨b, hb⟩, hba⟩, ⟨⟨c, hfix ▸ hcT⟩, hac⟩⟩
  exact (hneT n).mono (subset_core_of_smooth (hU n) hsT)

theorem core_nonempty_of_one_sided [Finite A] (hne : U.Nonempty)
    (h : (∀ a ∈ U, ∃ b ∈ U, E b a) ∨ (∀ a ∈ U, ∃ b ∈ U, E a b)) :
    (smoothCore E U).Nonempty := by
  rcases h with hp | hs
  · let F := Function.swap E
    obtain ⟨b, hb⟩ := core_nonempty_of_successors (E := F) hne hp
    have hV : smooth (induced E (smoothCore F U)) := fun a =>
      ((coreSmooth F U).2 a).symm
    exact ⟨b, subset_core_of_smooth (core_subset F U) hV hb⟩
  · exact core_nonempty_of_successors hne hs

private def stepImage (E : A → A → Prop) : Orientation → Set A → Set A
  | .forward => rightNeighbors (edges E)
  | .backward => leftNeighbors (edges E)

private def wordImage (E : A → A → Prop) : Word → Set A → Set A
  | [], U => U
  | o :: w, U => wordImage E w (stepImage E o U)

private theorem mem_wordImage {w : Word} {b : A} :
    b ∈ wordImage E w U ↔ ∃ a ∈ U, wordWalk E w a b := by
  induction w generalizing U with
  | nil =>
    change b ∈ U ↔ ∃ a ∈ U, a = b
    simp
  | cons o w ih =>
    change b ∈ wordImage E w (stepImage E o U) ↔ _
    rw [ih]
    cases o
    · exact ⟨fun ⟨c, ⟨a, ha, hac⟩, hcb⟩ => ⟨a, ha, c, hac, hcb⟩,
        fun ⟨a, ha, c, hac, hcb⟩ => ⟨c, ⟨a, ha, hac⟩, hcb⟩⟩
    · exact ⟨fun ⟨c, ⟨a, ha, hca⟩, hcb⟩ => ⟨a, ha, c, hca, hcb⟩,
        fun ⟨a, ha, c, hca, hcb⟩ => ⟨c, ⟨a, ha, hca⟩, hcb⟩⟩

private theorem wordImage_subuniverse (hE : IsCompatibleRelation M M (edges E))
    (w : Word) (hU : IsSubuniverse M U) : IsSubuniverse M (wordImage E w U) := by
  induction w generalizing U with
  | nil => exact hU
  | cons o w ih =>
    apply ih
    cases o
    · exact isSubuniverse_rightNeighbors hE hU
    · exact isSubuniverse_leftNeighbors hE hU

private theorem stepImage_absorbs (hE : IsCompatibleRelation M M (edges E))
    (hsub : IsSubdirect (edges E)) (o : Orientation) (hU : Absorbs M U) :
    Absorbs M (stepImage E o U) := by
  cases o
  · exact hU.rightNeighbors hE hsub
  · exact hU.leftNeighbors hE hsub

private theorem stepImage_subset_component {a : A} (hU : U ⊆ weakComponent E a)
    (o : Orientation) : stepImage E o U ⊆ weakComponent E a := by
  cases o
  · rintro b ⟨c, hc, hcb⟩
    exact (hU hc : Relation.ReflTransGen (fun x y => E x y ∨ E y x) a c).tail (.inl hcb)
  · rintro b ⟨c, hc, hbc⟩
    exact (hU hc : Relation.ReflTransGen (fun x y => E x y ∨ E y x) a c).tail (.inr hbc)

theorem componentSmooth (hs : smooth E) (a : A) :
    smooth (induced E (weakComponent E a)) := by
  intro b
  obtain ⟨⟨c, hcb⟩, d, hbd⟩ := hs b
  have hc := stepImage_subset_component (U := weakComponent E a) (fun _ hb => hb)
    .backward (show c ∈ stepImage E .backward (weakComponent E a) from ⟨b, b.property, hcb⟩)
  have hd := stepImage_subset_component (U := weakComponent E a) (fun _ hb => hb)
    .forward (show d ∈ stepImage E .forward (weakComponent E a) from ⟨b, b.property, hbd⟩)
  exact ⟨⟨⟨c, hc⟩, hcb⟩, ⟨⟨d, hd⟩, hbd⟩⟩

theorem componentSubuniverse {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {E : A → A → Prop} (hM : IsIdempotentAlgebra M)
    (hE : IsCompatibleRelation M M (edges E)) (hs : smooth E)
    {a : A} {q : Word} (hq : algebraicLength q = 1) (hwalk : wordWalk E q a a) :
    IsSubuniverse M (weakComponent E a) := by
  obtain ⟨c, _, k, r, hreach⟩ := BalancedFences.fenceReach hs hq hwalk
  have hH : wordImage E (fence k r) {c} = weakComponent E a := by
    ext b
    rw [mem_wordImage, ← hreach b]
    simp
  have hc : IsSubuniverse M {c} := by
    intro σ x hx
    simp only [Set.mem_singleton_iff] at hx ⊢
    rw [show x = fun _ => c from funext hx]
    exact (hM σ).2 c
  rw [← hH]
  exact wordImage_subuniverse hE _ hc

/-- The image just before the component is first reached is a proper absorber
with predecessors at every vertex or successors at every vertex. -/
private theorem first_full_image (hE : IsCompatibleRelation M M (edges E))
    (hsub : IsSubdirect (edges E)) {a : A} (w : Word)
    (hU : Absorbs M U) (hUH : U ⊆ weakComponent E a) (hne : U ≠ weakComponent E a)
    (hfull : wordImage E w U = weakComponent E a) :
    ∃ V : Set A, Absorbs M V ∧ V ⊂ weakComponent E a ∧
      ((∀ b ∈ V, ∃ c ∈ V, E c b) ∨ (∀ b ∈ V, ∃ c ∈ V, E b c)) := by
  induction w generalizing U with
  | nil => exact (hne hfull).elim
  | cons o w ih =>
    by_cases hstep : stepImage E o U = weakComponent E a
    · have hall : U ⊆ stepImage E o U := hstep.symm ▸ hUH
      refine ⟨U, hU, lt_of_le_of_ne hUH hne, ?_⟩
      cases o
      · exact .inl fun _ ha => hall ha
      · exact .inr fun _ ha => hall ha
    · exact ih (stepImage_absorbs hE hsub o hU) (stepImage_subset_component hUH o) hstep hfull

theorem wordWalk_induced_iff {w : Word} {a b : U} :
    wordWalk (induced E U) w a b ↔ wordWalk (within E U) w a.val b.val := by
  induction w generalizing a with
  | nil => exact ⟨congrArg Subtype.val, Subtype.ext⟩
  | cons o w ih =>
    cases o
    · exact ⟨fun ⟨c, hac, hcb⟩ => ⟨c, ⟨hac, a.property, c.property⟩, ih.mp hcb⟩,
        fun ⟨c, ⟨hac, _, hc⟩, hcb⟩ => ⟨⟨c, hc⟩, hac, ih.mpr hcb⟩⟩
    · exact ⟨fun ⟨c, hca, hcb⟩ => ⟨c, ⟨hca, c.property, a.property⟩, ih.mp hcb⟩,
        fun ⟨c, ⟨hca, hc, _⟩, hcb⟩ => ⟨⟨c, hc⟩, hca, ih.mpr hcb⟩⟩

private theorem wordWalk_map {A : Type u} {B : Type v} {R : A → A → Prop}
    {T : B → B → Prop} (f : A → B) (hf : ∀ ⦃a b⦄, R a b → T (f a) (f b))
    {w : Word} {a b : A} (hw : wordWalk R w a b) : wordWalk T w (f a) (f b) := by
  induction w generalizing a with
  | nil => exact congrArg f hw
  | cons o w ih =>
    cases o <;> obtain ⟨c, hc, hcb⟩ := hw <;> exact ⟨f c, hf hc, ih hcb⟩

theorem componentWordWalk {a : A} {b c : weakComponent E a} {w : Word}
    (hw : wordWalk E w b.val c.val) :
    wordWalk (induced E (weakComponent E a)) w b c := by
  apply wordWalk_induced_iff.mpr
  have hwithin (w : Word) {x y : A} (hx : x ∈ weakComponent E a) (hw : wordWalk E w x y) :
      wordWalk (within E (weakComponent E a)) w x y := by
    induction w generalizing x with
    | nil => exact hw
    | cons o w ih =>
      cases o
      · obtain ⟨z, hxz, hzy⟩ := hw
        have hz : z ∈ weakComponent E a := hx.tail (.inl hxz)
        exact ⟨z, ⟨hxz, hx, hz⟩, ih hz hzy⟩
      · obtain ⟨z, hzx, hzy⟩ := hw
        have hz : z ∈ weakComponent E a := hx.tail (.inr hzx)
        exact ⟨z, ⟨hzx, hz, hx⟩, ih hz hzy⟩
  exact hwithin w b.property hw

private theorem term_preserves_edge {n : ℕ} (hE : IsCompatibleRelation M M (edges E))
    (t : Term S (Fin n)) {x y : Fin n → A} (hxy : ∀ i, E (x i) (y i)) :
    E (t.eval M x) (t.eval M y) := by
  let p (i : Fin n) := (x i, y i)
  have h := hE.eval_mem t p hxy
  have hfst := (Hom.prodFst M M).map_eval p t
  have hsnd := (Hom.prodSnd M M).map_eval p t
  change (t.eval (M.prod M) p).1 = t.eval M x at hfst
  change (t.eval (M.prod M) p).2 = t.eval M y at hsnd
  change E (t.eval (M.prod M) p).1 (t.eval (M.prod M) p).2 at h
  rwa [hfst, hsnd] at h

private theorem wordWalk_coordinates {I : Type v} {R : I → A → A → Prop}
    {w : Word} {x y : I → A} (h : ∀ i, wordWalk (R i) w (x i) (y i)) :
    wordWalk (fun a b : I → A => ∀ i, R i (a i) (b i)) w x y := by
  classical
  induction w generalizing x with
  | nil => exact funext h
  | cons o w ih =>
    cases o <;>
      simp only [SmoothWalks.Spec.wordWalk] at h ⊢ <;>
      (choose z hz hzy using h; exact ⟨z, hz, ih hzy⟩)

private theorem absorbing_wordWalk {n : ℕ} (hE : IsCompatibleRelation M M (edges E))
    {t : Term S (Fin n)} (ht : AbsorbsWith M U t) (i : Fin n)
    {w : Word} {x y : Fin n → A}
    (hout : wordWalk E w (x i) (y i))
    (hin : ∀ j ≠ i, wordWalk (within E U) w (x j) (y j)) :
    wordWalk (within E U) w (t.eval M x) (t.eval M y) := by
  let R (j : Fin n) := if j = i then E else within E U
  have hrows (j : Fin n) : wordWalk (R j) w (x j) (y j) := by
    by_cases hj : j = i
    · subst j
      simpa [R] using hout
    · simpa [R, hj] using hin j hj
  apply wordWalk_map (R := fun a b => ∀ j, R j (a j) (b j))
    (fun a => t.eval M a) _ (wordWalk_coordinates hrows)
  intro a b hab
  have hgood (j : Fin n) (hj : j ≠ i) : within E U (a j) (b j) := by
    simpa [R, hj] using hab j
  refine ⟨term_preserves_edge hE t ?_, ht.2 i a (fun j hj => (hgood j hj).2.1),
    ht.2 i b (fun j hj => (hgood j hj).2.2)⟩
  intro j
  by_cases hj : j = i
  · subst j
    simpa [R] using hab i
  · exact (hgood j hj).1

/-- Replace coordinates one at a time using closed walks for the other coordinates.
Each application of the absorbing term stays inside the absorber. -/
private theorem balancedWalk_in_absorber (hM : IsIdempotentAlgebra M)
    (hE : IsCompatibleRelation M M (edges E)) (hU : Absorbs M U)
    (hs : smooth (induced E U)) {f : Word} (hf : algebraicLength f = 0)
    {b c : U} (hbc : wordWalk E f b.val c.val) :
    ∃ w : Word, algebraicLength w = 0 ∧ wordWalk (induced E U) w b c := by
  obtain ⟨_, _, n, t, ht⟩ := hU
  have hbb := wordWalk_induced_iff.mp (wordWalk_self_of_algebraicLength_zero hs hf b)
  have hcc := wordWalk_induced_iff.mp (wordWalk_self_of_algebraicLength_zero hs hf c)
  let mix (k : ℕ) (j : Fin n) : A := if j.val < k then c.val else b.val
  have hstart : t.eval M (mix 0) = b.val := by
    rw [show mix 0 = fun _ => b.val from funext fun j => by simp [mix]]
    exact hM.eval_diagonal t b.val
  have hend : t.eval M (mix n) = c.val := by
    rw [show mix n = fun _ => c.val from funext fun j => by simp [mix, j.isLt]]
    exact hM.eval_diagonal t c.val
  have hstep (k : ℕ) (hk : k < n) :
      wordWalk (within E U) f (t.eval M (mix k)) (t.eval M (mix (k + 1))) := by
    let i : Fin n := ⟨k, hk⟩
    have hout : wordWalk E f (mix k i) (mix (k + 1) i) := by
      simpa [mix, i] using hbc
    apply absorbing_wordWalk hE ht i hout
    intro j hj
    have hne : j.val ≠ k := fun h => hj (Fin.ext h)
    by_cases hlt : j.val < k
    · have hlt' : j.val < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
      simpa [mix, hlt, hlt'] using hcc
    · have hlt' : ¬j.val < k + 1 := by omega
      simpa [mix, hlt, hlt'] using hbb
  have hpath (k : ℕ) (hk : k ≤ n) :
      ∃ w : Word, algebraicLength w = 0 ∧ wordWalk (within E U) w b.val (t.eval M (mix k)) := by
    induction k with
    | zero => exact ⟨[], rfl, hstart.symm⟩
    | succ k ih =>
      obtain ⟨w, hw, hwalk⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨w ++ f, ?_, wordWalk_append_of hwalk (hstep k hk)⟩
      rw [algebraicLength_append, hw, hf, Int.add_zero]
  obtain ⟨w, hw, hwalk⟩ := hpath n le_rfl
  rw [hend] at hwalk
  exact ⟨w, hw, wordWalk_induced_iff.mpr hwalk⟩

open private fence_succ length_forwards length_backwards from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BalancedFences in
theorem algebraicLength_fence (k r : ℕ) : algebraicLength (fence k r) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [fence_succ, algebraicLength_append, algebraicLength_append, length_forwards,
      length_backwards, ih]
    omega

theorem properAbsorberDescent {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {E : A → A → Prop} (hM : IsIdempotentAlgebra M)
    (hE : IsCompatibleRelation M M (edges E)) (hs : smooth E)
    {a : A} {q : Word} (hq : algebraicLength q = 1) (hwalk : wordWalk E q a a)
    {I : Set A} (hI : Absorbs M I) (hproper : I ⊂ Set.univ) (hIH : I ⊆ weakComponent E a) :
    ∃ B : Set A, Absorbs M B ∧ B ⊂ Set.univ ∧ B ⊆ weakComponent E a ∧
      smooth (induced E B) ∧ (∀ b c : B, c ∈ weakComponent (induced E B) b) ∧
      ∃ (b : B) (w : Word), algebraicLength w = 1 ∧ wordWalk (induced E B) w b b := by
  obtain ⟨k, r, hall⟩ := BalancedFences.fenceAllPairs hs hq hwalk
  have hex : ∃ B : Set A, Absorbs M B ∧ B ⊂ Set.univ ∧
      B ⊆ weakComponent E a ∧ smooth (induced E B) := by
    by_cases heq : I = weakComponent E a
    · exact ⟨I, hI, hproper, hIH, heq ▸ componentSmooth hs a⟩
    have hfull : wordImage E (fence k r) I = weakComponent E a := by
      ext b
      rw [mem_wordImage]
      constructor
      · rintro ⟨c, hc, hcb⟩
        exact (hIH hc : Relation.ReflTransGen (fun x y => E x y ∨ E y x) a c).trans
          (weakComponent_iff_wordWalk.mpr ⟨_, hcb⟩)
      · intro hb
        obtain ⟨c, hc⟩ := hI.2.1
        exact ⟨c, hc, hall c (hIH hc) b hb⟩
    obtain ⟨V, hV, hVH, hserial⟩ := first_full_image hE (subdirect_of_smooth hs)
      (fence k r) hI hIH heq hfull
    have hne := core_nonempty_of_one_sided hV.2.1 hserial
    have hcore := coreSmooth E V
    exact ⟨smoothCore E V, coreAbsorbs hE hs hV hne,
      lt_of_le_of_lt hcore.1 (lt_of_lt_of_le hVH (Set.subset_univ _)),
      hcore.1.trans hVH.le, hcore.2⟩
  obtain ⟨B, hB, hBproper, hBH, hBs⟩ := hex
  have hbalanced (b c : B) :=
    balancedWalk_in_absorber hM hE hB hBs (algebraicLength_fence k r)
      (b := b) (c := c) (hall b (hBH b.property) c (hBH c.property))
  refine ⟨B, hB, hBproper, hBH, hBs, ?_, ?_⟩
  · intro b c
    obtain ⟨w, _, hw⟩ := hbalanced b c
    exact weakComponent_iff_wordWalk.mpr ⟨w, hw⟩
  · obtain ⟨b, hb⟩ := hB.2.1
    let x : B := ⟨b, hb⟩
    obtain ⟨y, hxy⟩ := (hBs x).2
    obtain ⟨w, hl, hw⟩ := hbalanced y x
    exact ⟨x, .forward :: w, by simp [algebraicLength, SmoothWalks.Spec.algebraicLength, hl],
      ⟨y, hxy, hw⟩⟩

end TopicsUA.CSP.SmoothAbsorberDescent
