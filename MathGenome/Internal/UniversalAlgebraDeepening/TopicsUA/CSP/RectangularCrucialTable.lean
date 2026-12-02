import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.RectangularCrucialTable
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.RectangularClosure
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MultipleRestrictions

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.RectangularClosure
namespace TopicsUA.CSP

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec
open Strong.SurjectivePreimagesSpec (relationProjection relationRestriction)
open Strong.RectangularClosureBlocksSpec (rectangularClosure)

universe u v

private theorem weakMultipleDividing {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {B C : Set A} {t : DividingType}
    (h : isWeakStep (M := M) () (.multiple t) C B) :
    isWeakStep (M := M) () (.multiple .D) C B := by
  rcases h with h | ⟨ha, hb, hc, k, σ, W, hW, heq⟩
  · exact Or.inl h
  · refine Or.inr ⟨ha, hb, hc, k, σ, W, fun i => ?_, heq⟩
    obtain ⟨hd, ht, hn, hclass⟩ := hW i
    exact ⟨hd, hd.2.1, hn, hclass⟩

private theorem rectangularClosure_contains {A : Type u} {B : Type v}
    {R : Set (A × B)} : R ⊆ rectangularClosure R := by
  rintro ⟨a, b⟩ hab
  exact (show (AbsorptionSpec.bipartiteGraph R).Adj (.inl a) (.inr b) from hab).reachable

private theorem rectangularClosure_rectangle {A : Type u} {B : Type v}
    {R : Set (A × B)} {a a' : A} {b b' : B}
    (h₁ : (a, b) ∈ rectangularClosure R) (h₂ : (a', b) ∈ rectangularClosure R)
    (h₃ : (a', b') ∈ rectangularClosure R) : (a, b') ∈ rectangularClosure R := by
  change (AbsorptionSpec.bipartiteGraph R).Reachable (.inl a) (.inr b) at h₁
  change (AbsorptionSpec.bipartiteGraph R).Reachable (.inl a') (.inr b) at h₂
  change (AbsorptionSpec.bipartiteGraph R).Reachable (.inl a') (.inr b') at h₃
  exact h₁.trans (h₂.symm.trans h₃)

private theorem rectangularClosure_minimal {A : Type u} {B : Type v}
    {R L : Set (A × B)} (hle : R ⊆ L)
    (hrect : ∀ {a a' b b'}, (a, b) ∈ L → (a', b) ∈ L → (a', b') ∈ L → (a, b') ∈ L) :
    rectangularClosure R ⊆ L := by
  rintro ⟨a, b⟩ (hab : (AbsorptionSpec.bipartiteGraph R).Reachable (.inl a) (.inr b))
  let good : A ⊕ B → Prop
    | .inl x => ∀ y, (x, y) ∈ R → (a, y) ∈ L
    | .inr y => (a, y) ∈ L
  have step {x y} (h : (AbsorptionSpec.bipartiteGraph R).Adj x y) :
      good x → good y := by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact False.elim h
      | inr y => exact fun hx => hx y h
    | inr x =>
      cases y with
      | inl y => exact fun hx z hz => hrect hx (hle h) (hle hz)
      | inr y => exact False.elim h
  have hp := ((AbsorptionSpec.bipartiteGraph R).reachable_iff_reflTransGen _ _).mp hab
  have start : good (Sum.inl a) := fun _ h => hle h
  have along (y : A ⊕ B)
      (path : Relation.ReflTransGen (AbsorptionSpec.bipartiteGraph R).Adj (.inl a) y) : good y := by
    induction path with
    | refl => exact start
    | tail _ he ih => exact step he ih
  exact along _ hp

private def rectangleStage {A : Type u} {B : Type v} (R : Set (A × B)) :
    ℕ → Set (A × B)
  | 0 => R
  | k + 1 =>
    {p | p ∈ rectangleStage R k ∨
      ∃ a b, (p.1, b) ∈ rectangleStage R k ∧ (a, b) ∈ rectangleStage R k ∧
        (a, p.2) ∈ rectangleStage R k}

private theorem rectangleStage_mono {A : Type u} {B : Type v} (R : Set (A × B)) :
    Monotone (rectangleStage R) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

private theorem rectangleStage_compatible {A : Type u} {B : Type v}
    {n : ℕ} {M : Algebra (signature n) A} {N : Algebra (signature n) B}
    {R : Set (A × B)} (hR : AbsorptionSpec.compatible M N R) (k : ℕ) :
    AbsorptionSpec.compatible M N (rectangleStage R k) := by
  classical
  induction k with
  | zero => exact hR
  | succ k ih =>
    intro f p hp
    have witnesses (i : Fin n) : ∃ a b, ((p i).1, b) ∈ rectangleStage R k ∧
        (a, b) ∈ rectangleStage R k ∧ (a, (p i).2) ∈ rectangleStage R k := by
      rcases hp i with h | h
      · exact ⟨(p i).1, (p i).2, h, h, h⟩
      · exact h
    choose a b h₁ h₂ h₃ using witnesses
    exact Or.inr ⟨M.op f a, N.op f b, ih f _ h₁, ih f _ h₂, ih f _ h₃⟩

private theorem rectangularClosure_compatible {A : Type u} {B : Type v}
    {n : ℕ} {M : Algebra (signature n) A} {N : Algebra (signature n) B}
    {R : Set (A × B)} (hR : AbsorptionSpec.compatible M N R) :
    AbsorptionSpec.compatible M N (rectangularClosure R) := by
  classical
  have hstage (k : ℕ) : rectangleStage R k ⊆ rectangularClosure R := by
    induction k with
    | zero => exact rectangularClosure_contains
    | succ k ih =>
      intro p hp
      rcases hp with h | ⟨a, b, h₁, h₂, h₃⟩
      · exact ih h
      · exact rectangularClosure_rectangle (ih h₁) (ih h₂) (ih h₃)
  have rect (p : A × B) (hp : p ∈ rectangularClosure R) :
      ∃ k, p ∈ rectangleStage R k := by
    have hle : R ⊆ ⋃ k, rectangleStage R k :=
      fun p hp => Set.mem_iUnion.mpr ⟨0, hp⟩
    apply Set.mem_iUnion.mp (rectangularClosure_minimal hle ?_ hp)
    intro a a' b b' h₁ h₂ h₃
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₁
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h₂
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h₃
    let l := max (max i j) k
    have hmono := rectangleStage_mono R
    exact Set.mem_iUnion.mpr ⟨l + 1, Or.inr ⟨a', b,
      hmono (le_trans (le_max_left _ _) (le_max_left _ _)) hi,
      hmono (le_trans (le_max_right _ _) (le_max_left _ _)) hj,
      hmono (le_max_right _ _) hk⟩⟩
  intro f p hp
  choose k hk using fun i => rect (p i) (hp i)
  let l := Finset.univ.sup k
  exact hstage l (rectangleStage_compatible hR l f p
    (fun i => rectangleStage_mono R (Finset.le_sup (f := k) (Finset.mem_univ i)) (hk i)))

section Blocks

variable {X : Type v} {D : X → Type u} {n : ℕ}
    {Q : Table D} {A : ∀ x, Algebra (signature n) (D x)}
    {I : Type} (e : I → Q.scope)

private def blockRows : Set (∀ i : I, D (e i).val) :=
  Set.range (fun r : Q.rows => fun i => r.val (e i))

private theorem blockCompatible (hQ : Q.CompatibleSpec A) :
    IsSubuniverse (Algebra.pi (fun i => A (e i).val)) (blockRows e) := by
  classical
  intro f a ha
  change ∀ j, ∃ r : Q.rows, (fun i => r.val (e i)) = a j at ha
  choose r hr using ha
  refine ⟨⟨_, hQ f (fun j => (r j).val) (fun j => (r j).property)⟩, ?_⟩
  funext i
  exact congrArg ((A (e i).val).op f) (funext fun j => congrFun (hr j) i)

private def blockRow (r : Q.rows) : blockRows e :=
  ⟨fun i => r.val (e i), ⟨r, rfl⟩⟩

variable [Finite I] [∀ x, Finite (D x)]

private theorem blockStages (hQ : Q.CompatibleSpec A) (hs : Q.SubdirectSpec)
    (hn : 2 ≤ n) (U V : ∀ x, Set (D x)) (t : DividingType)
    (hU : CrucialInstanceSpec.strongCaps A () U)
    (hV : ∀ x, isWeakStep (M := A x) () (.multiple t) (V x) (U x))
    (hrU : (relationRestriction (R := blockRows e) (fun i => U (e i).val)).Nonempty)
    (hrV : (relationRestriction (R := blockRows e) (fun i => V (e i).val)).Nonempty) :
    isStrong (blockCompatible e hQ).algebra ()
      (relationRestriction (R := blockRows e) (fun i => U (e i).val)) ∧
    isWeakStep (M := (blockCompatible e hQ).algebra) () (.multiple .D)
      (relationRestriction (R := blockRows e) (fun i => V (e i).val))
      (relationRestriction (R := blockRows e) (fun i => U (e i).val)) := by
  have hsur (i : I) : Function.Surjective (relationProjection (blockCompatible e hQ) i) := by
    intro x
    have hx : x ∈ Q.unarySpec (e i) := hs (e i) ▸ Set.mem_univ x
    obtain ⟨r, hr, hrx⟩ := hx
    exact ⟨blockRow e ⟨r, hr⟩, hrx⟩
  exact ⟨Strong.isStrong_relationRestriction _ _ hn hsur (fun i => hU (e i).val) hrU,
    weakMultipleDividing
      (Strong.relation_multiple_steps (blockCompatible e hQ) _ _ hn hsur
        (fun i => hU (e i).val) (fun i => hV (e i).val) hrU hrV).1⟩

end Blocks

private theorem capRowOfArcConsistency {X : Type v} {D : X → Type u}
    {n : ℕ} [∀ x, Finite (D x)] {Q : Table D}
    {A : ∀ x, Algebra (signature n) (D x)} {U : ∀ x, Set (D x)}
    (hU : CrucialInstanceSpec.strongCaps A () U) (harc : (Q.capSpec U).SubdirectSpec)
    (i : Q.scope) :
    ∃ r : Q.rows, ∀ j : Q.scope, r.val j ∈ U j.val := by
  let ch := (hU i.val).some
  obtain ⟨b, hb⟩ : (U i.val).Nonempty := ch.last ▸ (ch.subalgebra (Fin.last ch.length)).2
  let y : U i.val := ⟨b, hb⟩
  have hy : y ∈ (Q.capSpec U).unarySpec i := harc i ▸ Set.mem_univ y
  obtain ⟨r, hr, _⟩ := hy
  exact ⟨⟨fun j => (r j).val, hr⟩, fun j => (r j).property⟩

/-- V211 rectangularity with SA08 supplied at the universe of each coordinate domain. -/
theorem rectangularOfCrucialSingleton_conditional.{dom, vars}
    (closure : Strong.RectangularClosureSpec.rectangularClosureMultipleDividingRestrictions.{dom, dom}) :
    RectangularCrucialTableSpec.rectangularOfCrucialSingleton.{dom, vars} := by
  classical
  intro X D _ n Q A U V t hQ hs hU harc hV hcrucial p hp a b c d ha hb hc hab hcd
  let q := Q.scope \ p
  have hq : q ⊆ Q.scope := Finset.sdiff_subset
  by_cases hp0 : p.Nonempty
  swap
  · have he : b = d := funext fun i => (hcd i (fun hi => hp0 ⟨i.val, hi⟩)).2
    exact he ▸ hb
  by_cases hq0 : q.Nonempty
  swap
  · have he : c = d := funext fun i => (hab i (by
        by_contra hip
        exact hq0 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hip⟩⟩)).2
    exact he ▸ hc
  let instanceQ : TableInstance D := ⟨[Q]⟩
  let k : instanceQ.Index := ⟨0, Nat.zero_lt_succ 0⟩
  obtain ⟨hfail, hsol, hess⟩ := hcrucial.2 k
  change ∀ i : Q.scope, ¬ Q.DummySpec i at hess
  obtain ⟨w, hw, hwV⟩ := ((instanceQ.replaceByWeakenings A k).cap_solvable_iff V).mp hsol
  have hweak := ((instanceQ.replaceByWeakenings_solutions_iff A k w).mp hw).2
  change (fun i : Q.scope => w i.val) ∈ Q.weakeningRowsSpec A at hweak
  have hnone : ¬ ∃ r : Q.rows, ∀ i : Q.scope, r.val i ∈ V i.val := by
    rintro ⟨r, hr⟩
    apply hfail
    apply (instanceQ.cap_solvable_iff V).mpr
    let z (x : X) : D x := if hx : x ∈ Q.scope then r.val ⟨x, hx⟩ else w x
    refine ⟨z, (instanceQ.mem_solutions_iff z).mpr ?_, ?_⟩
    · intro T hT
      change T ∈ [Q] at hT
      rw [List.mem_singleton.mp hT]
      have he : (fun i : Q.scope => z i.val) = r.val :=
        funext fun i => dite_eq_left i.property
      change (fun i : Q.scope => z i.val) ∈ Q.rows
      rw [he]
      exact r.property
    · intro x
      by_cases hx : x ∈ Q.scope
      · simpa only [z, dite_eq_left hx] using hr ⟨x, hx⟩
      · simpa only [z, dite_eq_right hx] using hwV x
  -- A projection onto a proper subscope is among the strict weakenings.
  have projectedRow (s : Finset X) (hsub : s ⊆ Q.scope) (i : Q.scope) (hi : i.val ∉ s) :
      ∃ r : Q.rows, ∀ j : s, r.val ⟨j.val, hsub j.property⟩ ∈ V j.val := by
    let C := (Q.projectSpec s hsub).cylinderSpec Q.scope hsub
    have hstrict : Q.rows ⊂ C.rows := by
      apply lt_of_le_of_ne (fun r hr => ⟨r, hr, rfl⟩)
      intro he
      apply hess i
      exact Q.supports_mono
        (fun x hx => Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hx), hsub hx⟩)
        (Finset.erase_subset _ _) ⟨hsub, he.symm⟩
    have hwC := hweak C.rows
      ⟨hstrict, (Q.projectSpec s hsub).cylinder_compatible A (Q.project_compatible A hQ hsub) hsub⟩
    obtain ⟨r, hr, he⟩ := hwC
    refine ⟨⟨r, hr⟩, fun j => ?_⟩
    change r ⟨j.val, hsub j.property⟩ ∈ V j.val
    have he' : r ⟨j.val, hsub j.property⟩ = w j.val := congrFun he j
    rw [he']
    exact hwV j.val
  obtain ⟨x, hx⟩ := hp0
  obtain ⟨y, hy⟩ := hq0
  obtain ⟨hyQ, hyp⟩ := Finset.mem_sdiff.mp hy
  have hxq : x ∉ q := fun h => (Finset.mem_sdiff.mp h).2 hx
  obtain ⟨rU, hrU⟩ := capRowOfArcConsistency hU harc ⟨x, hp hx⟩
  obtain ⟨lV, hlV⟩ := projectedRow p hp ⟨y, hyQ⟩ hyp
  obtain ⟨rV, hrV⟩ := projectedRow q hq ⟨x, hp hx⟩ hxq
  have hn : 2 ≤ n := (hU x).some.ambient.2.1.1
  -- Enumerating each block retains the universe of the coordinate domains.
  let ep := (Fintype.equivFin (↥p)).symm
  let eq := (Fintype.equivFin (↥q)).symm
  let left : Fin (Fintype.card (↥p)) → Q.scope :=
    fun i => ⟨(ep i).val, hp (ep i).property⟩
  let right : Fin (Fintype.card (↥q)) → Q.scope :=
    fun i => ⟨(eq i).val, hq (eq i).property⟩
  let ML := (blockCompatible left hQ).algebra
  let MR := (blockCompatible right hQ).algebra
  let split (r : Q.rows) : blockRows left × blockRows right :=
    (blockRow left r, blockRow right r)
  let R : Set (blockRows left × blockRows right) := Set.range split
  have hsplit (f : (signature n).Symbol) (r : Fin n → Q.rows) :
      split ⟨_, hQ f (fun j => (r j).val) (fun j => (r j).property)⟩ =
        (ML.prod MR).op f (fun i => split (r i)) := rfl
  have hR : AbsorptionSpec.compatible ML MR R := by
    intro f z hz
    change ∀ i, ∃ r : Q.rows, split r = z i at hz
    choose r he using hz
    rw [← show (fun i => split (r i)) = z from funext he]
    exact ⟨_, hsplit f r⟩
  have hsubR : AbsorptionSpec.subdirect R := by
    constructor
    · rintro ⟨s, r, rfl⟩
      exact ⟨⟨split r, r, rfl⟩, rfl⟩
    · rintro ⟨s, r, rfl⟩
      exact ⟨⟨split r, r, rfl⟩, rfl⟩
  let UL := relationRestriction (R := blockRows left) (fun i => U (left i).val)
  let UR := relationRestriction (R := blockRows right) (fun i => U (right i).val)
  let VL := relationRestriction (R := blockRows left) (fun i => V (left i).val)
  let VR := relationRestriction (R := blockRows right) (fun i => V (right i).val)
  obtain ⟨hUL, hVL⟩ := blockStages left hQ hs hn U V t hU hV
    (show UL.Nonempty from ⟨(split rU).1, fun i => hrU (left i)⟩)
    (show VL.Nonempty from ⟨(split lV).1, fun i => hlV (ep i)⟩)
  obtain ⟨hUR, hVR⟩ := blockStages right hQ hs hn U V t hU hV
    (show UR.Nonempty from ⟨(split rU).2, fun i => hrU (right i)⟩)
    (show VR.Nonempty from ⟨(split rV).2, fun i => hrV (eq i)⟩)
  have hfactors (i : Q.scope) : (∃ j, left j = i) ∨ ∃ j, right j = i := by
    by_cases hi : i.val ∈ p
    · refine Or.inl ⟨ep.symm ⟨i.val, hi⟩, Subtype.ext ?_⟩
      change (ep (ep.symm ⟨i.val, hi⟩)).val = i.val
      rw [Equiv.apply_symm_apply]
    · have hiq : i.val ∈ q := Finset.mem_sdiff.mpr ⟨i.property, hi⟩
      refine Or.inr ⟨eq.symm ⟨i.val, hiq⟩, Subtype.ext ?_⟩
      change (eq (eq.symm ⟨i.val, hiq⟩)).val = i.val
      rw [Equiv.apply_symm_apply]
  have noClosure : ¬ (rectangularClosure R ∩ (VL ×ˢ VR)).Nonempty := by
    intro h
    have hRU : (R ∩ (UL ×ˢ UR)).Nonempty :=
      ⟨split rU, ⟨rU, rfl⟩, (fun i => hrU (left i)), (fun i => hrU (right i))⟩
    obtain ⟨_, ⟨r, rfl⟩, hL, hR'⟩ := closure hR hsubR hUL hUR hVL hVR hRU h
    apply hnone
    refine ⟨r, fun i => ?_⟩
    rcases hfactors i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hL j
    · exact hR' j
  -- Pull the binary closure back to the original scope.
  let W : Set (ScopeTuple D Q.scope) :=
    {r | ∃ z ∈ rectangularClosure R,
      (∀ i, r (left i) = z.1.val i) ∧ (∀ i, r (right i) = z.2.val i)}
  have hQW : Q.rows ⊆ W := fun r hr =>
    ⟨split ⟨r, hr⟩, rectangularClosure_contains ⟨⟨r, hr⟩, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  have hW : (Table.mk Q.scope W).CompatibleSpec A := by
    intro f r hr
    change ∀ j, ∃ z ∈ rectangularClosure R,
      (∀ i, r j (left i) = z.1.val i) ∧ (∀ i, r j (right i) = z.2.val i) at hr
    choose z hz hl hr using hr
    exact ⟨(ML.prod MR).op f z, rectangularClosure_compatible hR f z hz,
      fun i => congrArg ((A (left i).val).op f) (funext fun j => hl j i),
      fun i => congrArg ((A (right i).val).op f) (funext fun j => hr j i)⟩
  have heW : Q.rows = W := by
    by_contra he
    obtain ⟨z, hz, hleft, hright⟩ := hweak W ⟨lt_of_le_of_ne hQW he, hW⟩
    exact noClosure ⟨z, hz, (fun i => hleft i ▸ hwV (left i).val),
      (fun i => hright i ▸ hwV (right i).val)⟩
  have hLeftBA : (split ⟨b, hb⟩).1 = (split ⟨a, ha⟩).1 :=
    Subtype.ext (funext fun i => (hab (left i) (ep i).property).1.symm)
  have hRightCA : (split ⟨c, hc⟩).2 = (split ⟨a, ha⟩).2 :=
    Subtype.ext (funext fun i => (hcd (right i) (Finset.mem_sdiff.mp (eq i).property).2).1.symm)
  have h₁ : split ⟨c, hc⟩ ∈ rectangularClosure R := rectangularClosure_contains ⟨⟨c, hc⟩, rfl⟩
  have h₂ : split ⟨a, ha⟩ ∈ rectangularClosure R := rectangularClosure_contains ⟨⟨a, ha⟩, rfl⟩
  have h₃ : split ⟨b, hb⟩ ∈ rectangularClosure R := rectangularClosure_contains ⟨⟨b, hb⟩, rfl⟩
  change ((split ⟨c, hc⟩).1, (split ⟨c, hc⟩).2) ∈ rectangularClosure R at h₁
  change ((split ⟨b, hb⟩).1, (split ⟨b, hb⟩).2) ∈ rectangularClosure R at h₃
  rw [hRightCA] at h₁
  rw [hLeftBA] at h₃
  rw [heW]
  exact ⟨_, rectangularClosure_rectangle h₁ h₂ h₃,
    fun i => (hab (left i) (ep i).property).2.symm,
    fun i => (hcd (right i) (Finset.mem_sdiff.mp (eq i).property).2).2.symm⟩

end TopicsUA.CSP

universe v8_closure_a79276977a91ff00_u0 v8_closure_a79276977a91ff00_u1
theorem _root_.«TopicsUA».«CSP».«rectangularOfCrucialSingleton» : _root_.«TopicsUA».«CSP».«RectangularCrucialTableSpec».«rectangularOfCrucialSingleton».{v8_closure_a79276977a91ff00_u0, v8_closure_a79276977a91ff00_u1} :=
  @_root_.«TopicsUA».«CSP».«rectangularOfCrucialSingleton_conditional».{v8_closure_a79276977a91ff00_u0, v8_closure_a79276977a91ff00_u1} (@_root_.«TopicsUA».«CSP».«Strong».«rectangularClosureMultipleDividingRestrictions».{v8_closure_a79276977a91ff00_u0, v8_closure_a79276977a91ff00_u0})
