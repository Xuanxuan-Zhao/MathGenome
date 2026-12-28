import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coheir
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language Cardinal Theory.CompleteType
universe u v w t i
namespace JointFoundations.FND03
open private closureRealize realizeInst from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {α : Type t}
    {q : (namedTheory L (Set.univ : Set M)).CompleteType α}

private theorem restrict_realized (B : Set M) (a : α → M) :
    restrictParameters (Set.subset_univ B) ((namedTheory L (Set.univ : Set M)).typeOf a) =
      (namedTheory L B).typeOf a := by
  let := constantsOn.structure a
  exact SetLike.ext fun σ =>
    (((L.lhomWithConstantsMap (Set.inclusion (Set.subset_univ B))).addConstants α).realize_onSentence M σ)

omit [Nonempty M] in
private theorem mapS (S : L.ElementarySubstructure M) {β : Type*} (φ : L[[(S : Set M)]].Formula β) (x : β → S) :
      let := constantsOn.structure (fun x : (S : Set M) => (show S from x))
      φ.Realize (S.subtype ∘ x) ↔ φ.Realize x := by
    dsimp only
    unfold Formula.Realize
    rw [← BoundedFormula.realize_constantsVarsEquiv, ← BoundedFormula.realize_constantsVarsEquiv (M := S)]
    have e : Sum.elim (fun z : (S : Set M) => (L.con z : M)) (S.subtype ∘ x) =
        S.subtype ∘ Sum.elim (fun z : (S : Set M) => (L.con z : S)) x := by
      funext z
      cases z <;> rfl
    rw [e]
    exact S.subtype.map_formula _ _

private theorem approximate (S : L.ElementarySubstructure M)
    (p : (namedTheory L (S : Set M)).CompleteType α) (d : Finset p.toTheory) :
    ∃ a : α → S, ∀ σ ∈ d, σ.val ∈ (namedTheory L (S : Set M)).typeOf (S.subtype ∘ a) := by
  classical
  let ψ := Formula.iInf (fun σ : d => Formula.equivSentence.symm σ.val.val)
  obtain ⟨N,b,hb⟩ := Theory.exists_modelType_is_realized_in _ p
  have hn : N ⊨ ψ.exClosure := by
    refine (closureRealize N ψ).mpr ⟨b, Formula.realize_iInf.mpr fun σ => ?_⟩
    rw [← mem_typeOf (T := namedTheory L (S : Set M)), hb]
    exact σ.val.property
  have hm : M ⊨ ψ.exClosure := by
    have hc := (completeTheory.isMaximal L[[(S : Set M)]] M).isComplete
    exact (hc.realize_sentence_iff _ M).mpr ((hc.realize_sentence_iff _ N).mp hn)
  let := constantsOn.structure (fun x : (S : Set M) => (show S from x))
  have hs : S ⊨ ψ.exClosure := by
    have h := mapS S ψ.exClosure default
    rw [Subsingleton.elim (S.subtype ∘ (default : Empty → S)) default] at h
    exact h.mp hm
  obtain ⟨a,ha⟩ := (closureRealize S ψ).mp hs
  refine ⟨a, fun σ hσ => ?_⟩
  rw [mem_typeOf]
  have h := Formula.realize_iInf.mp ha ⟨σ,hσ⟩
  exact (mapS S _ a).mpr h

open Filter

private theorem traceType {K : Language} {T : K.Theory} {X : Type*}
    (U : Ultrafilter X) (f : X → T.CompleteType α) :
    ∃ r : T.CompleteType α, ∀ σ, σ ∈ r ↔ {x | σ ∈ f x} ∈ U := by
  refine ⟨⟨{σ | {x | σ ∈ f x} ∈ U}, ?_, ?_⟩, fun _ => Iff.rfl⟩
  · intro σ h
    exact U.mem_of_superset univ_mem (fun x _ => (f x).subset h)
  rw [Theory.IsMaximal, Theory.isSatisfiable_iff_isFinitelySatisfiable]
  constructor
  · intro d hd
    have h : ∀ σ ∈ d, {x | σ ∈ f x} ∈ U.toFilter := fun _ h => hd h
    rw [← biInter_finset_mem d] at h
    obtain ⟨x,hx⟩ := U.neBot.nonempty_of_mem h
    exact (f x).isMaximal.1.mono (fun σ hσ => Set.mem_iInter₂.mp hx σ hσ)
  · intro σ
    change {x | σ ∈ f x} ∈ U ∨ {x | σ.not ∈ f x} ∈ U
    simp only [not_mem_iff]
    exact U.mem_or_compl_mem _

theorem exists_coheir (S : L.ElementarySubstructure M) {α : Type t}
    (p : (namedTheory L (S : Set M)).CompleteType α) :
    ∃ r : GlobalType L M α, restrictParameters (Set.subset_univ (S : Set M)) r = p ∧
      FinitelySatisfiedIn (S : Set M) r := by
  classical
  choose a ha using approximate S p
  let U := Ultrafilter.of (atTop : Filter (Finset p.toTheory))
  let f := fun d => (namedTheory L (Set.univ : Set M)).typeOf (S.subtype ∘ a d)
  obtain ⟨r,hr⟩ := traceType U f
  let h := Set.subset_univ (S : Set M)
  refine ⟨r, ?_, ?_⟩
  · have sub : ∀ σ ∈ p, σ ∈ restrictParameters h r := by
      intro σ hσ
      let g := (L.lhomWithConstantsMap (Set.inclusion h)).addConstants α
      change g.onSentence σ ∈ r
      apply (hr _).mpr
      apply Ultrafilter.of_le
      refine mem_of_superset (Ici_mem_atTop ({⟨σ,hσ⟩} : Finset p.toTheory)) ?_
      intro d hd
      change σ ∈ restrictParameters h (f d)
      unfold f
      rw [restrict_realized]
      exact ha d _ (hd (Finset.mem_singleton_self _))
    refine SetLike.ext fun σ => ⟨fun hs => ?_, sub σ⟩
    by_contra hn
    exact ((restrictParameters h r).not_mem_iff σ).mp (sub _ ((p.not_mem_iff σ).mpr hn)) hs
  · intro d hd
    have hm : ∀ σ ∈ d, {x | σ ∈ f x} ∈ U.toFilter := fun σ hs => (hr σ).mp (hd hs)
    rw [← biInter_finset_mem d] at hm
    obtain ⟨x,hx⟩ := U.neBot.nonempty_of_mem hm
    have he := Set.mem_iInter₂.mp hx
    exact ⟨a x, fun σ hσ => he σ hσ⟩

theorem FinitelySatisfiedIn.trace_congr (hq : FinitelySatisfiedIn A q)
    {σ τ : L[[(Set.univ : Set M)]][[α]].Sentence}
    (he : ∀ a : α → A, let r := (namedTheory L (Set.univ : Set M)).typeOf (Subtype.val ∘ a);
                        σ ∈ r ↔ τ ∈ r) : σ ∈ q ↔ τ ∈ q := by
  classical
  have imp (x y : L[[(Set.univ : Set M)]][[α]].Sentence)
      (h : ∀ a : α → A, let r := (namedTheory L (Set.univ : Set M)).typeOf (Subtype.val ∘ a);
                         x ∈ r → y ∈ r) (hx : x ∈ q) : y ∈ q := by
    by_contra hy
    obtain ⟨a,ha⟩ := hq {x,y.not} (by
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact hx
      · exact (q.not_mem_iff _).mpr hy)
    exact (not_mem_iff _ _).mp (ha _ (by simp)) (h a (ha _ (by simp)))
  exact ⟨imp σ τ (fun a => (he a).mp), imp τ σ (fun a => (he a).mpr)⟩

private theorem specializeFormula {β γ : Type*} (B : Set M)
    (φ : L.Formula β) (k : β → B ⊕ γ) :
    ∃ σ : L[[B]][[γ]].Sentence, ∀ a : γ → M,
      σ ∈ (namedTheory L B).typeOf a ↔ φ.Realize (Sum.elim Subtype.val a ∘ k) := by
  refine ⟨Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm (φ.relabel k)), fun a => ?_⟩
  rw [formula_mem_typeOf]
  unfold Formula.Realize
  rw [← BoundedFormula.realize_constantsVarsEquiv, Equiv.apply_symm_apply]
  exact Formula.realize_relabel

private theorem sameTrace {β : Type*} (φ : L.Formula (α ⊕ β)) (a : α → A)
    {b c : β → M} (h : (namedTheory L A).typeOf b = (namedTheory L A).typeOf c) :
    φ.Realize (Sum.elim (Subtype.val ∘ a) b) ↔ φ.Realize (Sum.elim (Subtype.val ∘ a) c) := by
  obtain ⟨σ,hσ⟩ := specializeFormula A φ (Sum.map a (id : β → β))
  have e (d : β → M) : Sum.elim Subtype.val d ∘ Sum.map a id = Sum.elim (Subtype.val ∘ a) d := by
    funext z
    cases z <;> rfl
  simp only [e] at hσ
  rw [← hσ, ← hσ, h]

private theorem instance_mem {n : ℕ} (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → A)
    (a : α → M) : instanceSentence φ b ∈ (namedTheory L A).typeOf a ↔
      φ.Realize (Sum.elim a (Subtype.val ∘ b)) :=
  formula_mem_typeOf.trans (realizeInst φ b a)

theorem coheir_invariant (hq : FinitelySatisfiedIn A q)
    {n : ℕ} (φ : L.Formula (α ⊕ Fin n)) (b c : Fin n → M)
    (h : (namedTheory L A).typeOf b = (namedTheory L A).typeOf c) :
    (instanceSentence φ (fun j => (⟨b j, Set.mem_univ _⟩ : (Set.univ : Set M))) ∈ q ↔
     instanceSentence φ (fun j => (⟨c j, Set.mem_univ _⟩ : (Set.univ : Set M))) ∈ q) := by
  apply hq.trace_congr
  intro a
  dsimp only
  rw [instance_mem, instance_mem]
  exact sameTrace φ a h

private theorem not_dividing_of_trace {κ : Cardinal.{w}} {n : ℕ}
    {φ : L.Formula (α ⊕ Fin n)} {b : Fin n → M}
    (a : α → A) (ha : φ.Realize (Sum.elim (Subtype.val ∘ a) b)) :
    ¬ DividesOver L κ A φ b := by
  rintro ⟨I,_,_,_,s,i,_,rfl,hs,k,_,hk⟩
  let j : Fin k ↪ I := (⟨Fin.val, Fin.val_injective⟩ : Fin k ↪ ℕ).trans (Infinite.natEmbedding I)
  refine hk j j.injective ⟨Subtype.val ∘ a, fun r => ?_⟩
  apply (sameTrace φ a (b := s i) (c := s (j r)) ?_).mp ha
  have mono (z : I) : StrictMono (fun _ : Fin 1 => z) := fun x y h => ((ne_of_lt h) (Subsingleton.elim x y)).elim
  have h := hs 1 _ _ (mono i) (mono (j r))
  refine SetLike.ext fun σ => ?_
  let ψ := (Formula.equivSentence.symm σ).relabel (fun l => ((0 : Fin 1), l))
  have e (d : I) : σ ∈ (namedTheory L A).typeOf (s d) ↔
      Formula.equivSentence ψ ∈ (namedTheory L A).typeOf (subtuple s (fun _ : Fin 1 => d)) := by
    rw [mem_typeOf, formula_mem_typeOf, Formula.realize_relabel]
    rfl
  rw [e, e, h]

theorem coheir_nonforking (hq : FinitelySatisfiedIn A q) (κ : Cardinal.{w}) :
    ¬ TypeForksOver L κ A q := by
  classical
  rintro ⟨n,φ,b,hφ,d,m,ψ,c,hd,he⟩
  obtain ⟨a,ha⟩ := hq {instanceSentence φ b} (by simp only [Finset.coe_singleton, Set.singleton_subset_iff]; exact hφ)
  obtain ⟨i,hi⟩ := he (Subtype.val ∘ a) ((instance_mem φ b _).mp (ha _ (by simp)))
  exact not_dividing_of_trace a hi (hd i)

-- An instance over B can be tested on a restriction. Its trace on A
-- is computed by evaluating the original formula at tuples in A.
private theorem restriction_test {β : Type*} (hq : FinitelySatisfiedIn A q)
    (φ : L.Formula β) {B C : Set M} (k : β → B ⊕ α) (l : β → C ⊕ α)
    {b c : α → M}
    (hb : (namedTheory L B).typeOf b = restrictParameters (Set.subset_univ _) q)
    (hc : (namedTheory L C).typeOf c = restrictParameters (Set.subset_univ _) q)
    (he : ∀ a : α → A,
      φ.Realize (Sum.elim Subtype.val (Subtype.val ∘ a) ∘ k) ↔
      φ.Realize (Sum.elim Subtype.val (Subtype.val ∘ a) ∘ l)) :
    φ.Realize (Sum.elim Subtype.val b ∘ k) ↔ φ.Realize (Sum.elim Subtype.val c ∘ l) := by
  obtain ⟨σ,hσ⟩ := specializeFormula B φ k
  obtain ⟨τ,hτ⟩ := specializeFormula C φ l
  rw [← hσ, ← hτ, hb, hc]
  let g (D : Set M) := (L.lhomWithConstantsMap (Set.inclusion (Set.subset_univ D))).addConstants α
  change (g B).onSentence σ ∈ q ↔ (g C).onSentence τ ∈ q
  apply hq.trace_congr
  intro a
  let r := (namedTheory L (Set.univ : Set M)).typeOf (Subtype.val ∘ a)
  change σ ∈ restrictParameters (Set.subset_univ B) r ↔ τ ∈ restrictParameters (Set.subset_univ C) r
  unfold r
  rw [restrict_realized, restrict_realized, hσ, hτ]
  exact he a

theorem coheir_indiscernible (hq : FinitelySatisfiedIn A q)
    {I : Type i} [LinearOrder I] (s : I → α → M)
    (hs : ∀ j, (namedTheory L (A ∪ ⋃ k < j, Set.range (s k))).typeOf (s j) =
      restrictParameters (Set.subset_univ _) q) : IsIndiscernibleOver L A s := by
  intro n
  induction n with
  | zero =>
    intro x y _ _
    rw [Subsingleton.elim x y]
  | succ n ih =>
    intro x y hx hy
    have prev := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      (hx.comp (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h))
      (hy.comp (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h))
    refine SetLike.ext fun σ => ?_
    rw [mem_typeOf, mem_typeOf]
    unfold Formula.Realize
    rw [← BoundedFormula.realize_constantsVarsEquiv, ← BoundedFormula.realize_constantsVarsEquiv
      (v := subtuple s y)]
    let φ : L.Formula (A ⊕ (Fin (n+1) × α)) :=
      BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
    let B (z : Fin (n+1) → I) := A ∪ ⋃ j < z (Fin.last n), Set.range (s j)
    let k (z : Fin (n+1) → I) (hz : StrictMono z) : A ⊕ (Fin (n+1) × α) → B z ⊕ α :=
      Sum.elim (fun a => Sum.inl ⟨a.val, Or.inl a.property⟩) (fun p =>
        Fin.lastCases (motive := fun _ => B z ⊕ α) (Sum.inr p.2)
          (fun r => Sum.inl ⟨s (z r.castSucc) p.2, Or.inr
            (Set.mem_iUnion₂.mpr ⟨z r.castSucc, hz (Fin.castSucc_lt_last r), p.2, rfl⟩)⟩) p.1)
    have e (z : Fin (n+1) → I) (hz : StrictMono z) :
        Sum.elim (fun a : A => (L.con a : M)) (subtuple s z) =
          Sum.elim Subtype.val (s (z (Fin.last n))) ∘ k z hz := by
      funext p
      rcases p with a|⟨r,j⟩
      · rfl
      induction r using Fin.lastCases <;> simp [k, subtuple]
    rw [e x hx, e y hy]
    apply restriction_test hq φ (k x hx) (k y hy) (hs _) (hs _)
    intro a
    let l : A ⊕ (Fin (n+1) × α) → A ⊕ (Fin n × α) :=
      Sum.elim Sum.inl (fun p => Fin.lastCases (motive := fun _ => A ⊕ (Fin n × α))
        (Sum.inl (a p.2)) (fun r => Sum.inr (r,p.2)) p.1)
    have d (z : Fin (n+1) → I) (hz : StrictMono z) :
        Sum.elim Subtype.val (Subtype.val ∘ a) ∘ k z hz =
          Sum.elim Subtype.val (subtuple s (z ∘ Fin.castSucc)) ∘ l := by
      funext p
      rcases p with b|⟨r,j⟩
      · rfl
      induction r using Fin.lastCases <;> simp [k,l,subtuple]
    obtain ⟨τ,hτ⟩ := specializeFormula A φ l
    rw [d x hx, d y hy, ← hτ, ← hτ, prev]

end JointFoundations.FND03
