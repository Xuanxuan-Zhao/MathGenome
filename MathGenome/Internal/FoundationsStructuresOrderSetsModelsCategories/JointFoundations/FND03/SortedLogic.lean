import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SortedLogic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedTransport

namespace JointFoundations.FND03.Sorted
open Set
universe u v w z i k
variable {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L}
    {V : Type i} {τ : V → L.S} {Γ : List L.S}

theorem expand_iff (P : Selection L) {M : Model.{u,v,w} L} {N : Model.{u,v,z} L} (f : Map M N) :
    Embeds (M := expand P M) (N := expand P N) f ↔
      Embeds f ∧ ∀ (n : ℕ) (a : Fin n → L.S) (p : Formula L a), p ∈ P n a →
        ∀ x, Holds M p x ↔ Holds N p (fun j => f _ (x j)) := by
  constructor
  · rintro ⟨hi,hf,hr⟩
    exact ⟨⟨hi, fun F x => hf (ULift.up F) x, fun R x => hr (Sum.inl R) x⟩,
      fun n a p hp x => hr (a := a) (Sum.inr ⟨p,hp⟩) x⟩
  · rintro ⟨⟨hi,hf,hr⟩,h⟩
    refine ⟨hi, fun F x => hf F.down x, ?_⟩
    intro n a R x
    change L.Rel n a ⊕ (P n a) at R
    cases R with
    | inl r => exact hr r x
    | inr p => exact h n a p p.property x

private lemma termMap (f : Map M N) (hf : Embeds f) (x : Assignment M τ)
    {s} (t : Term L τ s) :
    f _ (eval M x t) = eval N (fun i => f _ (x i)) t := by
  induction t with
  | var => rfl
  | app F t ih => simp only [eval,hf.2.1 F,ih]

private lemma envMap (f : Map M N) (x : Assignment M τ) (y : Bound M Γ) :
    env N (τ := τ) (Γ := Γ) (fun i => f _ (x i)) (fun i => f _ (y i)) =
      fun i => f _ (env M x y i) := by funext i; cases i <;> rfl

lemma embeds_qf (f : Map M N) (hf : Embeds f) (x : Assignment M τ)
    (p : BFormula L τ Γ) (hp : QF p) (y : Bound M Γ) :
    Satisfies M x p y ↔ Satisfies N (fun i => f _ (x i)) p (fun i => f _ (y i)) := by
  induction p with
  | bot => rfl
  | eq t r =>
    simp only [Satisfies,envMap,← termMap f hf,(hf.1 _).eq_iff]
  | rel R t =>
    simp only [Satisfies,envMap,← termMap f hf]
    exact hf.2.2 _ _
  | imp p q ih ik =>
    rw [QF] at hp
    exact imp_congr (ih hp.1 y) (ik hp.2 y)
  | ex => simp [QF] at hp

section Compress
variable (M N)
private abbrev CT (L : Signature) {V : Type*} (τ : V → L.S) (Γ : List L.S) :=
  Term L (context (L := L) τ Γ)

private def SameTerm {n} (e : Fin n → V) {s} (t : CT L τ Γ s)
    (r : CT L (τ ∘ e) Γ s) :=
  ∀ (x : Assignment M τ) (y : Bound M Γ),
    eval M (env M x y) t = eval M (env M (τ := τ ∘ e) (fun j => x (e j)) y) r

private lemma termSupportAux {s} (t : CT L τ Γ s) :
    ∃ S : Set V, S.Finite ∧ ∀ {n} (e : Fin n → V), S ⊆ range e →
      ∃ r, SameTerm M e t r ∧ SameTerm N e t r := by
  induction t with
  | var j =>
    cases j with
    | inl j =>
      refine ⟨{j},finite_singleton _,fun e h => ?_⟩
      obtain ⟨k,rfl⟩ := h (mem_singleton j)
      exact ⟨Term.var (τ := context (L := L) (τ ∘ e) Γ) (Sum.inl k),fun _ _ => rfl,fun _ _ => rfl⟩
    | inr j =>
      exact ⟨∅,finite_empty,fun e _ => ⟨Term.var (τ := context (L := L) (τ ∘ e) Γ) (Sum.inr j),fun _ _ => rfl,fun _ _ => rfl⟩⟩
  | app F t ih =>
    choose S hs he using ih
    refine ⟨⋃ j, S j,finite_iUnion hs,fun e h => ?_⟩
    choose r hr hn using fun j => he j e ((subset_iUnion S j).trans h)
    refine ⟨.app F r,?_,?_⟩
    · intro x y
      simp only [eval,fun j => hr j x y]
    · intro x y
      simp only [eval,fun j => hn j x y]

private def SameForm {n} (e : Fin n → V) (p : BFormula L τ Γ)
    (q : BFormula L (τ ∘ e) Γ) :=
  ∀ (x : Assignment M τ) (y : Bound M Γ),
    Satisfies M x p y ↔ Satisfies M (fun j => x (e j)) q y

private lemma supportAux (p : BFormula L τ Γ) :
    ∃ S : Set V, S.Finite ∧ ∀ {n} (e : Fin n → V), S ⊆ range e →
      ∃ q, (QF p → QF q) ∧ SameForm M e p q ∧ SameForm N e p q := by
  induction p with
  | bot => exact ⟨∅,finite_empty,fun _ _ => ⟨.bot,id,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩
  | eq t r =>
    obtain ⟨S,hs,he⟩ := termSupportAux M N t
    obtain ⟨T,ht,hg⟩ := termSupportAux M N r
    refine ⟨S ∪ T,hs.union ht,fun e h => ?_⟩
    obtain ⟨a,ha,ka⟩ := he e (subset_union_left.trans h)
    obtain ⟨b,hb,kb⟩ := hg e (subset_union_right.trans h)
    refine ⟨.eq a b,fun _ => trivial,?_,?_⟩
    · intro x y
      rw [Satisfies,Satisfies,ha x y,hb x y]
    · intro x y
      rw [Satisfies,Satisfies,ka x y,kb x y]
  | rel R t =>
    choose S hs he using fun j => termSupportAux M N (t j)
    refine ⟨⋃ j, S j,finite_iUnion hs,fun e h => ?_⟩
    choose r hr hn using fun j => he j e ((subset_iUnion S j).trans h)
    refine ⟨.rel R r,fun _ => trivial,?_,?_⟩
    · intro x y
      simp only [Satisfies,fun j => hr j x y]
    · intro x y
      simp only [Satisfies,fun j => hn j x y]
  | imp p q ih ik =>
    obtain ⟨S,hs,he⟩ := ih
    obtain ⟨T,ht,hg⟩ := ik
    refine ⟨S ∪ T,hs.union ht,fun e h => ?_⟩
    obtain ⟨a,qa,ha,ka⟩ := he e (subset_union_left.trans h)
    obtain ⟨b,qb,hb,kb⟩ := hg e (subset_union_right.trans h)
    refine ⟨.imp a b,?_,fun x y => imp_congr (ha x y) (hb x y),
      fun x y => imp_congr (ka x y) (kb x y)⟩
    simp only [QF]
    exact And.imp qa qb
  | ex s p ih =>
    obtain ⟨S,hs,he⟩ := ih
    refine ⟨S,hs,fun e h => ?_⟩
    obtain ⟨q,_,ha,ka⟩ := he e h
    refine ⟨.ex s q,by simp [QF],?_,?_⟩
    · intro x y
      rw [Satisfies,Satisfies]
      exact exists_congr fun _ => ha x _
    · intro x y
      rw [Satisfies,Satisfies]
      exact exists_congr fun _ => ka x _

lemma compressFormula (p : Formula L τ) :
    ∃ (n : ℕ) (e : Fin n → V) (q : Formula L (τ ∘ e)), Function.Injective e ∧
      (QF p → QF q) ∧ (∀ x, Holds M p x ↔ Holds M q (fun j => x (e j))) ∧
      (∀ x, Holds N p x ↔ Holds N q (fun j => x (e j))) := by
  obtain ⟨S,hS,h⟩ := supportAux M N p
  have := hS.fintype
  let d := (Fintype.equivFin S).symm
  let e := fun j => (d j).val
  obtain ⟨q,hq,hm,hn⟩ := h e (fun i hi => ⟨d.symm ⟨i,hi⟩, by simp [e]⟩)
  exact ⟨_,e,q,Subtype.val_injective.comp d.injective,hq,fun x => hm x _,fun x => hn x _⟩
end Compress

private abbrev nt (M : Model L) (s : L.S) (x : M.D s) :
    CT L (fun j : Element M => j.1) [] s :=
  Term.var (τ := context (L := L) (fun j : Element M => j.1) []) (Sum.inl ⟨s,x⟩)

lemma ofAtomicDiagram (f : Map M N)
    (h : QFAgree (M := M) (N := N) (τ := fun j : Element M => j.1)
      (names M) (fun j => f _ j.2)) : Embeds f := by
  refine ⟨?_,?_,?_⟩
  · intro s x y e
    exact (h (.eq (nt M s x) (nt M s y)) trivial).mpr e
  · intro n a s F x
    exact (h (.eq (nt M s (M.func F x)) (.app F (fun j => nt M _ (x j)))) trivial).mp rfl
  · intro n a R x
    exact h (.rel R (fun j => nt M _ (x j))) trivial

theorem pureExpansion (f : Map M N) :
    Embeds (M := expand (fun _ _ => Set.univ) M)
      (N := expand (fun _ _ => Set.univ) N) f ↔ Elementary f := by
  rw [expand_iff]
  constructor
  · intro h p
    obtain ⟨n,e,q,_,_,hm,hn⟩ := compressFormula M N p
    exact (hm _).trans ((h.2 n _ q trivial (fun j => (e j).2)).trans (hn (fun x => f _ x.2)).symm)
  · intro h
    exact ⟨ofAtomicDiagram f (fun p _ => h p),
      fun _ _ p _ x => elementary_apply f h x p⟩

private lemma models_of_elementary {T : Theory L} {f : Map M N} (h : Elementary f)
    (hm : Models M T) : Models N T := by
  intro p hp
  have he := (elementary_apply f h (τ := fun x : Empty => x.elim)
    (fun x => x.elim) p).mp (hm p hp)
  exact (show (fun x : Empty => f (Empty.elim x) (Empty.elim x)) =
    (fun x : Empty => (Empty.elim x : N.D (Empty.elim x))) by funext x; cases x) ▸ he

private lemma qfNeg {p : Formula L τ} (h : QF p) : QF p.neg := by
  simp [BFormula.neg,QF,h]

private lemma conjunction (S : Set (Formula L τ)) (hs : S.Finite) (h : ∀ p ∈ S, QF p) :
    ∃ q : Formula L τ, QF q ∧ ∀ (A : Model.{u,v,w} L) x,
      Holds A q x ↔ ∀ p ∈ S, Holds A p x := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨.top,qfNeg trivial,fun _ _ => iff_of_true (fun e => e) (by simp)⟩
  | @insert p S _ _ ih =>
    obtain ⟨q,hq,he⟩ := ih (fun r hr => h r (mem_insert_of_mem _ hr))
    refine ⟨p.conj q,qfNeg ?_,?_⟩
    · rw [QF]
      exact ⟨h _ (mem_insert ..),qfNeg hq⟩
    · intro A x
      rw [holds_conj,he,forall_mem_insert]

section QE

private def weakenSentence (τ : V → L.S) (p : Sentence L) : Formula L τ :=
  reindex ⟨Empty.elim,fun x => x.elim⟩ p

private lemma weaken_iff (p : Sentence L) (x : Assignment M τ) :
    Holds M (weakenSentence τ p) x ↔ Holds M p (fun j => j.elim) :=
  reindex_holds _ _ _ _ (fun j => j.elim)

variable {n : ℕ} {a : Fin n → L.S}

private lemma finiteEntails (T : Theory L) (S : Set (Formula L a)) (p : Formula L a)
    (h : ∀ (A : Model.{u,v,max u v w} L), Models A T → ∀ x,
      (∀ r ∈ S, Holds A r x) → Holds A p x) :
    ∃ D : Set (Formula L a), D.Finite ∧ D ⊆ S ∧
      ∀ (A : Model.{u,v,max u v w} L), Models A T → ∀ x,
        (∀ r ∈ D, Holds A r x) → Holds A p x := by
  classical
  by_contra hn
  let U := insert p.neg (weakenSentence a '' T ∪ S)
  have fin (q : Set (Formula L a)) (hq : q.Finite) (hu : q ⊆ U) :
      ∃ (A : Model.{u,v,max u v w} L) (x : Assignment A a), ∀ r ∈ q, Holds A r x := by
    by_contra he
    refine hn ⟨q ∩ S,hq.inter_of_left _,inter_subset_right,?_⟩
    intro A hA x hx
    by_contra hp
    refine he ⟨A,x,?_⟩
    intro r hr
    rcases hu hr with e | ⟨t,ht,e⟩ | hs
    · subst r
      exact (holds_neg _ _).mpr hp
    · subst r
      exact (weaken_iff _ _).mpr (hA _ ht)
    · exact hx r ⟨hr,hs⟩
  obtain ⟨A,x,hx⟩ := compact U fin
  have hA : Models A T := fun r hr =>
    (weaken_iff r x).mp (hx _ (Or.inr (Or.inl ⟨r,hr,rfl⟩)))
  exact (holds_neg _ _).mp (hx _ (mem_insert ..))
    (h A hA x (fun r hr => hx r (Or.inr (Or.inr hr))))

theorem sortedQE (T : Theory L)
    (h : ∀ (M N : Model.{u,v,max u v w} L), Models M T → Models N T →
      ∀ (n : ℕ) (a : Fin n → L.S) (x : Assignment M a) (y : Assignment N a),
        QFAgree x y → Agree x y)
    (n : ℕ) (a : Fin n → L.S) (p : Formula L a) :
    ∃ q : Formula L a, QF q ∧ ∀ (M : Model.{u,v,max u v w} L), Models M T →
        ∀ x, Holds M q x ↔ Holds M p x := by
  classical
  let S := {q : Formula L a | QF q ∧ ∀ (M : Model.{u,v,max u v w} L), Models M T →
    ∀ x, Holds M p x → Holds M q x}
  have entails (A : Model.{u,v,max u v w} L) (hA : Models A T) (x : Assignment A a)
      (hx : ∀ q ∈ S, Holds A q x) : Holds A p x := by
    by_contra hp
    let D := {q : Formula L a | QF q ∧ Holds A q x}
    have hd (B : Model.{u,v,max u v w} L) (hB : Models B T) (y : Assignment B a)
        (hy : ∀ q ∈ D, Holds B q y) : Holds B p.neg y := by
      apply (holds_neg _ _).mpr
      refine fun e => hp ((h A B hA hB n a x y ?_ p).mpr e)
      intro q hq
      refine ⟨fun h' => hy q ⟨hq,h'⟩,fun h' => ?_⟩
      by_contra hn
      exact (holds_neg _ _).mp (hy _ ⟨qfNeg hq,(holds_neg _ _).mpr hn⟩) h'
    obtain ⟨F,hF,hs,hf⟩ := finiteEntails T D p.neg hd
    obtain ⟨q,hq,he⟩ := conjunction.{u,v,max u v w} F hF (fun r hr => (hs hr).1)
    apply (holds_neg _ _).mp (hx q.neg ⟨qfNeg hq,?_⟩) ((he A x).mpr (fun r hr => (hs hr).2))
    intro B hB y hy
    exact (holds_neg _ _).mpr fun e => (holds_neg _ _).mp (hf B hB y ((he B y).mp e)) hy
  obtain ⟨F,hF,hs,hf⟩ := finiteEntails T S p entails
  obtain ⟨q,hq,he⟩ := conjunction.{u,v,max u v w} F hF (fun r hr => (hs hr).1)
  exact ⟨q,hq,fun A hA x => (he A x).trans
    ⟨hf A hA x,fun e r hr => (hs hr).2 A hA x e⟩⟩
end QE

section Witnesses
open Function
variable [DecidableEq V]

private def bindAt (j : V) (p : Formula L τ) : Formula L τ :=
  abstractOne (τ j) (reindex
    ⟨fun k => if k = j then none else some k, by
      intro k
      by_cases h : k = j
      · subst k; simp [extend]
      · simp [h,extend]⟩ p)

private lemma bindAt_iff (j : V) (p : Formula L τ) (x : Assignment M τ) :
    Holds M (bindAt j p) x ↔ ∃ b : M.D (τ j), Holds M p (update x j b) := by
  unfold bindAt
  rw [abstractOne_holds]
  apply exists_congr
  intro b
  apply reindex_holds
  intro k
  have aux {i l : Option V} (he : i = l) : HEq (push M x b i) (push M x b l) := by subst l; rfl
  by_cases h : k = j
  · subst k; rw [update_self]; exact aux (i := if j = j then none else some j) (l := none) (by simp)
  · rw [update_of_ne h]; exact aux (i := if k = j then none else some k) (l := some k) (by simp [h])

private lemma block_insert (p : Formula L τ) (B : Set V) (j : V) (x : Assignment M τ) :
    Block M p (insert j B) x ↔ ∃ b : M.D (τ j), Block M p B (update x j b) := by
  constructor
  · rintro ⟨y,h,e⟩
    refine ⟨y j,y,?_,e⟩
    intro k hk
    by_cases he : k = j
    · subst k; simp
    · rw [update_of_ne he,h k (by simp [he,hk])]
  · rintro ⟨b,y,h,e⟩
    refine ⟨y,?_,e⟩
    intro k hk
    simp only [mem_insert_iff,not_or] at hk
    rw [h k hk.2,update_of_ne hk.1]

private lemma blockFormula (M N : Model L) (p : Formula L τ) (B : Set V) (hB : B.Finite) :
    ∃ q : Formula L τ, (∀ x, Holds M q x ↔ Block M p B x) ∧
      ∀ y, Holds N q y ↔ Block N p B y := by
  classical
  induction B,hB using Set.Finite.induction_on with
  | empty =>
    refine ⟨p,?_,?_⟩ <;> intro x <;> constructor
    all_goals first
      | exact fun h => ⟨x,fun _ _ => rfl,h⟩
      | rintro ⟨y,hy,h⟩; obtain rfl : y = x := funext fun j => hy j (by simp); exact h
  | @insert j B _ _ ih =>
    obtain ⟨q,hm,hn⟩ := ih
    refine ⟨bindAt j q,?_,?_⟩
    · intro x
      rw [bindAt_iff,block_insert]
      exact exists_congr fun _ => hm _
    · intro y
      rw [bindAt_iff,block_insert]
      exact exists_congr fun _ => hn _
end Witnesses

lemma elementary_reflects {f : Map M N} (hf : Elementary f) : ReflectsBlocks f := by
  intro n a p _ B x h
  obtain ⟨q,hm,hn⟩ := blockFormula M N p B (toFinite _)
  exact (hm x).mp ((elementary_apply f hf x q).mpr ((hn _).mpr h))

lemma reflects_names {f : Map M N} (hf : ReflectsBlocks f)
    (p : Formula L τ) (hp : QF p) (B : Set V) (x : Assignment M τ)
    (h : Block N p B (fun j => f _ (x j))) : Block M p B x := by
  classical
  obtain ⟨n,e,q,hi,hq,hm,hn⟩ := compressFormula M N p
  obtain ⟨y,hy,he⟩ := h
  obtain ⟨z,hz,hqz⟩ := hf n _ q (hq hp) (e ⁻¹' B) (fun j => x (e j))
    ⟨fun j => y (e j),fun j hj => hy _ hj,(hn y).mp he⟩
  have aux (i : V) : ∃ b : M.D (τ i), (i ∉ B → b = x i) ∧
      ∀ j, ∀ h : e j = i, h ▸ (z j : M.D (τ (e j))) = b := by
    by_cases hi' : i ∈ range e
    · obtain ⟨k,rfl⟩ := hi'
      refine ⟨z k,fun h => hz k h,?_⟩
      intro j h
      obtain rfl := hi h
      rfl
    · exact ⟨x i,fun _ => rfl,fun j h => (hi' ⟨j,h⟩).elim⟩
  choose b hb heq using aux
  refine ⟨b,hb,(hm b).mpr ?_⟩
  have eq : z = fun j => b (e j) := funext fun j => heq _ j rfl
  rw [← eq]
  exact hqz

section Diagram
private abbrev both (M N : Model L) : Element M ⊕ Element N → L.S :=
  Sum.elim Sigma.fst Sigma.fst

private def leftNames (M N : Model L) :
    Ren (L := L) (fun j : Element M => j.1) (both M N) :=
  ⟨Sum.inl,fun _ => rfl⟩

private def rightNames (M N : Model L) :
    Ren (L := L) (fun j : Element N => j.1) (both M N) :=
  ⟨Sum.inr,fun _ => rfl⟩

private def named (f : Map M N) : Assignment N (both M N)
  | .inl j => f _ j.2
  | .inr j => j.2

private def ed (M N : Model L) : Set (Formula L (both M N)) :=
  reindex (leftNames M N) '' {p | Holds M p (names M)}

private def ad (f : Map M N) : Set (Formula L (both M N)) :=
  {p | QF p ∧ Holds N p (named f)}

private lemma finiteDiagram {f : Map M N} (hf : ReflectsBlocks f)
    (S : Set (Formula L (both M N))) (hs : S.Finite) (hu : S ⊆ ed M N ∪ ad f) :
    ∃ x : Assignment M (both M N), ∀ p ∈ S, Holds M p x := by
  classical
  -- Keep the same conjunction for both models, using finite induction.
  have aux (D : Set (Formula L (both M N))) (hd : D.Finite) (ha : D ⊆ ad f) :
      ∃ p : Formula L (both M N), QF p ∧ Holds N p (named f) ∧
        ∀ x, Holds M p x → ∀ q ∈ D, Holds M q x := by
    induction D, hd using Set.Finite.induction_on with
    | empty => exact ⟨.top,qfNeg trivial,fun h => h,by simp⟩
    | @insert p D _ _ ih =>
      obtain ⟨q,hq,hn,hm⟩ := ih (fun r hr => ha (mem_insert_of_mem _ hr))
      obtain ⟨hp,he⟩ := ha (mem_insert p D)
      refine ⟨p.conj q,qfNeg ?_,(holds_conj _ _ _).mpr ⟨he,hn⟩,?_⟩
      · rw [QF]; exact ⟨hp,qfNeg hq⟩
      · intro x hx
        rw [forall_mem_insert]
        exact And.imp_right (hm x) ((holds_conj _ _ _).mp hx)
  obtain ⟨p,hp,hn,hm⟩ := aux (S ∩ ad f) (hs.inter_of_left _) inter_subset_right
  let x : Assignment M (both M N) := fun j => match j with
    | .inl i => i.2
    | .inr i => Classical.choice (M.inhabitedSort i.1)
  let B : Set (Element M ⊕ Element N) := range Sum.inr
  have h : Block N p B (fun j => f _ (x j)) := by
    refine ⟨named f,?_,hn⟩
    rintro (i|i) hi
    · rfl
    · exact (hi ⟨i,rfl⟩).elim
  obtain ⟨y,hy,hey⟩ := reflects_names hf p hp B x h
  refine ⟨y,?_⟩
  intro q hq
  rcases hu hq with ⟨r,hr,rfl⟩ | ha
  · apply (reindex_holds _ _ (names M) y ?_).mpr hr
    intro j
    exact heq_of_eq (hy (.inl j) (by simp [B]))
  · exact hm y hey q ⟨hq,ha⟩

private lemma renameQF {W : Type k} {σ : W → L.S} {Δ : List L.S}
    (p : BFormula L τ Γ) (hp : QF p)
    (r : Ren (L := L) (Ctx (L := L) τ Γ) (Ctx (L := L) σ Δ)) : QF (rename p r) := by
  induction p generalizing Δ with
  | imp p q ih ik =>
    rw [QF] at hp
    rw [rename,QF]
    exact ⟨ih hp.1 _,ik hp.2 _⟩
  | ex => simp [QF] at hp
  | _ => simp [rename,QF]

theorem diagramExtension {A B : Model.{u,v,max u v w} L} (f : Map A B)
    (hf : ReflectsBlocks f) :
    ∃ (C : Model.{u,v,max u v w} L) (g : Map B C), Embeds g ∧
      Elementary (M := A) (N := C) (fun s x => g s (f s x)) := by
  obtain ⟨C,y,hy⟩ := compact (ed A B ∪ ad f) (fun S hs hu =>
    ⟨A,finiteDiagram hf S hs hu⟩)
  let d : Map A C := fun s x => y (.inl ⟨s,x⟩)
  let g : Map B C := fun s x => y (.inr ⟨s,x⟩)
  have hd : Elementary d := by
    apply (diagram d).mp
    intro p hp
    exact (reindex_holds (leftNames A B) p (fun j => d _ j.2) y (fun _ => HEq.rfl)).mp
      (hy _ (Or.inl ⟨p,hp,rfl⟩))
  have test (p : Formula L (both A B)) (hp : QF p) :
      Holds B p (named f) ↔ Holds C p y := by
    refine ⟨fun e => hy _ (Or.inr ⟨hp,e⟩),fun e => ?_⟩
    by_contra hn
    exact (holds_neg _ _).mp (hy _ (Or.inr ⟨qfNeg hp,(holds_neg _ _).mpr hn⟩)) e
  refine ⟨C,g,ofAtomicDiagram g ?_,?_⟩
  · intro p hp
    let r := rightNames A B
    exact (reindex_holds r p (names B) (named f) (fun _ => HEq.rfl)).symm.trans
      ((test (reindex r p) (renameQF p hp _)).trans
        (reindex_holds r p (fun j => g _ j.2) y (fun _ => HEq.rfl)))
  · have e : d = fun s x => g s (f s x) := by
      funext s x
      let t (j : Element A ⊕ Element B) :=
        Term.var (L := L) (τ := context (L := L) (both A B) []) (Sum.inl j)
      exact (test (.eq (t (.inl ⟨s,x⟩)) (t (.inr ⟨s,f s x⟩))) trivial).mp rfl
    rw [← e]
    exact hd
end Diagram

lemma elementary_bounded (f : Map M N) (hf : Elementary f) (p : BFormula L τ Γ)
    (x : Assignment M τ) (y : Bound M Γ) :
    Satisfies M x p y ↔ Satisfies N (fun i => f _ (x i)) p (fun i => f _ (y i)) := by
  let σ := Ctx (L := L) τ Γ
  let r : Ren (L := L) σ (Ctx (L := L) σ []) := ⟨Sum.inl,fun _ => rfl⟩
  let q : Formula L σ := rename p r
  refine (rename_sat (Δ := []) p x (env M x y) y (fun j => j.elim0) r
    (fun _ => HEq.rfl)).symm.trans ((elementary_apply f hf (env M x y) q).trans ?_)
  unfold q Holds
  apply rename_sat
  intro j
  rw [envMap]
  rfl

private lemma consMap (f : Map M N) {s} (b : M.D s) (y : Bound M Γ) :
    cons N (Γ := Γ) (f s b) (fun j => f _ (y j)) =
      fun j => f _ (cons M b y j) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

section Transfer
variable (T : Theory L)
    (H : ∀ (M N : Model.{u,v,max u v w} L), Models M T → Models N T →
      ∀ f : Map M N, Embeds f → ReflectsBlocks f)

include H in
private lemma transferSorted {A B : Model.{u,v,max u v w} L}
    (hA : Models A T) (hB : Models B T) (f : Map A B) (hf : Embeds f)
    (p : BFormula L τ Γ) (x : Assignment A τ) (y : Bound A Γ) :
    Satisfies A x p y ↔ Satisfies B (fun j => f _ (x j)) p (fun j => f _ (y j)) := by
  induction p generalizing A B with
  | imp p q ih ik => exact imp_congr (ih hA hB f hf x y) (ik hA hB f hf x y)
  | ex s p ih =>
    rw [Satisfies,Satisfies]
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨f _ b,?_⟩
      rw [consMap]
      exact (ih hA hB f hf x _).mp hb
    · rintro ⟨b,hb⟩
      obtain ⟨C,g,hg,he⟩ := diagramExtension f (H A B hA hB f hf)
      have hC := models_of_elementary he hA
      apply (elementary_bounded _ he (.ex s p) x y).mpr
      rw [Satisfies]
      refine ⟨g _ b,?_⟩
      have ht := (ih hB hC g hg (fun j => f _ (x j))
        (cons B b (fun j => f _ (y j)))).mp hb
      rw [← consMap] at ht
      exact ht
  | bot => rfl
  | eq t r => exact embeds_qf f hf x (.eq t r) trivial y
  | rel R t => exact embeds_qf f hf x (.rel R t) trivial y

theorem sortedMC :
    (∀ (M N : Model.{u,v,max u v w} L), Models M T → Models N T →
      ∀ f : Map M N, Embeds f → Elementary f) ↔
    (∀ (M N : Model.{u,v,max u v w} L), Models M T → Models N T →
      ∀ f : Map M N, Embeds f → ReflectsBlocks f) := by
  refine ⟨fun h A B ha hb f hf => elementary_reflects (h A B ha hb f hf),?_⟩
  intro h A B ha hb f hf p
  have ht := transferSorted T h ha hb f hf p (names A) (fun j => j.elim0)
  have e : (fun j : Fin ([] : List L.S).length => f (([] : List L.S).get j) (Fin.elim0 j)) =
      (fun j => (Fin.elim0 j : B.D (([] : List L.S).get j))) := by funext j; exact Fin.elim0 j
  rw [e] at ht
  exact ht
end Transfer


/-- The new predicates alone test elementarity on a pure language. -/
theorem elementary_iff_named (f : Map M N) :
    Elementary f ↔ ∀ (n : ℕ) (a : Fin n → L.S) (p : Formula L a) (x : Assignment M a),
      Holds M p x ↔ Holds N p (fun j => f _ (x j)) := by
  refine ⟨fun h _ _ p x => elementary_apply f h x p,?_⟩
  intro h p
  obtain ⟨n,e,q,_,_,hm,hn⟩ := compressFormula M N p
  exact (hm _).trans ((h n _ q (fun j => (e j).2)).trans (hn (fun x => f _ x.2)).symm)

section Axioms
private lemma closeTuple {n : ℕ} (a : Fin n → L.S) (p : Formula L a) :
    ∃ q : Sentence L, ∀ A : Model.{u,v,w} L,
      Holds A q (fun j => j.elim) ↔ ∀ x, Holds A p x := by
  induction n with
  | zero =>
    let r : Ren (L := L) a (fun j : Empty => j.elim) :=
      ⟨Fin.elim0,fun j => j.elim0⟩
    refine ⟨reindex r p,fun A => ⟨fun h x =>
      (reindex_holds r p x _ (fun j => j.elim0)).mp h,fun h => ?_⟩⟩
    exact (reindex_holds r p (fun j => j.elim0) _ (fun j => j.elim0)).mpr (h _)
  | succ n ih =>
    let b : Fin n → L.S := fun j => a j.succ
    let r : Ren (L := L) a (extend b (a 0)) :=
      ⟨Fin.cases none some,by intro j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl⟩
    obtain ⟨q,hq⟩ := ih b (abstractOne (a 0) (reindex r p).neg).neg
    refine ⟨q,fun A => (hq A).trans ?_⟩
    simp only [holds_neg,abstractOne_holds,not_exists,not_not]
    constructor
    · intro h x
      apply (reindex_holds r p x (push A (τ := b) (fun j => x j.succ) (x 0)) ?_).mp
      · exact h _ _
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    · intro h x y
      let z : Assignment A a := Fin.cases y x
      apply (reindex_holds r p z _ ?_).mpr (h z)
      intro j
      refine Fin.cases ?_ (fun k => ?_) j <;> rfl

variable (P : Selection L)

def reduct (A : Model (expanded P)) : Model L where
  D := A.D
  inhabitedSort := A.inhabitedSort
  func := fun {_ _ _} F => A.func (ULift.up F)
  rel := fun {_ _} R => A.rel (Sum.inl R)

def expandTerm : ∀ {s}, Term L τ s → Term (expanded P) τ s
  | _, .var j => .var j
  | _, .app F t => .app (ULift.up F) (fun j => expandTerm (t j))

def expandFormula : ∀ {Γ}, BFormula L τ Γ → BFormula (expanded P) τ Γ
  | _, .bot => .bot
  | _, .eq t r => .eq (expandTerm P t) (expandTerm P r)
  | _, .rel R t => .rel (Sum.inl R) (fun j => expandTerm P (t j))
  | _, .imp p q => .imp (expandFormula p) (expandFormula q)
  | _, .ex s p => .ex s (expandFormula p)

variable (A : Model.{u,max u v,w} (expanded P))

lemma expandTerm_eval (x : Assignment (reduct P A) τ) {s} (t : Term L τ s) :
    eval A x (expandTerm P t) = eval (reduct P A) x t := by
  induction t with
  | var => rfl
  | app F t ih => simp only [expandTerm,eval,ih]; rfl

private lemma evalEnv (x : Assignment (reduct P A) τ) (y : Bound (reduct P A) Γ)
    {s} (t : CT L τ Γ s) :
    eval A (env A x y) (expandTerm P t) = eval (reduct P A) (env (reduct P A) x y) t := by
  refine Eq.trans ?_ (expandTerm_eval P A (env (reduct P A) x y) t)
  exact congrArg (fun z => eval A z (expandTerm P t)) (by funext j; cases j <;> rfl)

lemma expandFormula_sat (x : Assignment (reduct P A) τ) (p : BFormula L τ Γ)
    (y : Bound (reduct P A) Γ) :
    Satisfies A x (expandFormula P p) y ↔ Satisfies (reduct P A) x p y := by
  induction p with
  | bot => rfl
  | eq t r =>
    simp only [expandFormula,Satisfies]
    rw [evalEnv P A x y t,evalEnv P A x y r]
    rfl
  | rel R t =>
    simp only [expandFormula,Satisfies]
    exact iff_of_eq (congrArg (A.rel (Sum.inl R)) (funext fun j => evalEnv P A x y (t j)))
  | imp p q ih ik => exact imp_congr (ih y) (ik y)
  | ex s p ih =>
    simp only [expandFormula,Satisfies]
    exact exists_congr fun _ => ih _

lemma expandFormula_holds (p : Formula L τ) (x : Assignment (reduct P A) τ) :
    Holds A (expandFormula P p) x ↔ Holds (reduct P A) p x :=
  expandFormula_sat P A x p _

private def namedAtom {n} {a : Fin n → L.S} (p : P n a) : Formula (expanded P) a :=
  .rel (a := a) (Sum.inr p) (fun j =>
    Term.var (τ := context (L := expanded P) a []) (Sum.inl j))

private lemma canonical_of_rel
    (h : ∀ n a (p : P n a) (x : Assignment (reduct P A) a),
      Holds A (namedAtom P p) x ↔ Holds (reduct P A) p.val x) :
    expand P (reduct P A) = A := by
  cases A with
  | mk D ne F R =>
    suffices e : @Model.rel _ (expand P (reduct P ⟨D,ne,F,R⟩)) = @R by
      exact congrArg (fun r => (⟨D,ne,F,r⟩ : Model (expanded P))) e
    funext n a r x
    change L.Rel n a ⊕ (P n a) at r
    cases r with
    | inl => rfl
    | inr p => exact propext (h n a p x).symm

/-- Every selected finite-arity definition is enforced by the universal closure
of its biconditional. Thus the canonical expansions constitute an elementary class. -/
theorem expansionTheory (T : Theory L) :
    ∃ U : Theory (expanded P), ∀ B : Model.{u,max u v,w} (expanded P),
      Models B U ↔ ∃ M : Model.{u,v,w} L, Models M T ∧ expand P M = B := by
  let U : Theory (expanded P) := {p | ∀ M : Model.{u,v,w} L, Models M T →
    Holds (expand P M) p (fun j => j.elim)}
  refine ⟨U,fun B => ⟨fun h => ⟨reduct P B,?_,canonical_of_rel P B ?_⟩,?_⟩⟩
  · intro p hp
    apply (expandFormula_holds P B p _).mp
    apply h
    intro M hm
    exact (expandFormula_holds P (expand P M) p _).mpr (hm p hp)
  · intro n a p x
    let r := namedAtom P p
    let t := expandFormula P p.val
    obtain ⟨q,hq⟩ := closeTuple.{u,max u v,w} (L := expanded P) a ((r.imp t).conj (t.imp r))
    have hU : q ∈ U := by
      intro M _
      apply (hq _).mpr
      intro y
      exact (holds_conj _ _ _).mpr
        ⟨(expandFormula_holds P (expand P M) p.val y).mpr,
          (expandFormula_holds P (expand P M) p.val y).mp⟩
    obtain ⟨h₁,h₂⟩ := (holds_conj _ _ _).mp ((hq B).mp (h _ hU) x)
    exact Iff.trans (show Holds B r x ↔ Holds B t x from ⟨h₁,h₂⟩)
      (expandFormula_holds P B p.val x)
  · rintro ⟨M,hm,rfl⟩ p hp
    exact hp M hm
end Axioms
end JointFoundations.FND03.Sorted
