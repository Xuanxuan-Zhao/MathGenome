import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ForcingSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Forcing Core.Atomic Core.ForcingSyntax Core.Names
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private app appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open NameProof
open private nameCode nameReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

theorem parseCorrect : Specs.JointFoundations.FND02.parseCorrect_type.{w} := by
  intro M E α n t v b
  let _ := interpret E
  have term {β : Type} (s : β → M) (t : L.Term β) : s (slot t) = t.realize s := by
    cases t with
    | var => rfl
    | func f => exact nomatch f
  induction t with
  | falsum => rfl
  | equal => simp only [parse, ForcingSyntax.truth, BoundedFormula.Realize, term]
  | rel r ts =>
    simp only [parse, ForcingSyntax.truth, term]
    rfl
  | imp t u ht hu =>
    simp only [parse, ForcingSyntax.truth, ht, hu, BoundedFormula.realize_imp]
    exact ⟨fun h a => Classical.byContradiction fun b => h ⟨a,b⟩,fun h a => a.2 (h a.1)⟩
  | all t ht =>
    simp only [parse, ForcingSyntax.truth, ht, BoundedFormula.realize_all, not_exists, not_not]

private theorem mkGood {M : Type w} {E : M → M → Prop} {P R : M}
    (h : isPreorder E P R) (F : M → Prop)
    (m : ∀ p q, E p P → E q P → stronger E R q p → F p → F q)
    (reg : ∀ p, E p P → denseAt E P R F p → F p) : good E P R F := by
  have refl := h.2.2.1
  refine ⟨m,fun p hp => ⟨reg p hp,fun f q hq k => ⟨q,hq,refl q hq,m p q hp hq k f⟩⟩,?_⟩
  intro p hp
  by_cases a : ∃ q, E q P ∧ stronger E R q p ∧ F q
  · obtain ⟨q,hq,k,f⟩ := a
    exact ⟨q,hq,k,.inl f⟩
  exact ⟨p,hp,refl p hp,.inr fun q hq k f => a ⟨q,hq,k,f⟩⟩

theorem forcingLaws : Specs.JointFoundations.FND02.forcingLaws_type.{w} := by
  intro M _ E P R h C hm he A α n v t b
  have refl := h.2.2.1
  have tr := h.2.2.2
  induction t with
  | bot =>
    refine mkGood h _ (fun _ _ _ _ _ f => f) ?_
    intro p hp d
    obtain ⟨_,_,_,f⟩ := d p hp (refl p hp)
    exact f
  | equal x y =>
    have a := (he (Sum.elim v b x) (Sum.elim v b y)).2
    exact mkGood h _ a.1 (fun p hp => (a.2 p hp).mp)
  | member x y =>
    have a := (hm (Sum.elim v b x) (Sum.elim v b y)).2
    exact mkGood h _ a.1 (fun p hp => (a.2 p hp).mp)
  | neg t ih =>
    apply mkGood h
    · intro p q hp hq k f r hr l
      exact f r hr (tr r q p hr hq hp l k)
    intro p hp d q hq k f
    obtain ⟨r,hr,l,g⟩ := d q hq k
    exact g r hr (refl r hr) ((ih b).1 q r hq hr l f)
  | conj t u ht hu =>
    apply mkGood h
    · intro p q hp hq k f
      exact ⟨(ht b).1 p q hp hq k f.1,(hu b).1 p q hp hq k f.2⟩
    intro p hp d
    refine ⟨((ht b).2.1 p hp).mp ?_,((hu b).2.1 p hp).mp ?_⟩
    · intro q hq k
      obtain ⟨r,hr,l,f⟩ := d q hq k
      exact ⟨r,hr,l,f.1⟩
    · intro q hq k
      obtain ⟨r,hr,l,f⟩ := d q hq k
      exact ⟨r,hr,l,f.2⟩
  | ex t _ =>
    apply mkGood h
    · intro p q hp hq k f r hr l
      exact f r hr (tr r q p hr hq hp l k)
    intro p hp d q hq k
    obtain ⟨r,hr,l,f⟩ := d q hq k
    obtain ⟨s,hs,j,g⟩ := f r hr (refl r hr)
    exact ⟨s,hs,tr s r q hs hr hq j l,g⟩

namespace SyntaxProof
variable {α β γ : Type} {n : ℕ} {M : Type w} [Nonempty M] {E : M → M → Prop}
local notation "sat" => @Formula.Realize L _ (interpret E) _

private def guardSet (E : M → M → Prop) (D : Form (Option β)) (s : β → M) :=
  {x | satisfies E D (fun i => i.elim x s)}

private theorem liftGuard (D : Form (Option β)) (g : β → γ) (s : γ → M) :
    guardSet E (Formula.relabel (Option.map g) D) s = guardSet E D (s ∘ g) := by
  let _ := interpret E
  ext x
  simp only [guardSet, Set.mem_ofPred_eq, Core.satisfies, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

private def Defines (C : Atomic.Codes) (t : Tree α n) :=
  ∀ {β : Type} (P R p : β) (D : Form (Option β)) (v : α → β) (b : Fin n → β),
    ∃ f : Form β, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (s : β → M),
      @Formula.Realize L M (interpret E) β f s ↔
      forces E C (s P) (s R) (guardSet E D s) (s ∘ v) t (s ∘ b) (s p)

private theorem nameAt (P x : β) (s : β → M) :
    sat (app nameCode Fin.elim0 P x) s ↔ isName E (s P) (s x) := by
  rw [appReal, Subsingleton.elim (s ∘ (Fin.elim0 : Fin 0 → β)) (Fin.elim0 : Fin 0 → M)]
  exact nameReal _ _

private theorem witnesses {C : Atomic.Codes} {t : Tree α (n+1)} (h : Defines.{w} C t)
    (P R p : β) (D : Form (Option β)) (v : α → β) (b : Fin n → β) :
    ∃ f : Form β, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (s : β → M),
      @Formula.Realize L M (interpret E) β f s ↔ ∃ x, isName E (s P) x ∧
        x ∈ guardSet E D s ∧ forces E C (s P) (s R) (guardSet E D s)
          (s ∘ v) t (Fin.snoc (s ∘ b) x) (s p) := by
  obtain ⟨f,hf⟩ := h (some P) (some R) (some p) (Formula.relabel (Option.map some) D)
    (some ∘ v) (Fin.snoc (some ∘ b) none)
  refine ⟨exist (app nameCode Fin.elim0 (some P) none ⊓ (D ⊓ f)),?_⟩
  intro M _ E s
  let _ := interpret E
  simp only [existClause, Formula.realize_inf, nameAt, hf, liftGuard, Fin.comp_snoc]
  rfl

private theorem atomAt (T : Atomic.Test) (P R x y p : β) (s : β → M) :
    sat (Formula.relabel ![P,R,x,y,p] T) s ↔ test E T (s P) (s R) (s x) (s y) (s p) := by
  let _ := interpret E
  unfold test Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem defines (C : Atomic.Codes) (t : Tree α n) : Defines.{w} C t := by
  induction t with
  | bot =>
    intro β P R p D v b
    exact ⟨⊥,fun _ _ => Iff.rfl⟩
  | equal x y =>
    intro β P R p D v b
    refine ⟨Formula.relabel ![P,R,Sum.elim v b x,Sum.elim v b y,p] C.equal,?_⟩
    intro M _ E s
    rw [atomAt]
    cases x <;> cases y <;> rfl
  | member x y =>
    intro β P R p D v b
    refine ⟨Formula.relabel ![P,R,Sum.elim v b x,Sum.elim v b y,p] C.member,?_⟩
    intro M _ E s
    rw [atomAt]
    cases x <;> cases y <;> rfl
  | conj t u ht hu =>
    intro β P R p D v b
    obtain ⟨f,hf⟩ := ht P R p D v b
    obtain ⟨g,hg⟩ := hu P R p D v b
    refine ⟨f ⊓ g,?_⟩
    intro M _ E s
    let _ := interpret E
    exact (Formula.realize_inf).trans (and_congr (hf E s) (hg E s))
  | neg t ht =>
    intro β P R p D v b
    obtain ⟨f,hf⟩ := ht (some P) (some R) none (Formula.relabel (Option.map some) D)
      (some ∘ v) (some ∘ b)
    refine ⟨Core.ball P ((Core.eval (some R) none (some p)).imp f.not),?_⟩
    intro M _ E s
    let _ := interpret E
    simp only [Core.ball, univClause, Formula.realize_imp, memReal, realEval,
      Formula.realize_not, hf, liftGuard]
    rfl
  | ex t ht =>
    intro β P R p D v b
    let g : β → Option (Option β) := some ∘ some
    obtain ⟨f,hf⟩ := witnesses ht (g P) (g R) none (Formula.relabel (Option.map g) D)
      (g ∘ v) (g ∘ b)
    refine ⟨Core.ball P ((Core.eval (some R) none (some p)).imp
      (Core.bex (some P) (Core.eval (g R) none (some none) ⊓ f))),?_⟩
    intro M _ E s
    let _ := interpret E
    simp only [Core.ball, Core.bex, univClause, existClause, Formula.realize_imp,
      Formula.realize_inf, memReal, realEval, hf, liftGuard]
    rfl

end SyntaxProof
open SyntaxProof

theorem forcingFormula : Specs.JointFoundations.FND02.forcingFormula_type.{w} := by
  intro C α β n t
  exact defines.{w} C t

-- Separation has a finite parameter list even for a formula written
-- in an infinite alphabet. Keep the condition variable distinguished.
private theorem separate {M : Type w} [Nonempty M] {E : M → M → Prop}
    (H : modelsZF E) (P : M) {β : Type} (s : β → M) (f : Form (Option β))
    (F : M → Prop) (hf : ∀ p, satisfies E f (fun i => i.elim p s) ↔ F p) :
    represented E P F := by
  classical
  let _ := interpret E
  let e := Fintype.equivFin (↥f.freeVarFinset)
  let g := fun i : ↥f.freeVarFinset => i.val.map (fun _ => e i)
  let v := fun j => (e.symm j).val.elim P s
  apply cut H P F (f.restrictFreeVar g) v
  intro p
  refine Iff.trans ?_ (hf p)
  apply BoundedFormula.realize_restrictFreeVar
  intro i
  simp only [g,v]
  cases h : i.val <;> simp [Option.elim, h]

theorem forcingSets : Specs.JointFoundations.FND02.forcingSets_type.{w} := by
  intro M _ E H P R C D α n v t b
  let _ := interpret E
  let β := Option (Option (Fin D.arity ⊕ α ⊕ Fin n))
  let s : β → M := fun i => i.elim P (fun j => j.elim R (Sum.elim D.params (Sum.elim v b)))
  let k : Fin D.arity → Option β := fun i => some (some (some (.inl i)))
  let d := Formula.relabel (Option.map k) D.predicate
  let a : α → Option β := fun i => some (some (some (.inr (.inl i))))
  let z : Fin n → Option β := fun i => some (some (some (.inr (.inr i))))
  let wv := fun p : M => fun i : Option β => i.elim p s
  have hg (p : M) : guardSet E d (wv p) = classSet E D := by
    unfold d
    rw [liftGuard]
    rfl
  obtain ⟨f,hf⟩ := defines.{w} C t (some none) (some (some none)) none d a z
  obtain ⟨g,hg'⟩ := defines.{w} C (.neg t) (some none) (some (some none)) none d a z
  refine ⟨separate H P s f _ ?_,separate H P s (f ⊔ g) _ ?_,?_⟩
  · intro p
    have h := hf E (wv p)
    rw [hg] at h
    exact h
  · intro p
    have h := hf E (wv p)
    have j := hg' E (wv p)
    rw [hg] at h j
    exact Formula.realize_sup.trans (or_congr h j)
  · intro u
    obtain ⟨l,hl⟩ := witnesses (defines.{w} C u) (some none) (some (some none)) none d a z
    apply separate H P s l
    intro p
    have h := hl E (wv p)
    rw [hg] at h
    exact h

end JointFoundations.FND02
