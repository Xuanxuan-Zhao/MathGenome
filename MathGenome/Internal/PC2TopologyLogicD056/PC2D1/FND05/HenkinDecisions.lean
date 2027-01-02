import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.HenkinDecisions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace PC2D1.FND05.HenkinDecisions
open EffectiveSyntax Computable
open private restrictBack from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert
universe u v
variable {L : Language.{u,v}} (S : Signature L) (T : L.Theory)
set_option maxHeartbeats 1000000

private def close (p : NamedFormula L) : ℕ → NamedFormula L
  | 0 => p
  | n+1 => forallName n (close p n)

private theorem closeFree (p : NamedFormula L) (n i : ℕ) :
    i ∈ (close p n).freeVarFinset ↔ i ∈ p.freeVarFinset ∧ n ≤ i := by
  induction n with
  | zero => simp [close]
  | succ n ih =>
    rw [close]
    obtain ⟨a,_,e⟩ := FND04.Hilbert.onto (close p n)
    rw [← e, ← FND04.Hilbert.encAll, FND04.Hilbert.free,
      FND04.FOL.Formula.fv, Finset.mem_erase, ← FND04.Hilbert.free, e, ih]
    grind

private theorem closeTruth (p : NamedFormula L) (M : Model T) (n : ℕ) (ρ : ℕ → M) :
    (close p n).Realize ρ ↔ ∀ σ : ℕ → M, (∀ i, n ≤ i → σ i = ρ i) → p.Realize σ := by
  induction n generalizing ρ with
  | zero =>
    rw [close]
    exact ⟨fun h σ e => (show σ = ρ from funext fun i => e i (by omega)).symm ▸ h,
      fun h => h ρ fun _ _ => rfl⟩
  | succ n ih =>
    rw [close,forallName,allName]
    constructor
    · intro h σ e
      apply (ih _).mp (h (σ n)) σ
      intro i hi
      by_cases b : i = n
      · simp [b]
      · simpa [b] using e i (by omega)
    · intro h a
      apply (ih _).mpr
      intro σ e
      apply h σ
      intro i hi
      simpa [show i ≠ n by omega] using e i (by omega)

private theorem finiteTest (h : ConsequenceDecidable S T) :
    ∃ test : ℕ → Bool, Computable test ∧ ∀ p, test (form S p) = true ↔ Possible T p := by
  obtain ⟨d,hd,hd'⟩ := h
  obtain ⟨_,_,_,_,_,g,hg,eg⟩ := ops S
  obtain ⟨vs,_,_,ev,b,hb,eb⟩ := vars S
  let code := fun c : ℕ => Nat.rec (motive := fun _ => ℕ) (node 7 c (node 4 0 0))
    (fun i r => g (r,i)) (b [c])
  have hc : Computable code :=
    nat_rec (hb.comp (Primrec.list_cons.to_comp.comp .id (.const [])))
      (node_pr.to_comp.comp ((const 7).pair (Computable.id.pair (const (node 4 0 0)))))
      (h := fun _ p => g (p.2,p.1)) (hg.comp ((snd.comp snd).pair (fst.comp snd))).to₂
  refine ⟨fun c => !(d (code c)), Primrec.not.to_comp.comp (hd.comp hc), ?_⟩
  intro p
  let n := b [form S p]
  let q := close p.not n
  have he : code (form S p) = form S q := by
    change Nat.rec (motive := fun _ => ℕ) (form S p.not) (fun i r => g (r,i)) n =
      form S (close p.not n)
    generalize n = k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (fun r => g (r,k)) ih).trans (eg _ _)
  have empty : ∀ i, i ∉ q.freeVarFinset := by
    intro i hi
    obtain ⟨hi,hle⟩ := (closeFree _ _ _).mp hi
    have hip : i ∈ p.freeVarFinset := by simpa [BoundedFormula.not,BoundedFormula.freeVarFinset] using hi
    rw [← ev] at hip
    exact (Nat.not_lt_of_ge hle) (eb _ _ (by simp) i (List.mem_toFinset.mp hip))
  let f : q.freeVarFinset → Empty := fun i => False.elim (empty i i.property)
  let s : L.Sentence := q.restrictFreeVar f
  have es : asNamed s = q := by
    simpa [s,asNamed,Formula.relabel] using restrictBack q f
  dsimp only
  rw [he, ← es, (coding S).2.2.2.1, Bool.not_eq_true', ← Bool.not_eq_true,
    hd',(semantics.{u,v,0} L).2,Theory.models_sentence_iff]
  constructor
  · intro h
    by_contra hn
    apply h
    intro M
    let ρ : ℕ → M := fun _ => Classical.arbitrary M
    rw [← realizeAsNamed s ρ, es]
    apply (closeTruth T _ M n ρ).mpr
    intro σ _
    exact Formula.realize_not.mpr fun hp => hn ⟨M,σ,hp⟩
  · rintro ⟨M,ρ,hp⟩ h
    have hm := (realizeAsNamed s ρ).mpr (h M)
    rw [es] at hm
    exact Formula.realize_not.mp ((closeTruth T _ M n ρ).mp hm ρ (fun _ _ => rfl)) hp

private theorem agree {M : Type*} [L.Structure M] (p : NamedFormula L) {ρ σ : ℕ → M}
    (h : ∀ i ∈ p.freeVarFinset, ρ i = σ i) : p.Realize ρ ↔ p.Realize σ := by
  let v : p.freeVarFinset → M := fun i => ρ i
  exact (BoundedFormula.realize_restrictFreeVar (φ := p) (f := id) (v := v)
    (xs := default) ρ (fun _ => rfl)).symm.trans
      (BoundedFormula.realize_restrictFreeVar σ (fun i => h i i.property))

private def ax (p : NamedFormula L) (x y : ℕ) : NamedFormula L :=
  (forallName x p.not).not.imp (substName x (.var y) p)

private theorem axTruth {M : Type*} [L.Structure M] [Nonempty M] (ρ : ℕ → M)
    (p : NamedFormula L) (x y : ℕ) :
    (ax p x y).Realize ρ ↔
      ((∃ a, p.Realize (Function.update ρ x a)) → p.Realize (Function.update ρ x (ρ y))) := by
  unfold ax forallName substName
  rw [Formula.realize_imp,Formula.realize_not,allName,
    (substitution ρ _ (.var 0) p).2]
  have e : (fun i => (Function.update (Term.var : ℕ → NamedTerm L) x (.var y) i).realize ρ) =
      Function.update ρ x (ρ y) := by
    funext i
    by_cases h : i = x <;> simp [h]
  simp only [e,Formula.realize_not,not_forall,not_not]

private theorem extend (q p : NamedFormula L) (x y : ℕ)
    (hq : y ∉ q.freeVarFinset) (hp : y ∉ p.freeVarFinset) (h : Possible T q) :
    Possible T (q ⊓ ax p x y) := by
  obtain ⟨M,ρ,hρ⟩ := h
  by_cases a : ∃ m, p.Realize (Function.update ρ x m)
  · obtain ⟨m,hm⟩ := a
    refine ⟨M,Function.update ρ y m, Formula.realize_inf.mpr ⟨(agree q ?_).mp hρ,
      (axTruth _ _ _ _).mpr fun _ => (agree p ?_).mp hm⟩⟩
    · intro i hi
      simp [show i ≠ y from fun e => hq (e ▸ hi)]
    · intro i hi
      have ne : i ≠ y := fun e => hp (e ▸ hi)
      by_cases e : i = x <;> simp [e,ne]
  · exact ⟨M,ρ,Formula.realize_inf.mpr ⟨hρ,(axTruth _ _ _ _).mpr fun b => (a b).elim⟩⟩

private structure Procedures (S : Signature L) (T : L.Theory) where
  test : ℕ → Bool
  ct : Computable test
  et : ∀ p, test (form S p) = true ↔ Possible T p
  valid : ℕ → Bool
  cv : Computable valid
  ev : ∀ c, valid c = true ↔ c ∈ Set.range (form S)
  fresh : List ℕ → ℕ
  cf : Computable fresh
  ef : ∀ l p, form S p ∈ l → fresh l ∉ p.freeVarFinset

variable {S T} (D : Procedures S T)
noncomputable section
private def readForm (c : ℕ) : NamedFormula L :=
  if D.valid c then Function.invFun (form S) c else ⊥

private theorem read_ok (p : NamedFormula L) : readForm D (form S p) = p := by
  unfold readForm
  rw [ite_eq_left ((D.ev _).mpr ⟨p,rfl⟩),Function.leftInverse_invFun (coding S).2.1 p]

private theorem read_comp : Computable (fun c => form S (readForm D c)) := by
  apply (Computable.cond D.cv .id (.const (form S ⊥))).of_eq
  intro c
  unfold readForm
  by_cases h : D.valid c = true
  · obtain ⟨p,rfl⟩ := (D.ev _).mp h
    simp [h, Function.leftInverse_invFun (coding S).2.1 p]
  · simp [Bool.eq_false_iff.mpr h]

private def select (q p : NamedFormula L) : NamedFormula L :=
  if D.test (form S (q ⊓ p)) then q ⊓ p else q ⊓ p.not

private def advance (i : ℕ) (q : NamedFormula L) : NamedFormula L :=
  let p := readForm D i.unpair.1
  let r := select D q p
  r ⊓ ax p i.unpair.2 (D.fresh [form S r, form S p])

private def stage : ℕ → NamedFormula L
  | 0 => ⊤
  | i+1 => advance D i (stage i)

private theorem consistent (h : ¬ Hilbert.Proves T ⊥) (n) : Possible T (stage D n) := by
  induction n with
  | zero =>
    rw [(semantics.{u,v,0} L).2,Theory.models_sentence_iff,not_forall] at h
    obtain ⟨M,_⟩ := h
    exact ⟨M,fun _ => Classical.arbitrary M,Formula.realize_top.mpr trivial⟩
  | succ i ih =>
    rw [stage]
    unfold advance
    apply extend
    · exact D.ef _ _ (by simp)
    · exact D.ef _ _ (by simp)
    · unfold select
      split
      · exact (D.et _).mp ‹_›
      · rename_i hn
        obtain ⟨M,ρ,hρ⟩ := ih
        exact ⟨M,ρ,Formula.realize_inf.mpr ⟨hρ,Formula.realize_not.mpr fun hp =>
          hn ((D.et _).mpr ⟨M,ρ,Formula.realize_inf.mpr ⟨hρ,hp⟩⟩)⟩⟩

private def arrow (a b : ℕ) := node 7 a b
private def negC (a : ℕ) := arrow a (node 4 0 0)
private def conjC (a b : ℕ) := negC (arrow a (negC b))

private theorem arrowC : Computable₂ arrow :=
  (node_pr.to_comp.comp ((const 7).pair Computable.id)).to₂
private theorem negComp : Computable negC := arrowC.comp .id (.const _)
private theorem conjComp : Computable₂ conjC :=
  (negComp.comp (arrowC.comp fst (negComp.comp snd))).to₂

private theorem stage_comp : Computable (fun i => form S (stage D i)) := by
  obtain ⟨s,hs,_,_,es,g,hg,eg⟩ := ops S
  let p := fun a : ℕ × ℕ => form S (readForm D a.1.unpair.1)
  let r := fun a : ℕ × ℕ => bif D.test (conjC a.2 (p a)) then conjC a.2 (p a)
    else conjC a.2 (negC (p a))
  let x := fun a : ℕ × ℕ => a.1.unpair.2
  let y := fun a => D.fresh [r a,p a]
  let step := fun a => conjC (r a) (arrow (negC (g (negC (p a),x a))) (s (p a,x a,free (y a))))
  have cp : Computable p := (read_comp D).comp (fst.comp (unpair.comp fst))
  have cx : Computable x := snd.comp (unpair.comp fst)
  have cr : Computable r := cond (D.ct.comp (conjComp.comp snd cp)) (conjComp.comp snd cp)
    (conjComp.comp snd (negComp.comp cp))
  have cy : Computable y := D.cf.comp (Primrec.list_cons.to_comp.comp cr
    (Primrec.list_cons.to_comp.comp cp (.const [])))
  have cs : Computable step := conjComp.comp cr (arrowC.comp
    (negComp.comp (hg.comp ((negComp.comp cp).pair cx)))
    (hs.comp (cp.pair (cx.pair (free_comp.comp cy)))))
  apply (Computable.nat_rec Computable.id (const (form S ⊤))
    (h := fun _ a => step a) (cs.comp snd).to₂).of_eq
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    change step (i,_) = form S (advance D i (stage D i))
    simp only [id_eq] at ih
    rw [ih]
    let b := readForm D i.unpair.1
    have er : r (i,form S (stage D i)) = form S (select D (stage D i) b) := by
      change (bif D.test (form S (stage D i ⊓ b)) then form S (stage D i ⊓ b)
        else form S (stage D i ⊓ b.not)) = _
      unfold select
      simp only [Bool.cond_eq_ite]
      split <;> rfl
    dsimp only [step,y]
    rw [er]
    change conjC _ (arrow (negC (g (form S b.not,i.unpair.2)))
      (s (form S b,i.unpair.2,free _))) = _
    rw [eg,es]
    rfl

private def answer (c : ℕ) :=
  bif D.valid c then D.test (conjC (form S (stage D (Nat.pair c 0))) c) else false

private theorem answer_comp : Computable (answer D) :=
  cond D.cv (D.ct.comp (conjComp.comp ((stage_comp D).comp
    (Primrec₂.natPair.to_comp.comp .id (.const 0))) .id)) (.const false)

private theorem earlier (M : Model T) (ρ : ℕ → M) {i n : ℕ} (le : i ≤ n)
    (h : (stage D n).Realize ρ) : (stage D i).Realize ρ := by
  induction le with
  | refl => exact h
  | step _ ih =>
    apply ih
    rw [stage,advance] at h
    have a := (Formula.realize_inf.mp h).1
    unfold select at a
    split at a <;> exact (Formula.realize_inf.mp a).1

private def turn (S : Signature L) (p : NamedFormula L) := Nat.pair (form S p) 0

private theorem correct (M : Model T) (ρ : ℕ → M) {n} (h : (stage D n).Realize ρ)
    (p : NamedFormula L) (lt : turn S p < n) :
    answer D (form S p) = true ↔ p.Realize ρ := by
  have a := earlier D M ρ (Nat.succ_le_of_lt lt) h
  rw [stage,advance] at a
  have b := (Formula.realize_inf.mp a).1
  simp only [turn,Nat.unpair_pair,read_ok,select] at b
  unfold answer
  rw [(D.ev _).mpr ⟨p,rfl⟩]
  change D.test (form S (stage D (Nat.pair (form S p) 0) ⊓ p)) = true ↔ _
  split at b
  · exact iff_of_true ‹_› (Formula.realize_inf.mp b).2
  · exact iff_of_false ‹_› (Formula.realize_not.mp (Formula.realize_inf.mp b).2)

private theorem open_fresh (M : Model T) (ρ : ℕ → M) (p : L.BoundedFormula ℕ 1)
    (x : ℕ) (hx : x ∉ p.freeVarFinset) (a : M) :
    (openName x p).Realize (Function.update ρ x a) ↔ p.Realize ρ (fun _ => a) := by
  rw [opening,Function.update_self]
  let v : p.freeVarFinset → M := fun i => ρ i
  exact (BoundedFormula.realize_restrictFreeVar (φ := p) (f := id) (v := v)
    (xs := fun _ => a) (Function.update ρ x a) (fun i => by
      have ne : i.val ≠ x := fun e => hx (e ▸ i.property)
      simp [v,ne])).symm.trans (BoundedFormula.realize_restrictFreeVar ρ (fun _ => rfl))

private theorem witnesses (h : ¬ Hilbert.Proves T ⊥) (p : L.BoundedFormula ℕ 1)
    (ha : answer D (form S p.ex) = true) : ∃ y, answer D (form S (openName y p)) = true := by
  let x := p.freeVarFinset.sup id + 1
  have hx : x ∉ p.freeVarFinset := fun e => Nat.not_succ_le_self _ (Finset.le_sup (f := id) e)
  let b := openName x p
  let i := Nat.pair (form S b) x
  let y := D.fresh [form S (select D (stage D i) b), form S b]
  let n := i + turn S p.ex + turn S (openName y p) + 1
  obtain ⟨M,ρ,hr⟩ := consistent D h n
  have a := earlier D M ρ (show i+1 ≤ n by unfold n; omega) hr
  rw [stage,advance] at a
  have w := (Formula.realize_inf.mp a).2
  simp only [i,Nat.unpair_pair,read_ok] at w
  have hw := (axTruth ρ b x y).mp w
  have he := (correct D M ρ hr p.ex (by unfold n; omega)).mp ha
  rw [Formula.Realize,BoundedFormula.realize_ex] at he
  obtain ⟨m,hm⟩ := he
  have eq : Fin.snoc (default : Fin 0 → M) m = fun _ : Fin 1 => m := by
    funext j
    rw [Subsingleton.elim (α := Fin 1) j (Fin.last 0)]
    exact Fin.snoc_last ..
  rw [eq] at hm
  have hb := hw ⟨m,(open_fresh M ρ p x hx m).mpr hm⟩
  refine ⟨y,(correct D M ρ hr _ (by unfold n; omega)).mpr ?_⟩
  exact (opening ρ y p).mpr ((open_fresh M ρ p x hx _).mp hb)

private theorem completion (h : ¬ Hilbert.Proves T ⊥) : Completion S T (answer D) := by
  refine ⟨answer_comp D,?_,?_,witnesses D h⟩
  · intro c hc
    apply (D.ev c).mp
    by_contra hn
    simp [answer,Bool.eq_false_iff.mpr hn] at hc
  · intro l
    classical
    obtain ⟨M,ρ,hr⟩ := consistent D h (l.toFinset.sup (turn S) + 1)
    exact ⟨M,ρ,fun p hp => correct D M ρ hr p
      (Nat.lt_succ_of_le (Finset.le_sup (List.mem_toFinset.mpr hp)))⟩

theorem decisions : decisionsSpec.{u,v} := by
  intro L S T h dec
  obtain ⟨t,ct,et⟩ := finiteTest S T dec
  obtain ⟨_,v,_,_,cv,_,_,ev,_⟩ := tests S
  obtain ⟨vs,_,_,e,f,cf,ef⟩ := vars S
  have fresh : ∀ l p, form S p ∈ l → f l ∉ p.freeVarFinset := by
    intro l p hp hi
    rw [← e] at hi
    exact Nat.lt_irrefl _ (ef l _ hp _ (List.mem_toFinset.mp hi))
  let D : Procedures S T := ⟨t,ct,et,v,cv,ev,f,cf,fresh⟩
  exact ⟨⟨t,ct,et⟩,answer D,completion D h⟩

end
end PC2D1.FND05.HenkinDecisions
