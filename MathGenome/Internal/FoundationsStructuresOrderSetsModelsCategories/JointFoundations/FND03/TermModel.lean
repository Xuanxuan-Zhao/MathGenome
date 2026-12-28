import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TermModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Hilbert
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_02

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w
namespace JointFoundations.FND03.TermModel
variable {L : Language.{u,v}} {n : ℕ}
open BoundedFormula
set_option linter.unusedSectionVars false

/- A faithful auxiliary syntax with levels in ℕ. This avoids transporting
   formulas across arithmetic equalities when composing changes of scope. -/
private inductive Tree (L : Language.{u,v}) where
  | bot
  | eq (s t : L.Term (ℕ ⊕ ℕ))
  | rel {k} (R : L.Relations k) (t : Fin k → L.Term (ℕ ⊕ ℕ))
  | imp (a b : Tree L)
  | all (a : Tree L)

private abbrev U (L : Language) := L.Term (ℕ ⊕ ℕ)
variable {α β γ : Type}
private def code : ∀ {n}, L.BoundedFormula α n → (α → U L) → (Fin n → U L) → ℕ → Tree L
  | _, .falsum, _, _, _ => .bot
  | _, .equal s t, a, b, _ => .eq (s.subst (Sum.elim a b)) (t.subst (Sum.elim a b))
  | _, .rel R ts, a, b, _ => .rel R (fun i => (ts i).subst (Sum.elim a b))
  | _, .imp p q, a, b, k => .imp (code p a b k) (code q a b k)
  | _, .all p, a, b, k => .all (code p a (Fin.snoc b (.var (.inr k))) (k+1))

private theorem sr (t : L.Term α) (f : α → β) (g : β → L.Term γ) :
    (t.relabel f).subst g = t.subst (g ∘ f) := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [ih]

private theorem ss (t : L.Term α) (f : α → L.Term β) (g : β → L.Term γ) :
    (t.subst f).subst g = t.subst (fun i => (f i).subst g) := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [ih]

private theorem cr {m} (p : L.BoundedFormula α n) (g : α → β ⊕ Fin m)
    (a : β → U L) (b : Fin (m+n) → U L) (k : ℕ) :
    code (p.relabel g) a b k =
    code p (Sum.elim a (b ∘ Fin.castAdd n) ∘ g) (b ∘ Fin.natAdd m) k := by
  induction p generalizing k with
  | falsum => rfl
  | equal => simp [BoundedFormula.relabel, mapTermRel, code, sr]
  | rel => simp [BoundedFormula.relabel, mapTermRel, code, sr]
  | imp _ _ i j => simp [code, i, j]
  | @all n p ih =>
    rw [relabel_all, code, code, ih]
    congr 2
    · have e : Fin.snoc b (Term.var (.inr k)) ∘ Fin.castAdd (n+1) = b ∘ Fin.castAdd n := by
        funext i
        exact Fin.snoc_castSucc (α := fun _ => U L) _ b (Fin.castAdd n i)
      rw [e]
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp; exact Fin.snoc_castSucc (α := fun _ => U L) _ b (Fin.natAdd m j)

private theorem cs (p : L.BoundedFormula α n) (g : α → L.Term β)
    (a : β → U L) (b : Fin n → U L) (k : ℕ) :
    code (p.subst g) a b k = code p (fun i => (g i).subst a) b k := by
  have aux {m} (d : Fin m → U L) :
      (fun i => (Sum.elim (Term.relabel Sum.inl ∘ g) (Term.var ∘ Sum.inr) i).subst
        (Sum.elim a d)) = Sum.elim (fun i => (g i).subst a) d := by
    funext i
    cases i <;> simp [sr]
  induction p generalizing k with
  | falsum => rfl
  | equal => simp [BoundedFormula.subst, mapTermRel, code, ss, aux]
  | rel => simp [BoundedFormula.subst, mapTermRel, code, ss, aux]
  | imp p q i j => change Tree.imp (code (p.subst g) _ _ _) (code (q.subst g) _ _ _) = _; rw [code, i, j]
  | all p ih => change Tree.all (code (p.subst g) _ _ _) = _; rw [code, ih]

private def level (i : Fin n) : U L := .var (.inr i.val)

private theorem injTerm (f : α → ℕ) (hf : Function.Injective f) :
    Function.Injective (fun t : L.Term (α ⊕ Fin n) =>
      t.subst (Sum.elim (fun x => Term.var (.inl (f x))) level)) := by
  intro s
  induction s with
  | var x =>
    intro t h
    cases x <;> cases t <;> simp [level] at h ⊢
    all_goals rename_i y; cases y <;> simp [level] at h ⊢
    · exact hf h
    · exact Fin.ext h
  | func F ts ih =>
    intro t h
    cases t with
    | var x => cases x <;> simp [level] at h
    | func G us =>
      simp only [Term.subst] at h
      simp at h
      obtain ⟨rfl, rfl, h⟩ := h
      congr 1
      funext i
      exact ih i (congrFun (eq_of_heq h) i)

private theorem ci (f : α → ℕ) (hf : Function.Injective f) (p q : L.BoundedFormula α n)
    (h : code p (fun x => Term.var (.inl (f x))) level n =
      code q (fun x => Term.var (.inl (f x))) level n) : p = q := by
  induction p with
  | falsum => cases q <;> simp_all [code]
  | equal =>
    cases q <;> simp [code] at h
    rw [injTerm f hf h.1, injTerm f hf h.2]
  | rel R ts =>
    cases q <;> simp [code] at h
    obtain ⟨rfl, rfl, h⟩ := h
    congr 1
    funext i
    exact injTerm f hf (congrFun (eq_of_heq h) i)
  | imp _ _ i j =>
    cases q <;> simp [code] at h
    rw [i _ h.1, j _ h.2]
  | @all n p ih =>
    cases q <;> simp [code] at h
    have e : Fin.snoc (level (L := L) (n := n)) (.var (.inr n)) = level := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [level]
    rw [e] at h
    rw [ih _ h]

private theorem ct (p : L.BoundedFormula α n) (a : α ⊕ Fin n → U L) (b : Fin 0 → U L) (k : ℕ) :
    code p.toFormula a b k = code p (a ∘ Sum.inl) (a ∘ Sum.inr) k := by
  have e : Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr) = a := by funext i; cases i <;> rfl
  induction p generalizing k b with
  | falsum => rfl
  | equal => simp [Term.equal, Term.bdEqual, code, sr, e]
  | rel => simp [Relations.formula, Relations.boundedFormula, code, sr, e]
  | imp _ _ i j => simp [code, i, j, e]
  | @all n p ih =>
    rw [toFormula, code, code, cr, ih]
    · congr 2
      · funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc]
        · simp only [Function.comp_apply, Sum.elim_inr, Fin.castSucc,
            finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, Sum.elim_inl]
          rw [← Fin.castSucc]
          simp
    · funext i; cases i <;> rfl

private def op (p : L.BoundedFormula Empty 1) (x : ℕ) : NamedFormula L :=
  Formula.relabel (fun _ => x) p.toFormula

private def inst (p : L.BoundedFormula Empty 1) (t : L.Term Empty) : L.Sentence :=
  p.toFormula.subst (fun _ => t)

private theorem bindOp (p : L.BoundedFormula Empty 1) (x : ℕ) :
    forallName x (op p x) = asNamed p.all := by
  apply ci id Function.injective_id
  unfold forallName bindName op asNamed Formula.relabel
  rw [code, cr, cr, ct, cr, code]
  congr 2
  · exact Subsingleton.elim _ _
  · funext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp [Fin.snoc]

private theorem substOp (p : L.BoundedFormula Empty 1) (x : ℕ) (t : L.Term Empty) :
    substName x (t.relabel Empty.elim) (op p x) = asNamed (inst p t) := by
  apply ci id Function.injective_id
  unfold substName op asNamed inst Formula.relabel
  rw [cs, cr, cr, cs]
  congr 1
  · funext i
    simp [sr]
    congr 1

private structure Good (H : L.Theory) : Prop where
  con : Consistent H
  closed : ∀ s, Proves H s → s ∈ H
  dec : ∀ s : L.Sentence, s ∈ H ∨ s.not ∈ H
  hen : Henkin H

variable {H : L.Theory} {s t : L.Sentence}
private theorem mpH (h : Good H) (a : s.imp t ∈ H) (b : s ∈ H) : t ∈ H :=
  h.closed _ (Derives.mp (Proves.premise a) (Proves.premise b))

private theorem botH (h : Good H) : (⊥ : L.Sentence) ∉ H :=
  fun b => h.con (Proves.premise b)

private theorem impH (h : Good H) : s.imp t ∈ H ↔ (s ∈ H → t ∈ H) := by
  refine ⟨mpH h, fun a => ?_⟩
  rcases h.dec s with b|b
  · apply h.closed
    exact Derives.mp (p := asNamed t)
      ⟨HilbertTree.taut (.imp (.atom 1) (.imp (.atom 0) (.atom 1)))
        ![asNamed s, asNamed t] (fun _ y _ => y)⟩ (Proves.premise (a b))
  · apply h.closed
    exact Derives.mp (p := asNamed s.not)
      ⟨HilbertTree.taut (.imp (.imp (.atom 0) .falsum) (.imp (.atom 0) (.atom 1)))
        ![asNamed s, asNamed t] (fun _ y z => (y z).elim)⟩ (Proves.premise b)

private theorem notH (h : Good H) : s.not ∈ H ↔ s ∉ H :=
  (impH h).trans (by simp [botH h])

private theorem allH (h : Good H) (p : L.BoundedFormula Empty 1) :
    p.all ∈ H ↔ ∀ t, inst p t ∈ H := by
  constructor
  · intro a t
    apply h.closed
    unfold Proves
    rw [← substOp p 0]
    exact Derives.mp ⟨HilbertTree.inst _ _ _⟩ (bindOp p 0 ▸ Proves.premise a :
      Derives H (forallName 0 (op p 0)))
  intro a
  by_contra b
  have d : p.not.not.all ∉ H := by
    intro e
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (asNamed p.not.not.all).freeVarFinset
    let q := op p x
    have u : Derives H ((asNamed p.not.not.all).imp q.not.not) := by
      have r : Derives H ((forallName x q.not.not).imp (substName x (.var x) q.not.not)) :=
        ⟨HilbertTree.inst _ _ _⟩
      have v : substName x (.var x) q.not.not = q.not.not := by
        apply ci id Function.injective_id
        unfold substName
        rw [cs]
        congr 1
        funext i
        by_cases z : i = x <;> simp [z]
      rw [v] at r
      have j : forallName x q.not.not = asNamed p.not.not.all := bindOp p.not.not x
      rw [j] at r
      exact r
    have y : Derives H ((asNamed p.not.not.all).imp q) :=
      Derives.mp ⟨HilbertTree.taut
        (.imp (.imp (.atom 0) (.imp (.imp (.atom 1) .falsum) .falsum))
          (.imp (.atom 0) (.atom 1))) ![asNamed p.not.not.all, q]
        (fun _ r z => Classical.byContradiction (r z))⟩ u
    apply b
    apply h.closed
    unfold Proves
    rw [← bindOp p x]
    exact Derives.mp (Derives.mp ⟨HilbertTree.dist x _ q hx⟩ (y.gen x)) (Proves.premise e)
  obtain ⟨c,hc⟩ := h.hen p.not
  have r : inst p.not c.term ∈ H := mpH h hc ((notH h).mpr d)
  exact (notH h).mp (show (inst p c.term).not ∈ H from r) (a _)

private theorem namedEq (s t : L.Term Empty) :
    asNamed (s.equal t) = (s.relabel Empty.elim : NamedTerm L).equal (t.relabel Empty.elim) := by
  simp [asNamed, Formula.relabel, BoundedFormula.relabel, Term.equal, Term.bdEqual, mapTermRel]
  constructor <;> congr 1

private theorem reflH (h : Good H) (t : L.Term Empty) : EqIn H t t := by
  apply h.closed
  unfold Proves
  rw [namedEq]
  exact ⟨HilbertTree.refl _⟩

private theorem repH (h : Good H) {a b : L.Term Empty} (e : EqIn H a b)
    (p : L.Formula Unit) : p.subst (fun _ => a) ∈ H → p.subst (fun _ => b) ∈ H := by
  let q := Formula.relabel (fun _ => 0) p
  have aux (t : L.Term Empty) :
      asNamed (p.subst fun _ => t) = substName 0 (t.relabel Empty.elim) q := by
    apply ci id Function.injective_id
    unfold asNamed substName q Formula.relabel
    rw [cr, cs, cs, cr]
    congr 1
    funext i
    simp [sr]
    congr 1
  intro hp
  have d : Derives H (asNamed (a.equal b)) := Proves.premise e
  have z := Proves.premise hp
  unfold Proves at z
  rw [aux] at z
  rw [namedEq] at d
  apply h.closed
  unfold Proves
  rw [aux]
  exact Derives.mp (Derives.mp ⟨HilbertTree.replace 0 q _ _⟩ d) z

private def fixT (a : L.Term Empty) : L.Term Unit := a.relabel Empty.elim
private def fill (a : L.Term Empty) (t : L.Term Unit) := t.subst (fun _ => a)

@[simp] private theorem fillFix (a b : L.Term Empty) : fill a (fixT b) = b := by
  induction b with
  | var x => exact x.elim
  | func f ts ih => unfold fill fixT at *; simp [ih]

private theorem fillAux (a : L.Term Empty) (s : L.Term Unit) :
    (s.relabel (Sum.inl : Unit → Unit ⊕ Fin 0)).subst
      (Sum.elim (fun _ => a.relabel Sum.inl) (fun x => Term.var (Sum.inr x))) =
    (fill a s).relabel (Sum.inl : Empty → Empty ⊕ Fin 0) := by
  induction s with
  | var => rfl
  | func f ts ih => unfold fill at *; simp [ih]

private theorem repEq (h : Good H) {a b : L.Term Empty} (e : EqIn H a b)
    (s t : L.Term Unit) : EqIn H (fill a s) (fill a t) → EqIn H (fill b s) (fill b t) := by
  have r := repH h e (s.equal t)
  simpa only [EqIn, Term.equal, Term.bdEqual, BoundedFormula.subst, mapTermRel,
    Function.comp_def, fillAux] using r

private theorem symH (h : Good H) {a b : L.Term Empty} (e : EqIn H a b) : EqIn H b a := by
  have r := repEq h e (.var ()) (fixT a)
  simp only [fillFix] at r
  exact r (reflH h a)

private theorem transH (h : Good H) {a b c : L.Term Empty}
    (e : EqIn H a b) (d : EqIn H b c) : EqIn H a c := by
  have r := repEq h d (fixT a) (.var ())
  simp only [fillFix] at r
  exact r e

private theorem many (P : (Fin n → L.Term Empty) → Prop)
    (step : ∀ (s : Fin n → L.Term Empty) (i : Fin n) (b : L.Term Empty),
      EqIn H (s i) b → P s → P (Function.update s i b))
    (s t : Fin n → L.Term Empty) (e : ∀ i, EqIn H (s i) (t i)) (hs : P s) : P t := by
  let mix (S : Finset (Fin n)) := fun i => if i ∈ S then t i else s i
  have a (S : Finset (Fin n)) : P (mix S) := by
    induction S using Finset.induction_on with
    | empty => simpa [mix]
    | @insert i S hi ih =>
      have z : mix (insert i S) = Function.update (mix S) i (t i) := by
        funext j
        by_cases y : j = i <;> simp [mix, y]
      rw [z]
      exact step _ _ _ (by simpa [mix, hi] using e i) ih
  simpa [mix] using a Finset.univ

private def hole (s : Fin n → L.Term Empty) (i j : Fin n) : L.Term Unit :=
  if j = i then .var () else fixT (s j)

private theorem fillHole (s : Fin n → L.Term Empty) (i : Fin n) (b : L.Term Empty) :
    (fun j => fill b (hole s i j)) = Function.update s i b := by
  funext j
  by_cases y : j = i
  · subst j; simp [hole, fill]
  · simp [hole, y]

private theorem lawsH (h : Good H) : Laws H := by
  refine ⟨⟨reflH h, symH h, transH h⟩, ?_, ?_⟩
  · intro n f s t e
    refine many (H := H) (fun u => EqIn H (.func f s) (.func f u)) ?_ s t e (reflH h _)
    intro u i b d
    have r := repEq h d (fixT (.func f s)) (.func f (hole u i))
    have z (a : L.Term Empty) : fill a (.func f (hole u i)) =
        .func f (Function.update u i a) := congrArg (Term.func f) (fillHole u i a)
    simpa only [fillFix, z, Function.update_eq_self] using r
  · intro n R s t e
    have step (u : Fin n → L.Term Empty) (i : Fin n) (b : L.Term Empty) (d : EqIn H (u i) b) :
        R.formula u ∈ H → R.formula (Function.update u i b) ∈ H := by
      have z (a : L.Term Empty) : (R.formula (hole u i)).subst (fun _ => a) =
          R.formula (Function.update u i a) := by
        rw [← fillHole]
        simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.subst,
          mapTermRel, Function.comp_def, fillAux, id_eq]
      simpa only [z, Function.update_eq_self] using repH h d (R.formula (hole u i))
    exact ⟨many (fun u => R.formula u ∈ H) step s t e,
      many (fun u => R.formula u ∈ H) step t s (fun i => symH h (e i))⟩

private theorem kernelH (h : Good H) (s t : L.Term Empty) :
    cls H s = cls H t ↔ EqIn H s t :=
  ⟨fun e => Quotient.exact (s := ⟨EqIn H, (lawsH h).1⟩) e, Quot.sound⟩

@[instance_reducible] private noncomputable def interp (H : L.Theory) : L.Structure (Carrier H) where
  funMap f s := cls H (.func f (Quot.out ∘ s))
  RelMap R s := R.formula (Quot.out ∘ s) ∈ H

attribute [local instance] interp

private theorem funH (h : Good H) (f : L.Functions n) (s : Fin n → L.Term Empty) :
    funMap f (cls H ∘ s) = cls H (.func f s) :=
  Quot.sound ((lawsH h).2.1 f _ _ (fun i => (kernelH h _ _).mp (Quot.out_eq (cls H (s i)))))

private theorem relH (h : Good H) (R : L.Relations n) (s : Fin n → L.Term Empty) :
    RelMap R (cls H ∘ s) ↔ R.formula s ∈ H :=
  (lawsH h).2.2 R _ _ (fun i => (kernelH h _ _).mp (Quot.out_eq (cls H (s i))))

private theorem evalH (h : Good H) (t : L.Term Empty) (v : Empty → Carrier H) :
    t.realize v = cls H t := by
  induction t with
  | var x => exact x.elim
  | func f ts ih =>
    rw [Term.realize_func]
    simp_rw [ih]
    exact funH h f ts

private def depth : ∀ {n}, L.BoundedFormula α n → ℕ
  | _, .falsum | _, .equal .. | _, .rel .. => 0
  | _, .imp p q => depth p + depth q + 1
  | _, .all p => depth p + 1

private theorem depthR {m} (p : L.BoundedFormula α n) (g : α → β ⊕ Fin m) :
    depth (p.relabel g) = depth p := by
  induction p with
  | falsum | equal | rel => rfl
  | imp _ _ i j => simp [depth, i, j]
  | all _ i => simp [depth, i]

private theorem depthS (p : L.BoundedFormula α n) (g : α → L.Term β) :
    depth (p.subst g) = depth p := by
  induction p with
  | falsum | equal | rel => rfl
  | imp p q i j => exact congrArg (· + 1) (congrArg₂ Nat.add i j)
  | all _ i => exact congrArg (· + 1) i

private theorem depthT (p : L.BoundedFormula α n) :
    depth p.toFormula = depth p := by
  induction p with
  | falsum | equal | rel => rfl
  | imp _ _ i j => simp [depth, i, j]
  | all _ i => simp [depth, depthR, i]

private theorem semInst (h : Good H) (p : L.BoundedFormula Empty 1) (t : L.Term Empty) :
    Carrier H ⊨ inst p t ↔ p.Realize default (Fin.snoc default (cls H t)) := by
  unfold inst Sentence.Realize Formula.Realize
  rw [realize_subst]
  change Formula.Realize p.toFormula (fun _ => t.realize (default : Empty → Carrier H)) ↔ _
  rw [realize_toFormula, evalH h]
  apply iff_of_eq
  congr 1
  · exact Subsingleton.elim _ _

private def drop0 : Empty ⊕ Fin 0 → Empty := Sum.elim id Fin.elim0

private theorem liftDrop (t : L.Term (Empty ⊕ Fin 0)) :
    (t.relabel drop0).relabel Sum.inl = t := by
  rw [Term.relabel_relabel, show Sum.inl ∘ drop0 = id by exact Subsingleton.elim _ _,
    Term.relabel_id]

private theorem truth (h : Good H) (p : L.Sentence) : Carrier H ⊨ p ↔ p ∈ H := by
  induction p using WellFounded.induction (measure depth).wf with
  | h p ih =>
    cases p with
    | falsum => exact iff_of_false id (botH h)
    | equal s t =>
      have z : BoundedFormula.equal s t = (s.relabel drop0).equal (t.relabel drop0) := by
        simp only [Term.equal, Term.bdEqual, liftDrop]
      rw [z, Sentence.Realize, Formula.realize_equal, evalH h, evalH h]
      exact kernelH h _ _
    | rel R ts =>
      have z : BoundedFormula.rel R ts = R.formula (fun i => (ts i).relabel drop0) := by
        simp only [Relations.formula, Relations.boundedFormula, liftDrop]
      rw [z, Sentence.Realize, Formula.realize_rel]
      simp_rw [evalH h]
      exact relH h _ _
    | imp s t =>
      change (Carrier H ⊨ s → Carrier H ⊨ t) ↔ _
      rw [impH h, ih s (by change depth s < depth (s.imp t); rw [depth]; omega),
        ih t (by change depth t < depth (s.imp t); rw [depth]; omega)]
    | all p =>
      rw [allH h]
      change (∀ a : Carrier H, p.Realize default (Fin.snoc default a)) ↔ _
      have z (t : L.Term Empty) := (semInst h p t).symm.trans (ih (inst p t) (by
        change depth (inst p t) < depth p.all
        simp [inst, depthS, depthT, depth]))
      refine ⟨fun y t => (z t).mp (y _), fun y a => ?_⟩
      obtain ⟨t,rfl⟩ := Quot.exists_rep a
      exact (z t).mpr (y t)

private theorem correctH (h : Good H) : Correct.{u,v,w} H := by
  refine ⟨kernelH h, funH h, relH h, fun t => evalH h t _, ?_, truth h, ?_⟩
  · intro a
    obtain ⟨t,rfl⟩ := Quot.exists_rep a
    exact ⟨t, evalH h t _⟩
  · intro α p σ
    rw [← truth h, Sentence.Realize, Formula.Realize, Formula.Realize, realize_subst]
    simp_rw [evalH h]
    rfl

end JointFoundations.FND03.TermModel

namespace JointFoundations.FND03
open TermModel

/-- The closed-term model of a consistent, deductively closed,
sentence-deciding Henkin theory. -/
theorem termModel {L : Language.{u,v}} (H : L.Theory) (hc : Consistent H)
    (hd : ∀ s, Proves H s → s ∈ H)
    (he : ∀ s : L.Sentence, s ∈ H ∨ s.not ∈ H)
    (hw : Henkin H) (ht : Nonempty (L.Term Empty)) :
    Laws H ∧ Nonempty (Carrier H) ∧ ∃ _ : L.Structure (Carrier H), Correct.{u,v,w} H := by
  have h : Good H := ⟨hc, hd, he, hw⟩
  exact ⟨lawsH h, ht.map (cls H), interp H, correctH h⟩

end JointFoundations.FND03
