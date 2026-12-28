import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Hilbert
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Deduction

open FirstOrder FirstOrder.Language
universe u v w z
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {T : L.Theory} {p q r : NamedFormula L}
open PropPattern

private theorem taut3 (a : PropPattern 3) (h : ∀ v, a.eval v)
    (p q r : NamedFormula L) : Derives T (a.instantiate ![p,q,r]) :=
  ⟨.taut a _ h⟩

theorem Derives.weaken (h : Derives T q) (p : NamedFormula L) : Derives T (p.imp q) := by
  have d : Derives T (q.imp (p.imp q)) :=
    taut3 (.imp (.atom 1) (.imp (.atom 0) (.atom 1))) (fun _ h _ => h) p q q
  exact d.mp h

theorem Derives.compose (h : Derives T (p.imp q)) (g : Derives T (q.imp r)) :
    Derives T (p.imp r) := by
  have d : Derives T ((p.imp q).imp ((q.imp r).imp (p.imp r))) :=
    taut3 (.imp (.imp (.atom 0) (.atom 1)) (.imp (.imp (.atom 1) (.atom 2))
      (.imp (.atom 0) (.atom 2)))) (fun _ a b c => b (a c)) p q r
  exact (d.mp h).mp g

private theorem avoids {α : Type z} {m n : ℕ} (x : ℕ)
    (g : α → ℕ ⊕ Fin m) (hg : ∀ y, g y ≠ Sum.inl x) (a : L.BoundedFormula α n) :
    x ∉ (a.relabel g).freeVarFinset := by
  have ht : ∀ {k} (t : L.Term (α ⊕ Fin k)),
      x ∉ (t.relabel (BoundedFormula.relabelAux g k)).varFinsetLeft := by
    intro k t
    induction t with
    | var y =>
      cases y with
      | inr i => simp [BoundedFormula.relabelAux]
      | inl y =>
        specialize hg y
        cases h : g y <;> simp [BoundedFormula.relabelAux, h] at *
        exact Ne.symm hg
    | func _ _ ih => simp [ih]
  induction a with
  | falsum => simp
  | equal => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, ht]
  | rel => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, ht]
  | imp _ _ ih jh => simp [ih,jh]
  | all _ ih => simp [ih]

theorem deduction (s : L.Sentence) {p : NamedFormula L}
    (h : Derives (insert s T) p) : Derives T ((asNamed s).imp p) := by
  obtain ⟨d⟩ := h
  induction d with
  | premise t ht =>
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact taut3 (.imp (.atom 0) (.atom 0)) (fun _ a => a) (asNamed t) ⊥ ⊥
    · exact Derives.weaken ⟨.premise t ht⟩ _
  | taut a f h => exact Derives.weaken ⟨.taut a f h⟩ _
  | inst x a t => exact Derives.weaken ⟨.inst x a t⟩ _
  | dist x a b h => exact Derives.weaken ⟨.dist x a b h⟩ _
  | refl t => exact Derives.weaken ⟨.refl t⟩ _
  | replace x a t u => exact Derives.weaken ⟨.replace x a t u⟩ _
  | @mp a b _ _ ih jh =>
    have m : Derives T (((asNamed s).imp (a.imp b)).imp
        (((asNamed s).imp a).imp ((asNamed s).imp b))) :=
      taut3 (.imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
        (.imp (.imp (.atom 0) (.atom 1)) (.imp (.atom 0) (.atom 2))))
        (fun _ f g t => f t (g t)) (asNamed s) a b
    exact (m.mp ih).mp jh
  | gen x _ ih =>
    exact Derives.mp ⟨.dist x _ _ (avoids x _ (fun y => nomatch y) s)⟩ (ih.gen x)

private theorem substId {n} (a : L.BoundedFormula ℕ n) : a.subst Term.var = a := by
  have ht : ∀ {k} (t : L.Term (ℕ ⊕ Fin k)),
      t.subst (Sum.elim (Term.relabel Sum.inl ∘ Term.var) (Term.var ∘ Sum.inr)) = t := by
    intro k t
    induction t with
    | var y => cases y <;> rfl
    | func _ _ ih => simp [ih]
  induction a <;> simp_all [BoundedFormula.subst, BoundedFormula.mapTermRel]

theorem universalMono (x : ℕ) {p q : NamedFormula L} (h : Derives T (p.imp q)) :
    Derives T ((forallName x p).imp (forallName x q)) := by
  have i : Derives T ((forallName x p).imp (substName x (.var x) p)) := ⟨.inst x p _⟩
  unfold substName at i
  rw [Function.update_eq_self, substId] at i
  have hn : x ∉ (forallName x p).freeVarFinset := by
    unfold forallName bindName
    rw [BoundedFormula.freeVarFinset]
    apply avoids
    intro y
    split <;> simp_all
  exact Derives.mp ⟨.dist x _ _ hn⟩ ((i.compose h).gen x)

namespace Fresh
variable {ι : Type w} {α β : Type} {n m : ℕ}
open BoundedFormula

def tr (f : ι → α) : L[[ι]].Term α → L.Term α
  | .var a => .var a
  | @Term.func _ _ 0 g ts =>
    Sum.casesOn g (fun g => .func g fun i => tr f (ts i)) fun c => .var (f c)
  | @Term.func _ _ (_+1) g ts =>
    Sum.casesOn g (fun g => .func g fun i => tr f (ts i)) fun c => isEmptyElim c

def erase (f : ι → α) (a : L[[ι]].BoundedFormula α n) : L.BoundedFormula α n :=
  a.mapTermRel (g := id) (fun _ => tr (Sum.inl ∘ f)) (fun _ => Equiv.sumEmpty _ _) (fun _ => id)

theorem trRel (f : ι → α) (g : ι → β) (h : α → β) (e : ∀ i, h (f i) = g i)
    (t : L[[ι]].Term α) : tr g (t.relabel h) = (tr f t).relabel h := by
  induction t with
  | var => rfl
  | @func k a ts ih =>
    cases k <;> cases a <;> simp [tr, ih]
    · exact (e _).symm
    exact isEmptyElim ‹_›

theorem eraseRel (f : ι → α) (g : ι → β) (h : α → β ⊕ Fin m)
    (e : ∀ i, h (f i) = Sum.inl (g i)) (a : L[[ι]].BoundedFormula α n) :
    erase g (a.relabel h) = (erase f a).relabel h := by
  have ht : ∀ {k} (t : L[[ι]].Term (α ⊕ Fin k)),
      tr (Sum.inl ∘ g) (t.relabel (relabelAux h k)) =
      (tr (Sum.inl ∘ f) t).relabel (relabelAux h k) :=
    fun {k} t => trRel (Sum.inl ∘ f) (Sum.inl ∘ g) (relabelAux h k) (by intro i; simp [relabelAux,e]) t
  induction a with
  | falsum => rfl
  | equal => simp [erase,relabel,mapTermRel,ht]
  | rel => simp [erase,relabel,mapTermRel,ht]
  | imp _ _ ih jh => simp_all [erase,mapTermRel]
  | all _ ih => rw [relabel_all]; exact congrArg BoundedFormula.all (ih.trans rfl) |>.trans (relabel_all _ _).symm

theorem bridge (f : ι → ℕ) (a : NamedFormula L[[ι]]) :
    replaceConstants f a = erase f a := by
  have aux : ∀ {k} (b : L[[ι]].BoundedFormula ℕ k),
      (constantsVarsEquiv b).relabel (n := 0) (Sum.inl ∘ Sum.elim f id) =
      (erase f b).relabel (n := 0) Sum.inl := by
    have ht : ∀ {k} (t : L[[ι]].Term (ℕ ⊕ Fin k)),
        (Term.constantsVarsEquivLeft t).relabel
          (relabelAux (n := 0) (Sum.inl ∘ Sum.elim f id) k) =
        (tr (Sum.inl ∘ f) t).relabel (relabelAux (n := 0) Sum.inl k) := by
      intro k t
      induction t with
      | var y => cases y <;> rfl
      | @func l g ts ih =>
        cases l <;> cases g <;> simp only [Term.constantsVarsEquivLeft_apply,
          Term.constantsToVars, Term.relabel, tr] at * <;> try rw [show
            (fun i => ((ts i).constantsToVars.relabel (Equiv.sumAssoc _ _ _).symm).relabel
              (relabelAux (n := 0) (Sum.inl ∘ Sum.elim f id) k)) = _ from funext ih]
        · rfl
        · exact isEmptyElim ‹_›
    intro k b
    induction b with
    | falsum => rfl
    | equal => exact congrArg₂ BoundedFormula.equal (ht _) (ht _)
    | rel => exact congrArg (BoundedFormula.rel _) (funext fun _ => ht _)
    | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh
    | all b ih =>
      change (constantsVarsEquiv b).all.relabel _ = (erase f b).all.relabel _
      rw [relabel_all, relabel_all, ih]
  exact (aux a).trans (by simp)

theorem trSub (f : ι → α) (g : ι → β) (s : α → L[[ι]].Term β) (r : α → L.Term β)
    (e : ∀ y, tr g (s y) = r y) (d : ∀ i, r (f i) = .var (g i))
    (t : L[[ι]].Term α) : tr g (t.subst s) = (tr f t).subst r := by
  induction t with
  | var => exact e _
  | @func k a ts ih =>
    cases k <;> cases a <;> simp [tr, ih]
    · exact (d _).symm
    · exact isEmptyElim ‹_›

variable (f : ι → ℕ) (x : ℕ) (hx : ∀ i, f i ≠ x)
include hx in
theorem sub (a : NamedFormula L[[ι]]) (t : NamedTerm L[[ι]]) :
    erase f (substName x t a) = substName x (tr f t) (erase f a) := by
  let s := Function.update Term.var x t
  let r := Function.update Term.var x (tr f t)
  have ht : ∀ {k} (u : L[[ι]].Term (ℕ ⊕ Fin k)),
      tr (Sum.inl ∘ f) (u.subst (Sum.elim (Term.relabel Sum.inl ∘ s) (Term.var ∘ Sum.inr))) =
      (tr (Sum.inl ∘ f) u).subst (Sum.elim (Term.relabel Sum.inl ∘ r) (Term.var ∘ Sum.inr)) := by
    intro k u
    apply trSub
    · rintro (y|y)
      · by_cases h : y = x
        · subst y
          simp [s,r,trRel f (Sum.inl ∘ f) Sum.inl (fun _ => rfl)]
        · simp [s,r,h,tr]
      · rfl
    · intro i
      simp [r,hx]
  change erase f (a.subst s) = (erase f a).subst r
  suffices ∀ {k} (b : L[[ι]].BoundedFormula ℕ k), erase f (b.subst s) = (erase f b).subst r from this a
  intro k b
  induction b <;> simp_all only [erase, BoundedFormula.subst, mapTermRel, id_eq]

include hx in
theorem bind (a : NamedFormula L[[ι]]) :
    erase f (forallName x a) = forallName x (erase f a) := by
  unfold forallName bindName
  exact congrArg BoundedFormula.all (eraseRel f f _ (by intro i; simp [hx]) a)

include hx in
theorem fresh (a : L[[ι]].BoundedFormula ℕ n) (ha : x ∉ a.freeVarFinset) :
    x ∉ (erase f a).freeVarFinset := by
  have ht : ∀ {k} (t : L[[ι]].Term (ℕ ⊕ Fin k)), x ∉ t.varFinsetLeft →
      x ∉ (tr (Sum.inl ∘ f) t).varFinsetLeft := by
    intro k t
    induction t with
    | var y => cases y <;> simp [tr]
    | @func l g ts ih =>
      cases l <;> cases g <;> simp [tr] <;> try exact fun h i => ih i (h i)
      · simp [Function.comp]; exact (hx _).symm
      · exact isEmptyElim ‹_›
  induction a <;> simp [erase,mapTermRel] at * <;> grind

theorem oldRel (h : α → ℕ ⊕ Fin m) (a : L.BoundedFormula α n) :
    erase f (((L.lhomWithConstants ι).onBoundedFormula a).relabel h) = a.relabel h := by
  have ht : ∀ {k} (t : L.Term (α ⊕ Fin k)),
      tr (Sum.inl ∘ f) (((L.lhomWithConstants ι).onTerm t).relabel (relabelAux h k)) =
        t.relabel (relabelAux h k) := by
    intro k t
    induction t with
    | var => rfl
    | @func l g ts ih =>
      cases l <;> exact congrArg (Term.func _) (funext ih)
  induction a with
  | falsum => rfl
  | equal => exact congrArg₂ BoundedFormula.equal (ht _) (ht _)
  | rel => exact congrArg (BoundedFormula.rel _) (funext fun _ => ht _)
  | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh
  | all _ ih => rw [LHom.onBoundedFormula,relabel_all,relabel_all]; exact congrArg BoundedFormula.all ih

theorem old (s : L.Sentence) :
    erase f (asNamed ((L.lhomWithConstants ι).onSentence s)) = asNamed s :=
  oldRel f (n := 0) (m := 0) (Sum.inl ∘ Empty.elim) s

theorem eqTerm (s t : NamedTerm L[[ι]]) :
    erase f (s.equal t) = (tr f s).equal (tr f t) :=
  congrArg₂ BoundedFormula.equal (trRel f _ Sum.inl (fun _ => rfl) s)
    (trRel f _ Sum.inl (fun _ => rfl) t)

theorem pattern {k} (a : PropPattern k) (g : Fin k → NamedFormula L[[ι]]) :
    erase f (a.instantiate g) = a.instantiate (erase f ∘ g) := by
  induction a with
  | atom => rfl
  | falsum => rfl
  | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh

@[simp] theorem impErase (a b : L[[ι]].BoundedFormula ℕ n) :
    erase f (a.imp b) = (erase f a).imp (erase f b) := rfl
end Fresh

open Fresh
variable {ι : Type w}

theorem freshReplacement {T : L.Theory} {p : NamedFormula L[[ι]]}
    (d : HilbertTree ((L.lhomWithConstants ι).onTheory T) p) :
    ∃ N : ℕ, ∀ f : ι → ℕ, (∀ i, N ≤ f i) → Derives T (replaceConstants f p) := by
  simp only [bridge]
  induction d with
  | premise s hs =>
    obtain ⟨a,ha,rfl⟩ := LHom.mem_onTheory.mp hs
    refine ⟨0, fun f _ => ?_⟩
    rw [old]
    exact ⟨.premise _ ha⟩
  | taut a g h =>
    refine ⟨0, fun f _ => ?_⟩
    rw [pattern]
    exact ⟨.taut _ _ h⟩
  | inst x a t =>
    refine ⟨x+1, fun f hf => ?_⟩
    have hn : ∀ i, f i ≠ x := fun i => Nat.ne_of_gt (hf i)
    rw [impErase, Fresh.bind f x hn, sub f x hn]
    exact ⟨.inst _ _ _⟩
  | dist x a b ha =>
    refine ⟨x+1, fun f hf => ?_⟩
    have hn : ∀ i, f i ≠ x := fun i => Nat.ne_of_gt (hf i)
    simp only [impErase, Fresh.bind f x hn]
    exact ⟨.dist _ _ _ (fresh f x hn a ha)⟩
  | refl t =>
    refine ⟨0, fun f _ => ?_⟩
    rw [eqTerm]
    exact ⟨.refl _⟩
  | replace x a s t =>
    refine ⟨x+1, fun f hf => ?_⟩
    have hn : ∀ i, f i ≠ x := fun i => Nat.ne_of_gt (hf i)
    simp only [impErase,eqTerm,sub f x hn]
    exact ⟨.replace _ _ _ _⟩
  | mp _ _ ih jh =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨n,g⟩ := jh
    refine ⟨max m n, fun f hf => ?_⟩
    exact Derives.mp (h f fun i => (le_max_left _ _).trans (hf i))
      (g f fun i => (le_max_right _ _).trans (hf i))
  | gen x _ ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max n (x+1), fun f hf => ?_⟩
    rw [Fresh.bind f x (fun i => Nat.ne_of_gt ((le_max_right _ _).trans (hf i)))]
    exact (h f fun i => (le_max_left _ _).trans (hf i)).gen x

theorem consistentConstants (ι : Type w) {T : L.Theory} (h : Consistent T) :
    Consistent ((L.lhomWithConstants ι).onTheory T) := by
  rintro ⟨d⟩
  obtain ⟨N,g⟩ := freshReplacement d
  exact h (g (fun _ => N) fun _ => le_rfl)

namespace Fresh
open BoundedFormula
variable {α β γ : Type} {m n k : ℕ}

theorem relComp (h : α → β ⊕ Fin n) (g : β → γ ⊕ Fin m)
    (u : α → γ ⊕ Fin (m+n)) (e : ∀ a, relabelAux g n (h a) = u a)
    (p : L.BoundedFormula α k) :
    ((p.relabel h).relabel g).castLE (Nat.add_assoc m n k).ge = p.relabel u := by
  have ht : ∀ l, Sum.map (id : γ → γ) (Fin.castLE (Nat.add_assoc m n l).ge) ∘
      (relabelAux g (n+l) ∘ relabelAux h l) = relabelAux u l := by
    intro l
    funext y
    cases y with
    | inr j =>
      simp [relabelAux]
      apply Fin.ext
      simp [Nat.add_assoc]
    | inl a =>
      rw [show u = relabelAux g n ∘ h from (funext e).symm]
      cases ha : h a with
      | inl b =>
        cases hb : g b <;> simp [relabelAux,ha,hb]
        apply Fin.ext
        simp
      | inr j =>
        simp [relabelAux,ha]
        apply Fin.ext
        simp
  induction p with
  | falsum => rfl
  | equal => simp [relabel,mapTermRel,ht]
  | rel => simp [relabel,mapTermRel]; funext i; simp [ht]
  | imp _ _ ih jh => simp [ih,jh]
  | all _ ih => rw [relabel_all,relabel_all,castLE,relabel_all,ih]

theorem recover (h : α → β ⊕ Fin m) (p : L.BoundedFormula α n) :
    BoundedFormula.relabel (relabelAux h n) p.toFormula = p.relabel h := by
  have ht : ∀ {l} (t : L.Term (α ⊕ Fin l)),
      (t.relabel (Sum.inl : _ → _ ⊕ Fin 0)).relabel (relabelAux (relabelAux h l) 0) =
        t.relabel (relabelAux h l) := by
    intro l t
    rw [Term.relabel_relabel]
    congr 1
    funext y
    change relabelAux (relabelAux h l) 0 (.inl y) = relabelAux h l y
    generalize relabelAux h l = g
    cases hy : g y <;> simp [relabelAux,hy]
  induction p with
  | falsum => rfl
  | equal => exact congrArg₂ BoundedFormula.equal (ht _) (ht _)
  | rel => exact congrArg (BoundedFormula.rel _) (funext fun _ => ht _)
  | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh
  | @all k p ih =>
    rw [toFormula,relabel_all,relabel_all]
    apply congrArg BoundedFormula.all
    rw [← ih]
    suffices ∀ a : α ⊕ Fin (k+1), relabelAux (relabelAux h k) 1
        (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id ∘ finSumFinEquiv.symm) a) =
        relabelAux h (k+1) a by
      simpa only [castLE_rfl] using relComp _ _ _ this p.toFormula
    rintro (a|j)
    · cases ha : h a <;> simp [relabelAux,ha]
      apply Fin.ext
      simp
    · obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := k) (n := 1)).surjective j
      cases b <;> simp [relabelAux] <;> apply Fin.ext <;> simp

theorem liftRel (ι : Type w) (h : α → β ⊕ Fin m) (a : L.BoundedFormula α n) :
    ((L.lhomWithConstants ι).onBoundedFormula a).relabel h =
      (L.lhomWithConstants ι).onBoundedFormula (a.relabel h) := by
  have ht : ∀ {l} (t : L.Term (α ⊕ Fin l)),
      ((L.lhomWithConstants ι).onTerm t).relabel (relabelAux h l) =
        (L.lhomWithConstants ι).onTerm (t.relabel (relabelAux h l)) := by
    intro l t
    induction t with
    | var => rfl
    | func _ _ ih => exact congrArg (Term.func _) (funext ih)
  induction a with
  | falsum => rfl
  | equal => exact congrArg₂ BoundedFormula.equal (ht _) (ht _)
  | rel => exact congrArg (BoundedFormula.rel _) (funext fun _ => ht _)
  | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh
  | all _ ih => rw [LHom.onBoundedFormula,relabel_all,relabel_all]; exact congrArg BoundedFormula.all ih

theorem liftOpen (ι : Type w) (a : L.BoundedFormula α n) :
    ((L.lhomWithConstants ι).onBoundedFormula a).toFormula =
      (L.lhomWithConstants ι).onBoundedFormula a.toFormula := by
  have ht : ∀ {l} (t : L.Term (α ⊕ Fin l)),
      ((L.lhomWithConstants ι).onTerm t).relabel (Sum.inl : _ → _ ⊕ Fin 0) =
        (L.lhomWithConstants ι).onTerm (t.relabel Sum.inl) := by
    intro l t
    induction t with
    | var => rfl
    | func _ _ ih => exact congrArg (Term.func _) (funext ih)
  induction a with
  | falsum => rfl
  | equal | rel =>
    simp only [LHom.onBoundedFormula,Term.bdEqual,Relations.boundedFormula,toFormula,
      Term.equal, Relations.formula]
    all_goals simp [ht, Function.comp_def]
  | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh
  | all _ ih => rw [LHom.onBoundedFormula,toFormula,toFormula,ih,liftRel]; rfl

theorem instanceErase (i : ι) (x : ℕ) (a : L.BoundedFormula α n) :
    erase (fun _ : ι => x) (BoundedFormula.relabel (n := 0) (Sum.inl ∘ (Empty.elim : Empty → ℕ))
      (((L.lhomWithConstants ι).onBoundedFormula a).subst (fun _ => (L.con i).term))) =
    a.relabel (n := 0) (fun _ => Sum.inl x) := by
  have ht : ∀ {l} (t : L.Term (α ⊕ Fin l)),
      tr (fun _ : ι => Sum.inl x)
        ((((L.lhomWithConstants ι).onTerm t).subst
          (Sum.elim (Term.relabel Sum.inl ∘ (fun _ : α => (L.con i).term (α := Empty)))
            (Term.var ∘ Sum.inr))).relabel
              (relabelAux (n := 0) (Sum.inl ∘ (Empty.elim : Empty → ℕ)) l)) =
      t.relabel (relabelAux (n := 0) (fun _ => Sum.inl x) l) := by
    intro l t
    induction t with
    | var y => cases y <;> rfl
    | @func k g ts ih => cases k <;> exact congrArg (Term.func _) (funext ih)
  induction a with
  | falsum => rfl
  | equal => exact congrArg₂ BoundedFormula.equal (ht _) (ht _)
  | rel => exact congrArg (BoundedFormula.rel _) (funext fun _ => ht _)
  | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh
  | all a ih =>
    rw [LHom.onBoundedFormula, BoundedFormula.subst, mapTermRel, relabel_all, relabel_all]
    exact congrArg BoundedFormula.all ih

theorem rebind (x : ℕ) (p : L.BoundedFormula Empty 1) :
    forallName x (Formula.relabel (fun _ => x) p.toFormula).not = asNamed p.not.all := by
  let g : ℕ → ℕ ⊕ Fin 1 := fun y => if y = x then .inr 0 else .inl y
  let h : Empty → ℕ ⊕ Fin 0 := Sum.inl ∘ Empty.elim
  have e : ∀ a : Empty ⊕ Fin 1, relabelAux g 0 (Sum.inl x) = relabelAux h 1 a := by
    rintro (a|j)
    · exact nomatch a
    · simp [relabelAux,g]
      exact Subsingleton.elim _ _
  have hc := relComp (n := 0) (fun _ => Sum.inl x) g (relabelAux h 1) e p.toFormula
  rw [castLE_rfl, recover] at hc
  change (BoundedFormula.relabel g (BoundedFormula.relabel (n := 0)
    (fun _ => Sum.inl x) p.toFormula).not).all = BoundedFormula.relabel h p.not.all
  rw [relabel_all,relabel_not,relabel_not,hc]
end Fresh

private theorem denied (h : Derives T (p.imp q).not) :
    Derives T q.not ∧ Derives T p.not.not := by
  have d : Derives T ((p.imp q).not.imp q.not) :=
    taut3 (.imp (.imp (.imp (.atom 0) (.atom 1)) .falsum) (.imp (.atom 1) .falsum))
      (fun _ a b => a fun _ => b) p q q
  have e : Derives T ((p.imp q).not.imp p.not.not) :=
    taut3 (.imp (.imp (.imp (.atom 0) (.atom 1)) .falsum)
      (.imp (.imp (.atom 0) .falsum) .falsum))
      (fun _ a b => a fun c => False.elim (b c)) p q q
  exact ⟨d.mp h, e.mp h⟩

theorem consistentWitness (i : ι) {T : L.Theory} (p : L.BoundedFormula Empty 1)
    (h : Consistent T) :
    Consistent (insert (witnessAxiom ((L.lhomWithConstants ι).onBoundedFormula p) (L.con i))
      ((L.lhomWithConstants ι).onTheory T)) := by
  intro hb
  obtain ⟨d⟩ := deduction _ hb
  obtain ⟨x,hx⟩ := freshReplacement d
  have a := hx (fun _ => x) (fun _ => le_rfl)
  rw [bridge] at a
  let j := L.lhomWithConstants ι
  change Derives T (((erase (fun _ : ι => x) (asNamed (j.onSentence p.ex))).imp
    (erase (fun _ : ι => x) (asNamed ((j.onBoundedFormula p).toFormula.subst
      (fun _ => (L.con i).term))))).not) at a
  unfold j at a
  rw [old, liftOpen] at a
  have he : erase (fun _ : ι => x) (asNamed
      (((L.lhomWithConstants ι).onBoundedFormula p.toFormula).subst (fun _ => (L.con i).term))) =
      Formula.relabel (fun _ => x) p.toFormula := instanceErase i x p.toFormula
  rw [he] at a
  obtain ⟨b,c⟩ := denied a
  have u := b.gen x
  rw [rebind] at u
  have nn : Derives T (asNamed p.ex).not := by
    have g : Derives T ((asNamed p.not.all).imp (asNamed p.not.all).not.not) :=
      taut3 (.imp (.atom 0) (.imp (.imp (.atom 0) .falsum) .falsum))
        (fun _ a b => b a) (asNamed p.not.all) ⊥ ⊥
    exact g.mp u
  exact h (c.mp nn)

end JointFoundations.FND03
