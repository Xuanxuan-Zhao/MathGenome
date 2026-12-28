import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Deduction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Syntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Henkin
import Mathlib.ModelTheory.Encoding
import Mathlib.Order.Zorn

open FirstOrder FirstOrder.Language
universe u v w z
namespace JointFoundations.FND03
namespace Extension
variable {L : Language.{u,v}} {K : Language.{w,z}} {T : L.Theory}
open BoundedFormula
variable (j : L →ᴸ K) {α β : Type} {m n : ℕ}

theorem renameTerm (h : α → β) (t : L.Term α) :
    j.onTerm (t.relabel h) = (j.onTerm t).relabel h := by
  induction t with
  | var => rfl
  | func _ _ ih => exact congrArg (Term.func _) (funext ih)

theorem rename (h : α → β ⊕ Fin m) (a : L.BoundedFormula α n) :
    j.onBoundedFormula (a.relabel h) = (j.onBoundedFormula a).relabel h := by
  induction a with
  | falsum => rfl
  | equal => exact congrArg₂ BoundedFormula.equal (renameTerm j _ _) (renameTerm j _ _)
  | rel => exact congrArg (BoundedFormula.rel _) (funext fun _ => renameTerm j _ _)
  | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh
  | all _ ih => rw [relabel_all,LHom.onBoundedFormula,LHom.onBoundedFormula,relabel_all,ih]

theorem mapOpen (a : L.BoundedFormula α n) :
    j.onBoundedFormula a.toFormula = (j.onBoundedFormula a).toFormula := by
  induction a with
  | falsum => rfl
  | equal | rel =>
    simp only [LHom.onBoundedFormula,Term.bdEqual,Relations.boundedFormula,toFormula,
      Term.equal, Relations.formula]
    all_goals simp [renameTerm, Function.comp_def]
  | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh
  | all _ ih => rw [LHom.onBoundedFormula,toFormula,toFormula,LHom.onBoundedFormula,rename,ih]

theorem mapSub (a : L.BoundedFormula α n) (s : α → L.Term β) :
    j.onBoundedFormula (a.subst s) = (j.onBoundedFormula a).subst (j.onTerm ∘ s) := by
  have ht : ∀ {k} (t : L.Term (α ⊕ Fin k)),
      j.onTerm (t.subst (Sum.elim (Term.relabel Sum.inl ∘ s) (Term.var ∘ Sum.inr))) =
      (j.onTerm t).subst (Sum.elim (Term.relabel Sum.inl ∘ (j.onTerm ∘ s)) (Term.var ∘ Sum.inr)) := by
    intro k t
    induction t with
    | var y => cases y <;> simp [renameTerm]
    | func _ _ ih => exact congrArg (Term.func _) (funext ih)
  induction a <;> simp_all only [BoundedFormula.subst,mapTermRel,LHom.onBoundedFormula,
    Term.bdEqual,Relations.boundedFormula,id_eq,Function.comp_def]

theorem mapName (x : ℕ) (t : NamedTerm L) (a : NamedFormula L) :
    j.onBoundedFormula (substName x t a) = substName x (j.onTerm t) (j.onBoundedFormula a) := by
  unfold substName
  rw [mapSub]
  congr 1
  funext y
  by_cases e : y = x <;> simp [e]

theorem mapAll (x : ℕ) (a : NamedFormula L) :
    j.onBoundedFormula (forallName x a) = forallName x (j.onBoundedFormula a) :=
  congrArg BoundedFormula.all (rename j _ _)

theorem free (a : L.BoundedFormula ℕ n) :
    (j.onBoundedFormula a).freeVarFinset = a.freeVarFinset := by
  have ht : ∀ {k} (t : L.Term (ℕ ⊕ Fin k)), (j.onTerm t).varFinsetLeft = t.varFinsetLeft := by
    intro k t
    induction t with
    | var y => cases y <;> simp
    | func _ _ ih => simp [ih]
  induction a <;> simp_all [LHom.onBoundedFormula, Term.bdEqual, Relations.boundedFormula,Function.comp_def]

theorem mapEq (s t : NamedTerm L) :
    j.onBoundedFormula (s.equal t) = (j.onTerm s).equal (j.onTerm t) :=
  congrArg₂ BoundedFormula.equal (renameTerm j _ _) (renameTerm j _ _)

theorem mapProof {S : K.Theory} (h : ∀ s ∈ T, j.onSentence s ∈ S)
    {a : NamedFormula L} (d : HilbertTree T a) : Derives S (j.onBoundedFormula a) := by
  induction d with
  | premise s hs =>
    unfold asNamed Formula.relabel
    rw [rename]
    exact ⟨.premise _ (h s hs)⟩
  | taut p f hp =>
    have e : j.onBoundedFormula (p.instantiate f) = p.instantiate (j.onBoundedFormula ∘ f) := by
      clear hp
      induction p with
      | atom | falsum => rfl
      | imp _ _ ih jh => exact congrArg₂ BoundedFormula.imp ih jh
    rw [e]
    exact ⟨.taut _ _ hp⟩
  | inst x a t =>
    rw [LHom.onBoundedFormula,mapAll,mapName]
    exact ⟨.inst _ _ _⟩
  | dist x a b ha =>
    simp only [LHom.onBoundedFormula,mapAll]
    exact ⟨.dist _ _ _ (by rwa [free])⟩
  | refl t => rw [mapEq]; exact ⟨.refl _⟩
  | replace x a s t =>
    simp only [LHom.onBoundedFormula,mapEq,mapName]
    exact ⟨.replace _ _ _ _⟩
  | mp _ _ ih jh => exact Derives.mp ih jh
  | gen x _ ih => rw [mapAll]; exact ih.gen x

theorem mono {S : L.Theory} (h : T ⊆ S) {a : NamedFormula L} (d : Derives T a) :
    Derives S a := by
  have e := mapProof (LHom.id L) (T := T) (S := S) (fun s hs => by
    unfold LHom.onSentence LHom.onFormula
    rw [LHom.id_onBoundedFormula]
    exact h hs) d.some
  rwa [LHom.id_onBoundedFormula] at e

theorem directedConsistent {ι : Type*} [Nonempty ι] (F : ι → L.Theory)
    (dir : Directed (· ⊆ ·) F) (hc : ∀ i, Consistent (F i))
    (cover : ∀ s ∈ T, ∃ i, s ∈ F i) : Consistent T := by
  have finite : ∀ {a : NamedFormula L}, HilbertTree T a → ∃ i, Derives (F i) a := by
    intro a d
    let i := Classical.arbitrary ι
    induction d with
    | premise s hs =>
      obtain ⟨k,hk⟩ := cover s hs
      exact ⟨k,⟨.premise s hk⟩⟩
    | taut p f hp => exact ⟨i,⟨.taut p f hp⟩⟩
    | inst x a t => exact ⟨i,⟨.inst x a t⟩⟩
    | dist x a b ha => exact ⟨i,⟨.dist x a b ha⟩⟩
    | refl t => exact ⟨i,⟨.refl t⟩⟩
    | replace x a s t => exact ⟨i,⟨.replace x a s t⟩⟩
    | mp _ _ ih jh =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := jh
      obtain ⟨r,hr,hr'⟩ := dir k l
      exact ⟨r,Derives.mp (mono hr hk) (mono hr' hl)⟩
    | gen x _ ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k,hk.gen x⟩
  rintro ⟨d⟩
  obtain ⟨k,hk⟩ := finite d
  exact hc k hk

theorem completeExtension (h : Consistent T) :
    ∃ H : L.Theory, T ⊆ H ∧ Consistent H ∧ (∀ s : L.Sentence, s ∈ H ∨ s.not ∈ H) ∧
      (∀ s : L.Sentence, Proves H s → s ∈ H) := by
  obtain ⟨H,sub,hH,maxH⟩ := zorn_subset_nonempty {S : L.Theory | Consistent S} (by
    intro c hc chain ne
    let : Nonempty c := ne.to_subtype
    refine ⟨⋃₀ c, directedConsistent (fun i : c => i.val) ?_ (fun i => hc i.property) ?_,
      fun _ hs => Set.subset_sUnion_of_mem hs⟩
    · intro i k
      rcases chain.total i.property k.property with a|a
      · exact ⟨k,a,Set.Subset.rfl⟩
      · exact ⟨i,Set.Subset.rfl,a⟩
    · rintro s ⟨S,hs,hm⟩
      exact ⟨⟨S,hs⟩,hm⟩) T h
  change Consistent H at hH
  have denied : ∀ s : L.Sentence, s ∉ H → Proves H s.not := by
    intro s hs
    have bad : ¬ Consistent (insert s H) :=
      fun g => hs (maxH g (Set.subset_insert _ _) (Set.mem_insert _ _))
    exact deduction s (Classical.byContradiction bad)
  have closed : ∀ s : L.Sentence, Proves H s → s ∈ H := by
    intro s d
    by_contra hs
    exact hH (Derives.mp (denied s hs) d)
  exact ⟨H,sub,hH,fun s => or_iff_not_imp_left.mpr fun e => closed _ (denied s e),closed⟩

open Cardinal
abbrev Pool (L : Language.{u,v}) := ℕ ⊕ L.Symbols
abbrev Names (L : Language.{u,v}) := ℕ × Pool L
abbrev Matrix (L : Language.{u,v}) := L[[Names L]].BoundedFormula Empty 1

theorem enough (L : Language.{u,v}) : Nonempty (Matrix L ↪ Pool L) := by
  change #(Matrix L) ≤ #(Pool L)
  have h : ℵ₀ ≤ #(Pool L) := by simp [Pool, mk_sum]
  have hn : #(Names L) = #(Pool L) := by simp [Names,mk_prod]
  have hl : L.card ≤ #(Pool L) := by simp [Pool,mk_sum,Language.card]
  refine (mk_le_of_injective (f := fun p : Matrix L =>
    (⟨1,p⟩ : Σ n, L[[Names L]].BoundedFormula Empty n)) (by
      intro p q e; simpa using e)).trans (BoundedFormula.card_le.trans ?_)
  simp only [mk_empty,lift_zero,zero_add,card_withConstants,lift_id,lift_uzero,hn]
  exact max_le h ((add_le_add_left hl _).trans (add_eq_self h).le)

abbrev Expanded (L : Language.{u,v}) := L[[Names L]]
abbrev incl (L : Language.{u,v}) := (Expanded L).lhomWithConstants Unit

open scoped Classical in
noncomputable def move (i : Names L) : Expanded L →ᴸ (Expanded L)[[Unit]] :=
  ((incl L).comp (L.lhomWithConstants (Names L))).sumElim
    (L'' := constantsOn (Names L))
    { onFunction := fun {n} a => by
        cases n with
        | zero =>
          exact if (a : Names L) = i then (Expanded L).con ()
            else (incl L).onFunction (L.con a)
        | succ => exact isEmptyElim a
      onRelation := fun {_} a => isEmptyElim a }

def stage : (Expanded L).Symbols → ℕ
  | .inl ⟨0, .inr a⟩ => (a : Names L).1
  | _ => 0

noncomputable def roundOf (p : Matrix L) := (formulaSymbols p).sup stage + 1

theorem fixed (i : Names L) (p : Matrix L) (h : roundOf p ≤ i.1) :
    (move i).onBoundedFormula p = (incl L).onBoundedFormula p := by
  classical
  apply formulaSupport
  constructor
  · intro n a ha
    cases a with
    | inl => rfl
    | inr a =>
      cases n with
      | succ => exact isEmptyElim a
      | zero =>
        change (if (a : Names L) = i then _ else _) = _
        rw [ite_eq_right]
        · rfl
        · intro e
          subst i
          have hz : (a : Names L).1 ≤ (formulaSymbols p).sup stage :=
            Finset.le_sup (f := stage) ha
          exact Nat.not_succ_le_self _ (h.trans hz)
  · intro n a _
    cases a with
    | inl => rfl
    | inr a => exact isEmptyElim a

theorem old (i : Names L) (s : L.Sentence) :
    (move i).onSentence ((L.lhomWithConstants (Names L)).onSentence s) =
    (incl L).onSentence ((L.lhomWithConstants (Names L)).onSentence s) := by
  unfold LHom.onSentence LHom.onFormula
  simp only [← Function.comp_apply (f := LHom.onBoundedFormula _) (g := LHom.onBoundedFormula _),
    ← LHom.comp_onBoundedFormula]
  rfl

theorem mapWitness (p : L.BoundedFormula Empty 1) (c : L.Constants) :
    j.onSentence (witnessAxiom p c) = witnessAxiom (j.onBoundedFormula p) (j.onFunction c) := by
  have e : j.onTerm (c.term : L.Term Empty) =
      Constants.term (L := K) (j.onFunction c) := by
    unfold Constants.term
    rw [LHom.onTerm]
    congr 1
    exact Subsingleton.elim _ _
  unfold witnessAxiom LHom.onSentence LHom.onFormula
  rw [LHom.onBoundedFormula,mapSub,mapOpen]
  simp only [Function.comp_def,e]
  rfl

open scoped Classical in
theorem moved (i k : Names L) :
    (move i).onFunction (L.con k) =
      if k = i then (Expanded L).con () else (incl L).onFunction (L.con k) := by
  simp [move,Language.con,LHom.sumElim]
  by_cases e : k = i <;> simp [Sum.elim,e]
  · exact ite_eq_left rfl
  · exact ite_eq_right e

variable (code : Matrix L ↪ Pool L)
noncomputable def name (p : Matrix L) : Names L := (roundOf p,code p)
noncomputable def ax (p : Matrix L) : (Expanded L).Sentence :=
  witnessAxiom p (L.con (name code p))

def family (T : L.Theory) (s : Finset (Matrix L)) : (Expanded L).Theory :=
  (L.lhomWithConstants (Names L)).onTheory T ∪ ax code '' (s : Set (Matrix L))

/-- Eliminate a witness of maximal round from any proposed finite counterexample. -/
theorem finiteConsistent (h : Consistent T) (s : Finset (Matrix L)) :
    Consistent (family code T s) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      simpa [family] using consistentConstants (Names L) h
    obtain ⟨p,hp,high⟩ := s.exists_max_image roundOf ne
    have prev := ih (s.erase p) (Finset.erase_ssubset hp)
    have hw := consistentWitness () p prev
    rintro ⟨d⟩
    apply hw
    refine mapProof (move (name code p)) ?_ d
    rintro a (ha|⟨q,hq,rfl⟩)
    · obtain ⟨b,hb,rfl⟩ := LHom.mem_onTheory.mp ha
      rw [old]
      exact Set.mem_insert_of_mem _ (LHom.mem_onTheory.mpr
        ⟨_,Or.inl (LHom.mem_onTheory.mpr ⟨b,hb,rfl⟩),rfl⟩)
    · unfold ax
      rw [mapWitness, fixed _ q (high q hq), moved]
      by_cases eq : q = p
      · subst q
        rw [ite_eq_left rfl]
        exact Set.mem_insert _ _
      · have hn : name code q ≠ name code p := fun e => eq (code.injective (congrArg Prod.snd e))
        rw [ite_eq_right hn]
        apply Set.mem_insert_of_mem
        apply LHom.mem_onTheory.mpr
        refine ⟨ax code q,Or.inr ⟨q,Finset.mem_erase.mpr ⟨eq,hq⟩,rfl⟩,?_⟩
        exact mapWitness (incl L) q _

theorem allConsistent (h : Consistent T) :
    Consistent ((L.lhomWithConstants (Names L)).onTheory T ∪ Set.range (ax code)) := by
  classical
  refine directedConsistent (family code T) ?_ (finiteConsistent code h) ?_
  · intro s t
    refine ⟨s ∪ t,Set.union_subset_union_right _ ?_,Set.union_subset_union_right _ ?_⟩
    · exact Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)
    · exact Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)
  · rintro a (ha|⟨q,rfl⟩)
    · exact ⟨∅,Or.inl ha⟩
    · exact ⟨{q},Or.inr ⟨q,Finset.mem_singleton_self _,rfl⟩⟩

end Extension
open Extension

theorem henkinExtension {L : Language.{u,v}} {T : L.Theory} (h : Consistent T) :
    ∃ (ι : Type (max u v)) (_ : Nonempty ι) (H : L[[ι]].Theory),
      (L.lhomWithConstants ι).onTheory T ⊆ H ∧ Consistent H ∧ Henkin H ∧
      (∀ s : L[[ι]].Sentence, s ∈ H ∨ s.not ∈ H) ∧
      (∀ s : L[[ι]].Sentence, Proves H s → s ∈ H) := by
  obtain ⟨code⟩ := enough L
  obtain ⟨H,sub,hH,dec,closed⟩ := completeExtension (allConsistent code h)
  refine ⟨Names L,⟨(0,Sum.inl 0)⟩,H,fun _ hs => sub (Or.inl hs),hH,?_,dec,closed⟩
  exact fun p => ⟨L.con (name code p),sub (Or.inr ⟨p,rfl⟩)⟩

end JointFoundations.FND03
