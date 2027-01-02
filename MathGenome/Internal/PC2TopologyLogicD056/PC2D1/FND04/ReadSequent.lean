import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ReadSequent
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.ReadSequent
open FirstOrder FOL Sequents Deductions
open private renameProof supply Low.av from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion
universe u v
variable {L : Language.{u,v}} {k : Bool} {S T Γ Δ : Finset (Pure L)}
  {A B C : Pure L} {a x : Nat}

private abbrev Ctx (L : Language) := Deductions.Context L false
private def Covers (G : Ctx L) (S : Finset (Pure L)) :=
  ∀ A ∈ S, ∃ i, (i,A) ∈ G

private theorem avail (G : Ctx L) : ∃ i, Available i G := by
  obtain ⟨i,_,lo,_⟩ := supply G Language.Term.var 0 0
  exact ⟨i, Low.av lo⟩

private theorem labels (S : Finset (Pure L)) :
    ∃ G : Ctx L, Distinct G ∧ Covers G S ∧ ∀ h ∈ G, h.2 ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp [Distinct], by simp [Covers], by simp⟩
  | @insert A S _ ih =>
    obtain ⟨G,d,c,s⟩ := ih
    obtain ⟨i,hi⟩ := avail G
    refine ⟨(i,A)::G, List.nodup_cons.mpr ⟨hi,d⟩, ?_, ?_⟩
    · intro B h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨i,by simp⟩
      obtain ⟨j,hj⟩ := c B h
      exact ⟨j,List.mem_cons_of_mem _ hj⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact Finset.mem_insert_self ..
      exact Finset.mem_insert_of_mem (s z h)

private abbrev P (k : Bool) (S : Finset (Pure L)) (A : Pure L) :=
  Derives k ↑S A

private theorem realizeIn (p : P k S A) {G : Ctx L} (c : Covers G S) :
    ∃ t, Checks k G t A := by
  classical
  obtain ⟨H,s,⟨⟨t,d,h⟩⟩⟩ := p
  have lift : ∀ i : Nat, ∃ j, ∀ B, (i,B) ∈ H → (j,B) ∈ G := by
    intro i
    by_cases hi : ∃ B, (i,B) ∈ H
    · obtain ⟨B,hB⟩ := hi
      obtain ⟨j,hj⟩ := c B (s _ hB)
      refine ⟨j,fun D hD => ?_⟩
      have eq : (i,D) = (i,B) := List.inj_on_of_nodup_map d hD hB rfl
      rwa [(Prod.mk.inj eq).2]
    · exact ⟨0,fun B hb => (hi ⟨B,hb⟩).elim⟩
  choose f hf using lift
  obtain ⟨b,r⟩ := renameProof h f
  obtain ⟨n,hn,lo,_⟩ := supply G Language.Term.var b b
  exact ⟨_,r hn lo hf⟩

variable [DecidableEq (Pure L)]

private theorem under (p : P k (insert A S) B) {G : Ctx L} (c : Covers G S) (i : Nat) :
    ∃ t, Checks k ((i,A)::G) t B := by
  apply realizeIn p
  intro D h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact ⟨i,by simp⟩
  obtain ⟨j,hj⟩ := c D h
  exact ⟨j,List.mem_cons_of_mem _ hj⟩

private theorem pair (p : P k S A) (q : P k S B) : P k S (.conj A B) := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨_,hp⟩ := realizeIn p c
  obtain ⟨_,hq⟩ := realizeIn q c
  exact ⟨G,s,⟨⟨_,d,.pair hp hq⟩⟩⟩

private theorem leftConj (p : P k S (.conj A B)) : P k S A := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨_,hp⟩ := realizeIn p c
  exact ⟨G,s,⟨⟨_,d,.fst hp⟩⟩⟩

private theorem rightConj (p : P k S (.conj A B)) : P k S B := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨_,hp⟩ := realizeIn p c
  exact ⟨G,s,⟨⟨_,d,.snd hp⟩⟩⟩

private theorem injL (p : P k S A) : P k S (.disj A B) := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨_,hp⟩ := realizeIn p c
  exact ⟨G,s,⟨⟨_,d,.inl hp⟩⟩⟩

private theorem injR (p : P k S B) : P k S (.disj A B) := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨_,hp⟩ := realizeIn p c
  exact ⟨G,s,⟨⟨_,d,.inr hp⟩⟩⟩

private theorem applyImp (p : P k S (.imp A B)) (q : P k S A) : P k S B := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨_,hp⟩ := realizeIn p c
  obtain ⟨_,hq⟩ := realizeIn q c
  exact ⟨G,s,⟨⟨_,d,.app hp hq⟩⟩⟩

private theorem explode (p : P k S .bot) : P k S A := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨_,hp⟩ := realizeIn p c
  exact ⟨G,s,⟨⟨_,d,.abort hp⟩⟩⟩

private theorem introImp (p : P k (insert A S) B) : P k S (.imp A B) := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨i,hi⟩ := avail G
  obtain ⟨_,hp⟩ := under p c i
  exact ⟨G,s,⟨⟨_,d,.lam hi hp⟩⟩⟩

private theorem reductio (p : P true (insert A.neg S) .bot) : P true S A := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨i,hi⟩ := avail G
  obtain ⟨_,hp⟩ := under p c i
  exact ⟨G,s,⟨⟨_,d,.raa rfl hi hp⟩⟩⟩

private theorem byCases (p : P k S (.disj A B)) (q : P k (insert A S) C) (r : P k (insert B S) C) : P k S C := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨i,hi⟩ := avail G
  obtain ⟨_,hp⟩ := realizeIn p c
  obtain ⟨_,hq⟩ := under q c i
  obtain ⟨_,hr⟩ := under r c i
  exact ⟨G,s,⟨⟨_,d,.split hp hi hq hi hr⟩⟩⟩

private theorem specializeAll (t : Term L) (p : P k S (.all x A)) : P k S (A.inst x t) := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨_,hp⟩ := realizeIn p c
  exact ⟨G,s,⟨⟨_,d,.spec t hp⟩⟩⟩

private theorem witnessEx (t : Term L) (p : P k S (A.inst x t)) : P k S (.ex x A) := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨_,hp⟩ := realizeIn p c
  exact ⟨G,s,⟨⟨_,d,.pack hp⟩⟩⟩

private theorem genAll (fr : a ∉ params S) (fa : a ∉ (Formula.all x A).fv) (p : P k S (A.inst x (.var a))) : P k S (.all x A) := by
  obtain ⟨G,d,c,s⟩ := labels S
  have fg : Fresh a G := fun h hh ha => fr (Finset.mem_biUnion.mpr ⟨_,s h hh,ha⟩)
  obtain ⟨_,hp⟩ := realizeIn p c
  exact ⟨G,s,⟨⟨_,d,.gen fg fa hp⟩⟩⟩

private theorem elimEx (fr : a ∉ params S) (fa : a ∉ (Formula.ex x A).fv) (fc : a ∉ C.fv) (p : P k S (.ex x A)) (q : P k (insert (A.inst x (.var a)) S) C) : P k S C := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨i,hi⟩ := avail G
  have fg : Fresh a G := fun h hh ha => fr (Finset.mem_biUnion.mpr ⟨_,s h hh,ha⟩)
  obtain ⟨_,hp⟩ := realizeIn p c
  obtain ⟨_,hq⟩ := under q c i
  exact ⟨G,s,⟨⟨_,d,.unpack hp fg fa fc hi hq⟩⟩⟩

private theorem hyp (h : A ∈ S) : P k S A := by
  obtain ⟨G,d,c,s⟩ := labels S
  obtain ⟨i,hi⟩ := c A h
  exact ⟨G,s,⟨⟨_,d,.hyp hi⟩⟩⟩

private theorem weaken (h : S ⊆ T) (p : P k S A) : P k T A := by
  obtain ⟨G,s,t⟩ := p
  exact ⟨G,fun z hz => h (s z hz),t⟩

private theorem useProof (p : P k S A) (q : P k (insert A S) B) : P k S B :=
  applyImp (introImp q) p

private theorem replaceAll (p : P k S A) (h : ∀ B ∈ S, P k T B) : P k T A := by
  induction S using Finset.induction_on generalizing T A with
  | empty => exact weaken (Finset.empty_subset _) p
  | @insert B S _ ih =>
    exact applyImp (ih (introImp p) (fun D hd => h D (Finset.mem_insert_of_mem hd)))
      (h B (Finset.mem_insert_self ..))

private theorem useTwo (p : P k S A) (q : P k S B)
    (r : P k (insert A (insert B S)) C) : P k S C :=
  useProof q (useProof (weaken (Finset.subset_insert ..) p) r)

private theorem absent (fr : a ∉ params S) (h : A ∈ S) : a ∉ A.fv :=
  fun ha => fr (Finset.mem_biUnion.mpr ⟨_,h,ha⟩)

private theorem frL {U V : Finset Nat} (h : a ∉ U ∪ V) : a ∉ U :=
  fun ha => h (Finset.mem_union_left _ ha)

private theorem frR {U V : Finset Nat} (h : a ∉ U ∪ V) : a ∉ V :=
  fun ha => h (Finset.mem_union_right _ ha)

theorem lj {cuts : Bool} {Γ : Finset (Pure L)} {C : Pure L} (d : LJ cuts Γ C) : Derives false ↑Γ C := by
  change P false Γ C
  induction d with
  | leaf h =>
    rcases h with h|⟨A,h,_,ha⟩
    · exact explode (hyp h)
    rw [Finset.mem_singleton.mp ha] at h
    exact hyp h
  | conjL h _ p => exact useTwo (leftConj (hyp h)) (rightConj (hyp h)) p
  | conjR _ _ p q => exact pair p q
  | disjL h _ _ p q => exact byCases (hyp h) p q
  | disjR₁ _ p => exact injL p
  | disjR₂ _ p => exact injR p
  | impL h _ _ p q => exact useProof (applyImp (hyp h) p) q
  | impR _ p => exact introImp p
  | allL h t _ p => exact useProof (specializeAll t (hyp h)) p
  | allR a fr _ p => exact genAll (frL fr) (frR fr) p
  | exL h a fr _ p => exact elimEx (frL fr) (absent (frL fr) h) (frR fr) (hyp h) p
  | exR t _ p => exact witnessEx t p
  | cut _ D _ _ p q =>
    exact useProof (weaken Finset.subset_union_left p)
      (weaken (Finset.insert_subset_insert D Finset.subset_union_right) q)

private theorem leftMem (h : A ∈ Γ) : A ∈ assumptions Γ Δ :=
  Finset.mem_union_left _ h

private theorem rightMem (h : A ∈ Δ) : A.neg ∈ assumptions Γ Δ :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

private theorem freshAssumptions (fr : a ∉ params Γ ∪ params Δ) :
    a ∉ params (assumptions Γ Δ) := by
  intro h
  obtain ⟨B,hB,hb⟩ := Finset.mem_biUnion.mp h
  rcases Finset.mem_union.mp hB with h|h
  · exact absent (frL fr) h hb
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp h
  exact absent (frR fr) hD (by simpa [Formula.neg, Formula.fv] using hb)

private theorem addL : assumptions (insert A Γ) Δ = insert A (assumptions Γ Δ) := by
  ext
  simp [assumptions]

private theorem addR : assumptions Γ (insert A Δ) = insert A.neg (assumptions Γ Δ) := by
  unfold assumptions
  rw [Finset.image_insert]
  ext
  simp [or_left_comm]

private theorem monoAssumptions {Ξ Λ : Finset (Pure L)} (h : Γ ⊆ Ξ) (g : Δ ⊆ Λ) :
    assumptions Γ Δ ⊆ assumptions Ξ Λ := by
  intro A ha
  rcases Finset.mem_union.mp ha with hl|hr
  · exact leftMem (h hl)
  obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp hr
  exact rightMem (g hd)

private theorem contra (n : P k S A.neg) (p : P k S A) : P k S .bot :=
  applyImp n p

private theorem negateVia (n : P k S B.neg)
    (f : P k (insert A S) A → P k (insert A S) B) : P k S A.neg :=
  introImp (contra (weaken (Finset.subset_insert ..) n) (f (hyp (Finset.mem_insert_self ..))))

theorem lk {cuts : Bool} {Γ Δ : Finset (Pure L)} (d : LK cuts Γ Δ) :
    Derives (L := L) (e := false) true ↑(assumptions Γ Δ) .bot := by
  change P true (assumptions Γ Δ) .bot
  induction d with
  | leaf h =>
    rcases h with h|⟨A,h,_,ha⟩
    · exact hyp (leftMem h)
    exact contra (hyp (rightMem ha)) (hyp (leftMem h))
  | conjL h _ p =>
    rw [addL,addL] at p
    exact useTwo (leftConj (hyp (leftMem h))) (rightConj (hyp (leftMem h))) p
  | conjR h _ _ p q =>
    rw [addR] at p q
    exact contra (hyp (rightMem h)) (pair (reductio p) (reductio q))
  | disjL h _ _ p q =>
    rw [addL] at p q
    exact byCases (hyp (leftMem h)) p q
  | disjR h _ p =>
    rw [addR,addR] at p
    refine useTwo ?_ ?_ p
    · exact negateVia (hyp (rightMem h)) injL
    · exact negateVia (hyp (rightMem h)) injR
  | impL h _ _ p q =>
    rw [addR] at p
    rw [addL] at q
    exact useProof (applyImp (hyp (leftMem h)) (reductio p)) q
  | impR h _ p =>
    rw [addR,addL] at p
    exact contra (hyp (rightMem h)) (introImp (reductio p))
  | allL h t _ p =>
    rw [addL] at p
    exact useProof (specializeAll t (hyp (leftMem h))) p
  | allR h a fr _ p =>
    rw [addR] at p
    exact contra (hyp (rightMem h))
      (genAll (freshAssumptions fr) (absent (frR fr) h) (reductio p))
  | exL h a fr _ p =>
    rw [addL] at p
    exact elimEx (freshAssumptions fr) (absent (frL fr) h)
      (by simp [Formula.fv]) (hyp (leftMem h)) p
  | exR h t _ p =>
    rw [addR] at p
    exact contra (hyp (rightMem h)) (witnessEx t (reductio p))
  | cut _ D _ _ p q =>
    rw [addR] at p
    rw [addL] at q
    exact useProof
      (weaken (monoAssumptions Finset.subset_union_left Finset.subset_union_left) (reductio p))
      (weaken (Finset.insert_subset_insert D
        (monoAssumptions Finset.subset_union_right Finset.subset_union_right)) q)

private theorem injectEntry {xs : List (Pure L)} (h : A ∈ xs) (p : P k S A) :
    P k S (disjunction xs) := by
  induction xs with
  | nil => simp at h
  | cons B xs ih =>
    cases xs with
    | nil =>
      have : A = B := by simpa using h
      subst B
      exact p
    | cons D ys =>
      rw [disjunction]
      rcases List.mem_cons.mp h with rfl|h
      · exact injL p
      exact injR (ih h)

private theorem refuteList (xs : List (Pure L)) (h : ∀ D ∈ xs, D.neg ∈ S)
    (p : P k S (disjunction xs)) : P k S .bot := by
  induction xs generalizing S with
  | nil => exact p
  | cons B xs ih =>
    cases xs with
    | nil => exact contra (hyp (h B (by simp))) p
    | cons D ys =>
      rw [disjunction] at p
      refine byCases p ?_ ?_
      · exact contra (hyp (Finset.mem_insert_of_mem (h B (by simp))))
          (hyp (Finset.mem_insert_self ..))
      · exact ih (fun E he => Finset.mem_insert_of_mem (h E (List.mem_cons_of_mem _ he)))
          (hyp (Finset.mem_insert_self ..))

theorem reading (Γ Δ : Finset (Pure L)) (xs : List (Pure L)) (h : xs.toFinset = Δ) :
    Derives (L := L) (e := false) true ↑(assumptions Γ Δ) .bot ↔
    Derives true ↑Γ (disjunction xs) := by
  subst Δ
  constructor
  · intro p
    apply reductio
    apply replaceAll (S := assumptions Γ xs.toFinset) p
    intro A ha
    rcases Finset.mem_union.mp ha with hl|hr
    · exact hyp (Finset.mem_insert_of_mem hl)
    obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp hr
    exact negateVia (hyp (Finset.mem_insert_self ..)) (injectEntry (List.mem_toFinset.mp hd))
  · intro p
    exact refuteList xs (fun D hd => rightMem (List.mem_toFinset.mpr hd))
      (weaken Finset.subset_union_left p)

end PC2D1.FND04.ReadSequent
