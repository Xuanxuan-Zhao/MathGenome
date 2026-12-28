import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D07_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Undecidable
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Tableau
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BinaryCoding

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03 Specs.JointFoundations.FND03.Trakhtenbrot
namespace JointFoundations.FND03.Trakhtenbrot
open Control Subroutine
universe u v
variable {L : Language.{u,v}} [L.IsRelational] {d : ℕ}

theorem noncompact : noncompact_type.{u,v} := by
  intro L _
  refine ⟨Set.range (Sentence.cardGe L), ?_, ?_⟩
  · intro S hs hf
    rw [← Set.image_univ] at hs
    obtain ⟨t,_,ht,rfl⟩ := hf.exists_subset_finite_image_eq hs
    obtain ⟨n,hn⟩ := ht.bddAbove
    let I : L.Structure (Fin (n+1)) := { RelMap := fun _ _ => False }
    refine ⟨Fin (n+1),inferInstance,inferInstance,I,(Theory.model_iff _).mpr ?_⟩
    rintro _ ⟨i,hi,rfl⟩
    rw [Sentence.realize_cardGe, Cardinal.mk_fintype, Fintype.card_fin]
    exact Nat.cast_le.mpr (Nat.le_succ_of_le (hn hi))
  · rintro ⟨M,h,_,I,hM⟩
    let := Fintype.ofFinite M
    have bad := ((Theory.model_iff _).mp hM) _ (Set.mem_range_self (Fintype.card M + 1))
    rw [Sentence.realize_cardGe, Cardinal.mk_fintype] at bad
    exact Nat.not_succ_le_self _ (Nat.cast_le.mp bad)

omit [L.IsRelational] in
private theorem labelled (p : L.Sentence) :
    HasFiniteModel p ↔ ∃ n : ℕ, 0 < n ∧ ∃ _ : L.Structure (Fin n), Fin n ⊨ p := by
  constructor
  · rintro ⟨M,h,_,I,hp⟩
    let := Fintype.ofFinite M
    let e := Fintype.equivFin M
    let J := e.inducedStructure (L := L)
    exact ⟨_,Fintype.card_pos,J,(StrongHomClass.realize_sentence (e.inducedStructureEquiv (L := L)) p).mp hp⟩
  · rintro ⟨n,hn,I,hp⟩
    exact ⟨Fin n,inferInstance,⟨⟨0,hn⟩⟩,I,hp⟩

-- Equal words have equal truth values in every labelled model by the evaluator.
private theorem agree (s : Listing L d) {p q : L.Sentence}
    (e : sentenceCode_value s p = sentenceCode_value s q) :
    HasFiniteModel p ↔ HasFiniteModel q := by
  classical
  obtain ⟨ev,_,he⟩ := truth.{u,v}
  rw [labelled,labelled]
  refine exists_congr fun n => and_congr_right fun hn => exists_congr fun I => ?_
  let b (i : Fin d) (t : Fin (s i).1 → Fin n) := decide (RelMap (s i).2 t)
  rw [← he s p n hn b (by simp [b]), ← he s q n hn b (by simp [b]),e]

private theorem satCode (s : Listing L d) (p : L.Sentence) :
    sat s (sentenceCode s p) ↔ HasFiniteModel p :=
  ⟨fun ⟨_,e,h⟩ => (agree s e).mp h,fun h => ⟨_,rfl,h⟩⟩

private theorem satRE (s : Listing L d) : recursivelyEnumerable (sat s) := by
  have e : sat s = (fun w => ∃ p : L.Sentence, sentenceCode s p = w ∧
      ∃ n : ℕ, 0 < n ∧ ∃ _ : L.Structure (Fin n), Fin n ⊨ p) := by
    funext w
    simp only [sat,labelled,sentenceCode]
  rw [e]
  exact Effective.finiteSearch s

private theorem hard (s : Listing L d) (E : L.Relations 2) :
    ¬ machineDecidable (sat s) := by
  obtain ⟨g,hg,h⟩ := tableau 1 true
  obtain ⟨f,hf,_,c⟩ := binaryCoding.{0,0,u,v} s E
  intro dec
  apply blankUndecidable (fun w => sat s (f (g w))) _ (decidablePreimage _ _ (hf.comp hg) dec)
  intro T _
  obtain ⟨d,t,p,e,_,hp⟩ := h T
  obtain ⟨q,eq,hq⟩ := c t p
  rw [e,eq,satCode,← hq,labelled,hp (by decide) rfl]
  constructor
  · rintro ⟨_ | n,hn,I,hp⟩
    · exact False.elim (by omega)
    · exact ⟨n,I,hp⟩
  · rintro ⟨n,I,hp⟩
    exact ⟨n+1,by omega,I,hp⟩

-- Simulate any finite prefix, even when the recognizer never returns.
private theorem overlayPrefix {S A B : Type} {f : Row S B} (decode : A → B)
    {s p t n z q u} (h : Run f s p t n z q u)
    (v : ℕ → A × Option B) (hv : ∀ i, (v i).2.getD (decode (v i).1) = t i) :
    ∃ w, Run (overlay f decode id) s p v n z q w := by
  induction h generalizing v with
  | refl => exact ⟨_,.refl ..⟩
  | @cons s p t r x d n z q u a _ ih =>
    obtain ⟨w,hr⟩ := ih (Function.update v p ((v p).1,some x)) (by
      intro i
      by_cases hi : i = p <;> simp [hi,hv])
    exact ⟨w,.cons (r := r) (x := ((v p).1,some x)) (d := d)
      (by simp [overlay,hv,a]) hr⟩

theorem rePreimage (P : Word → Prop) (f : Word → Word) (hf : Primrec f)
    (hp : recursivelyEnumerable P) : recursivelyEnumerable (fun w => P (f w)) := by
  classical
  obtain ⟨T,h,hp⟩ := hp
  obtain ⟨S,A,i,j,m,s,read,out,H⟩ := wordCompiler f hf
  let d := Race.readBit T ∘ out
  let g := overlay (emulate T) d id
  let F := Control.seq (track m) g (fun _ => T.start)
  obtain ⟨M,hd,halt,live⟩ := compileControl F (.inl s) (fun a => (read a,none))
  refine ⟨M,hd,?_⟩
  intro w
  refine Iff.trans ?_ (hp (f w))
  obtain ⟨n,z,t,hr,he,ht⟩ := H w
  have h1 := trackRun m (fun _ => (none : Option (Letter T.a))) _ _ _ _ _ _ _ hr
  let a : ℕ → A × Option (Letter T.a) := fun i => (t i,none)
  have ha : ∀ i, (a i).2.getD (d (a i).1) = (initial T (f w)).tape i := by
    intro i
    simp only [a,Option.getD_none,d,Function.comp_apply,ht]
    rfl
  obtain ⟨v,hv⟩ := branch_exists T (f w)
  by_cases ex : ∃ l, halting T (v l)
  · let l := Nat.find ex
    have hl := emulateRun T h hv l (fun _ hi => Nat.find_min ex hi)
    have done (b : Bool) (hb : emulate T (v l).state ((v l).tape (v l).pos) = .inl b) :
        ∀ r, branch M w r → (r (n+l+1+1)).state = if b then 0 else 1 :=
      halt w _ _ (sequenceRun (track m) g (fun _ => T.start) _ _ _ _ _ _ _ true _ _ h1
        (by simp [track,he]) (runOverlay d id hl hb a ha))
    rcases Nat.find_spec ex with yes|no
    · obtain ⟨r,e⟩ := branch_exists M w
      exact iff_of_true ⟨r,e,_,done true (by simp [emulate,l,yes]) r e⟩ ⟨v,hv,l,yes⟩
    · change (v l).state = 1 at no
      have reject (U : Machine) {x r} (hr : branch U x r) {k} (hk : (r k).state = 1)
          {i} (hi : (r i).state = 0) : False := by
        rcases le_total k i with le|le
        · rw [later U hr (.inr hk) le,hk] at hi
          exact one_ne_zero hi
        · rw [later U hr (.inl hi) le,hi] at hk
          exact zero_ne_one hk
      apply iff_of_false
      · rintro ⟨r,e,i,hi⟩
        exact reject M e (done false (by simp [emulate,no]) r e) hi
      · rintro ⟨r,e,i,hi⟩
        rw [branch_unique T h e hv i] at hi
        exact reject T hv no hi
  · apply iff_of_false
    · rintro ⟨r,e,i,hi⟩
      have hl := emulateRun T h hv i (fun j _ hj => ex ⟨j,hj⟩)
      obtain ⟨u,hu⟩ := overlayPrefix d hl a ha
      have H1 := h1.lift F Sum.inl (by intros; simp [F,Control.seq, *])
      have H2 := hu.lift F Sum.inr (by intros; simp [F,Control.seq,g, *])
      have run : Run F (.inl s) 0 (fun j => (read w[j]?,none)) (n+(i+1))
          (.inr (v i).state) (v i).pos u := by
        refine H1.trans (.cons (r := Sum.inr T.start) (x := a 0) (d := 1) ?_ ?_)
        · simp [F,Control.seq,track,he,a]
        · simpa [move,a] using H2
      apply live w _ _ _ _ run r e
      rw [later M e (.inl hi) (show i ≤ n+(i+1) by omega)]
      exact .inl hi
    · rintro ⟨r,e,i,hi⟩
      rw [branch_unique T h e hv i] at hi
      exact ex ⟨i,.inl hi⟩

private def negateCode (s : Listing L d) (w : Word) : Word :=
  vocabularyCode s ++ (fieldBits 3 ++ Effective.payload w ++ fieldBits 0)

private theorem negate_ok (s : Listing L d) (p : L.Sentence) :
    negateCode s (sentenceCode s p) = sentenceCode s p.not := by
  simp only [negateCode,sentenceCode,sentenceCode_value,vocabularyCode,
    Effective.header_eq,Effective.payload_header]
  rfl

private theorem validNeg (s : Listing L d) (p : L.Sentence) :
    valid s (sentenceCode s p.not) ↔ ¬ HasFiniteModel p := by
  constructor
  · rintro ⟨q,e,hq⟩ ⟨M,i,j,I,hp⟩
    have eq : sentenceCode s q.not = sentenceCode s p.not.not := by
      rw [← negate_ok,← negate_ok]
      exact congrArg (negateCode s) e
    have hm : HasFiniteModel p.not.not :=
      ⟨M,i,j,I,fun h => h hp⟩
    obtain ⟨N,_,_,J,hn⟩ := (agree s eq).mpr hm
    exact (Sentence.realize_not N).mp hn (hq N)
  · intro h
    refine ⟨_,rfl,?_⟩
    intro M i j I
    exact (Sentence.realize_not M).mpr fun hp => h ⟨M,i,j,I,hp⟩

private theorem complement (s : Listing L d) (hv : recursivelyEnumerable (valid s)) :
    recursivelyEnumerable (fun w => ¬ sat s w) := by
  classical
  let c := Effective.matchesHeader (vocabularyCode s)
  let f := fun w => if c w then negateCode s w else sentenceCode s (⊥ : L.Sentence).not
  have hf : Primrec f := Primrec.ite (Effective.matchesPR.comp (.const _) Primrec.id)
    (Primrec.list_append.comp (.const _) (Primrec.list_append.comp
      (Primrec.list_append.comp (.const _) Effective.payloadPR) (.const _))) (.const _)
  have eq : (fun w => ¬ sat s w) = (fun w => valid s (f w)) := by
    funext w
    apply propext
    by_cases h : c w
    · simp only [f,ite_eq_left h]
      obtain ⟨p,rfl⟩ := (Effective.matches_spec s w).mp h
      rw [satCode,negate_ok,validNeg]
    · simp only [f,ite_eq_right h,validNeg]
      apply iff_of_true
      · rintro ⟨p,e,_⟩
        exact h ((Effective.matches_spec s w).mpr ⟨p,e⟩)
      · rintro ⟨M,_,_,I,hp⟩
        exact hp
  rw [eq]
  exact rePreimage _ f hf hv

theorem general : general_type.{u,v} := by
  intro L _ d s E
  exact ⟨satRE s,hard s E,fun h => hard s E (dovetail _ (satRE s) (complement s h))⟩

theorem binary : binary_type.{u,v} := by
  intro L _ s E
  exact general s E

end JointFoundations.FND03.Trakhtenbrot
