import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.KBOrder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Lightface
namespace PC2D1.FND05.KBOrder
open SequenceTrees Lightface StringCodes FND04 PairData Pair
noncomputable section
namespace Impl
abbrev name := @KBOrder.name
abbrev ofName := @KBOrder.ofName
abbrev woNames := @KBOrder.woNames
abbrev WO := @KBOrder.WO
abbrev orderType := @KBOrder.orderType
abbrev recursiveTypes := @KBOrder.recursiveTypes
abbrev omegaOne := @KBOrder.omegaOne
abbrev churchKleene := @KBOrder.churchKleene
abbrev descendant := @KBOrder.descendant
abbrev kb := @KBOrder.kb
abbrev kbCode := @KBOrder.kbCode
abbrev complete := @KBOrder.complete
end Impl

theorem bits : Expected.bits := by
  intro c i j
  simp [name, (projections 0 i).1, (projections 0 i).2,
    (projections (i+1) j).1, (projections (i+1) j).2]

theorem descent : Expected.descent := by
  intro c
  constructor
  · intro h
    let _ : IsWellOrder _ (onField c) := h.2
    refine ⟨⟨h.1, inferInstance⟩, ?_⟩
    rintro ⟨f,hf⟩
    exact (wellFounded_iff_isEmpty_descending_chain.mp h.2.wf).false
      ⟨fun n => ⟨f n,(h.1 _ _ (hf n)).2⟩, hf⟩
  · rintro ⟨⟨hs,hl⟩,hn⟩
    refine ⟨hs, { toTrichotomous := hl.toTrichotomous, wf := ?_ }⟩
    exact wellFounded_iff_isEmpty_descending_chain.mpr
      ⟨fun f => hn ⟨fun n => (f.val n).val, f.property⟩⟩

private theorem pathStep (x : Baire) (n : ℕ) :
    List.IsPrefix (initial x n) (initial x (n+1)) ∧
    (initial x n).length < (initial x (n+1)).length := by
  constructor
  · exact List.prefix_iff_getElem.mpr ⟨by simp [initial], by intros; simp only [initial,List.getElem_ofFn]⟩
  · simp only [initial,List.length_ofFn,Nat.lt_succ_self]

theorem pathOfNoTerminal (T : SequenceTrees.Tree ℕ) (S : Set T.val) (hs : S.Nonempty)
    (h : ∀ a ∈ S, ∃ b ∈ S, descendant T b a) : ∃ x, x ∈ body T := by
  classical
  let w := measure (fun a : S => code a.val.val)
  have ex (a : S) : {b : S | descendant T b.val a.val}.Nonempty := by
    obtain ⟨b,hb,hd⟩ := h _ a.property
    exact ⟨⟨b,hb⟩,hd⟩
  let step (a : S) := w.wf.min _ (ex a)
  let f : ℕ → S := Nat.rec ⟨hs.choose,hs.choose_spec⟩ (fun _ a => step a)
  let l (n : ℕ) := (f n).val.val
  have hd (n : ℕ) : descendant T (f (n+1)).val (f n).val :=
    w.wf.min_mem _ (ex (f n))
  have len (n : ℕ) : n ≤ (l n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hd n).2)
  have pref (i n : ℕ) (hin : i ≤ n) : List.IsPrefix (l i) (l n) := by
    induction hin with
    | refl => exact List.prefix_refl _
    | step h ih => exact ih.trans (hd _).1
  refine ⟨fun i => (l (i+1))[i]'(len (i+1)), fun n =>
    T.property (t := l n) ?_ (f n).val.property⟩
  apply List.prefix_iff_getElem.mpr
  refine ⟨by simpa [initial] using len n, ?_⟩
  intro i hi
  simp only [initial,List.length_ofFn] at hi
  simp only [initial,List.getElem_ofFn]
  exact (pref (i+1) n hi).getElem (len (i+1))

theorem recursion : Expected.recursion := by
  intro T
  constructor
  · intro h
    apply WellFounded.wellFounded_iff_has_min.mpr
    intro S hs
    by_contra! bad
    exact h (pathOfNoTerminal T S hs bad)
  · rintro hw ⟨x,hx⟩
    exact (wellFounded_iff_isEmpty_descending_chain.mp hw).false
      ⟨fun n => ⟨initial x n,hx n⟩,pathStep x⟩

@[simp] theorem kb_nil (s : List ℕ) : ¬ kb [] s := by simp [kb]
@[simp] theorem kb_end (a : ℕ) (s : List ℕ) : kb (a::s) [] :=
  ⟨0,by simp,rfl,Or.inl rfl⟩
theorem kb_cons (a b : ℕ) (s t : List ℕ) :
    kb (a::s) (b::t) ↔ a < b ∨ a = b ∧ kb s t := by
  constructor
  · rintro ⟨_|i,hi,he,h⟩
    · left
      simpa [List.getD] using h
    · simp [List.getD] at hi he h
      exact Or.inr ⟨he.1,i,hi,he.2,h⟩
  · rintro (h|⟨rfl,i,hi,he,h⟩)
    · exact ⟨0,by simp,rfl,Or.inr ⟨by simp,h⟩⟩
    · exact ⟨i+1,by simpa, by simp [he], by simpa [List.getD] using h⟩

private theorem kb_tri (s t : List ℕ) : ¬ kb s t → ¬ kb t s → s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp
  | cons a s ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [kb_cons,kb_cons]
      intro h g
      have e : a = b := le_antisymm (le_of_not_gt (fun u => g (.inl u)))
        (le_of_not_gt (fun u => h (.inl u)))
      exact congrArg₂ List.cons e (ih t (fun u => h (.inr ⟨e,u⟩)) (fun u => g (.inr ⟨e.symm,u⟩)))

private theorem kb_trans (s t u : List ℕ) : kb s t → kb t u → kb s u := by
  induction s generalizing t u with
  | nil => simp
  | cons a s ih =>
    cases t with
    | nil => simp
    | cons b t =>
      cases u with
      | nil => simp
      | cons c u =>
        simp only [kb_cons]
        specialize ih t u
        grind

theorem comparison : Expected.comparison := by
  intro A
  refine ⟨fun _ _ h => ⟨h.1,h.2.1⟩, {
    trichotomous := ?_, irrefl := ?_, trans := ?_ }⟩
  · intro i j h g
    have e := kb_tri (decode i) (decode j)
      (fun u => h ⟨i.property,j.property,u⟩) (fun u => g ⟨j.property,i.property,u⟩)
    exact Subtype.ext (by simpa only [inverse.2] using congrArg code e)
  · rintro i ⟨_,_,n,hn,_,h⟩
    exact h.elim (Nat.ne_of_lt hn) (fun e => lt_irrefl _ e.2)
  · intro i j k h g
    exact ⟨i.property,k.property,kb_trans _ _ _ h.2.2 g.2.2⟩


private theorem kb_min (T : SequenceTrees.Tree ℕ) (hw : WellFounded (descendant T))
    (S : Set (List ℕ)) (sub : S ⊆ T.val) (ne : S.Nonempty) :
    ∃ m ∈ S, ∀ u ∈ S, ¬kb u m := by
  classical
  have aux (p : T.val) : (∃ u, p.val ++ u ∈ S) →
      ∃ v, p.val ++ v ∈ S ∧ ∀ u, p.val ++ u ∈ S → ¬kb u v := by
    induction p using hw.induction with
    | h p ih =>
      rintro ⟨u,hu⟩
      by_cases he : ∃ a : ℕ, ∃ v, p.val ++ a::v ∈ S
      · let a := Nat.find he
        obtain ⟨v,hv⟩ := Nat.find_spec he
        have hp : p.val ++ [a] ∈ T.val := T.property (t := p.val ++ a::v)
          ⟨v, by simp⟩ (sub hv)
        obtain ⟨w,hw',hm⟩ := ih ⟨_,hp⟩ ⟨List.prefix_append _ _,by simp⟩
          ⟨v, by simpa [a] using hv⟩
        refine ⟨a::w,by simpa using hw',?_⟩
        rintro (_|⟨b,t⟩) ht
        · simp
        rw [kb_cons]
        rintro (hb|⟨rfl,hb⟩)
        · exact Nat.not_lt_of_ge (Nat.find_min' he ⟨t,ht⟩) hb
        · exact hm t (by simpa using ht) hb
      · cases u with
        | cons b t => exact (he ⟨b,t,hu⟩).elim
        | nil =>
          refine ⟨[],hu,?_⟩
          rintro (_|⟨b,t⟩) ht
          · simp
          · exact (he ⟨b,t,ht⟩).elim
  obtain ⟨u,hu⟩ := ne
  exact aux ⟨[],T.property List.nil_prefix (sub hu)⟩ ⟨u,hu⟩

theorem detection : Expected.detection := by
  intro T
  rw [descent]
  constructor
  · rintro ⟨_,hn⟩ ⟨x,hx⟩
    apply hn
    refine ⟨fun n => code (initial x n),fun n =>
      ⟨⟨_,hx _,rfl⟩,⟨_,hx _,rfl⟩,?_⟩⟩
    simp only [inverse.1]
    exact ⟨_,(pathStep x n).2, by
      rw [List.take_length]
      exact (List.prefix_iff_eq_take.mp (pathStep x n).1).symm, Or.inl rfl⟩
  · refine fun h => ⟨comparison _,?_⟩
    rintro ⟨f,hf⟩
    have sub : Set.range (fun n => decode (f n)) ⊆ T.val := by
      rintro _ ⟨n,rfl⟩
      obtain ⟨l,hl,e⟩ := (hf n).2.1
      simpa only [← e,inverse.1] using (show decode (code l) ∈ T.val by rwa [inverse.1])
    obtain ⟨_,⟨n,rfl⟩,hm⟩ := kb_min T ((recursion T).mp h) _ sub ⟨_,0,rfl⟩
    exact hm _ ⟨n+1,rfl⟩ (hf n).2.2

private theorem linTrans {c : Code} (h : linear c) {i j k} (a : c.rel i j) (b : c.rel j k) :
    c.rel i k :=
  h.2.trans ⟨i,(h.1 _ _ a).1⟩ ⟨j,(h.1 _ _ a).2⟩ ⟨k,(h.1 _ _ b).2⟩ a b

theorem extension : Expected.extension := by
  intro c h
  have lin : linear (complete c) := by
    refine ⟨fun _ _ _ => ⟨trivial,trivial⟩, {
      trichotomous := ?_, irrefl := ?_, trans := ?_ }⟩
    · rintro ⟨i,_⟩ ⟨j,_⟩ a b
      apply Subtype.ext
      change i = j
      by_cases hi : i ∈ c.dom
      · by_cases hj : j ∈ c.dom
        · exact congrArg Subtype.val (h.2.trichotomous ⟨i,hi⟩ ⟨j,hj⟩
            (fun u => a (.inl u)) (fun u => b (.inl u)))
        · exact (a (.inr ⟨hj,.inl hi⟩)).elim
      · by_cases hj : j ∈ c.dom
        · exact (b (.inr ⟨hi,.inl hj⟩)).elim
        exact le_antisymm (le_of_not_gt (fun u => b (.inr ⟨hi,.inr u⟩)))
          (le_of_not_gt (fun u => a (.inr ⟨hj,.inr u⟩)))
    · rintro i (a|⟨hi,h'⟩)
      · exact h.2.irrefl ⟨_,(h.1 _ _ a).1⟩ a
      exact h'.elim hi (lt_irrefl _)
    · rintro i j k (a|⟨hj,a⟩) (b|⟨hk,b⟩)
      · exact .inl (linTrans h a b)
      · exact .inr ⟨hk,.inl (h.1 _ _ a).1⟩
      · exact (hj (h.1 _ _ b).1).elim
      · exact .inr ⟨hk,a.imp_right (fun u => lt_trans u (b.resolve_left hj))⟩
  refine ⟨rfl,lin,?_⟩
  rw [descent,descent]
  constructor
  · exact fun a => ⟨h,fun ⟨f,hf⟩ => a.2 ⟨f,fun n => .inl (hf n)⟩⟩
  · rintro ⟨_,hn⟩
    refine ⟨lin,?_⟩
    rintro ⟨f,hf⟩
    by_cases ex : ∃ n, f n ∈ c.dom
    · obtain ⟨n,hh⟩ := ex
      have aux (m) : f m ∈ c.dom → c.rel (f (m+1)) (f m) :=
        fun hm => (hf m).resolve_right (fun a => a.1 hm)
      have mem (k : ℕ) : f (n+k) ∈ c.dom := by
        induction k with
        | zero => exact hh
        | succ k ih => exact (h.1 _ _ (aux _ ih)).1
      exact hn ⟨fun k => f (n+k), fun k => aux _ (mem k)⟩
    · push Not at ex
      exact (wellFounded_iff_isEmpty_descending_chain.mp Nat.lt_wfRel.wf).false
        ⟨f,fun n => ((hf n).resolve_left (fun a => ex _ (h.1 _ _ a).1)).2.resolve_left (ex _)⟩


open Oracle OracleBlocks
open scoped Classical

theorem kb_pr : PrimrecRel kb := by
  let R (i : ℕ) (q : List ℕ × List ℕ) :=
    q.1.take i = q.2.take i ∧ (i = q.2.length ∨
      (i < q.2.length ∧ q.1.getD i 0 < q.2.getD i 0))
  have hr : PrimrecRel R :=
    (Primrec.eq.comp (Primrec.list_take.comp .fst (.comp .fst .snd))
      (Primrec.list_take.comp .fst (.comp .snd .snd))).and
    ((Primrec.eq.comp .fst (Primrec.list_length.comp (.comp .snd .snd))).or
      ((Primrec.nat_lt.comp .fst (Primrec.list_length.comp (.comp .snd .snd))).and
        (Primrec.nat_lt.comp ((Primrec.list_getD 0).comp (.comp .fst .snd) .fst)
          ((Primrec.list_getD 0).comp (.comp .snd .snd) .fst))))
  exact hr.exists_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp .fst))
    (.id) |>.of_eq (by simp [kb,R])

private def flag (p : Prop) := if p then (1 : ℕ) else 0
private theorem char_eq (A : Set ℕ) (n : ℕ) : characteristic A n = flag (n ∈ A) := by
  by_cases h : n ∈ A <;> simp [characteristic,bit,flag,h]

variable {α : Type} {A : α → Set ℕ} {P Q : α → ℕ → Prop}
private def Test (A : α → Set ℕ) (P : α → ℕ → Prop) :=
  ∃ f, Uniform f ∧ ∀ a n, f (A a) n = Part.some (flag (P a n))

private theorem Test.pr {p : ℕ → Prop} (hp : PrimrecPred p) :
    Test A (fun _ => p) :=
  ⟨_,OraclePrograms.closure.1.1 _ (show Primrec (fun n => flag (p n)) from
    Primrec.ite hp (.const 1) (.const 0)),fun _ _ => rfl⟩

private theorem Test.ask {f : ℕ → ℕ} (hf : Primrec f) :
    Test A (fun a n => f n ∈ A a) := by
  obtain ⟨basic,comp,_⟩ := OraclePrograms.closure
  refine ⟨_,(comp _ _ (basic.1 _ hf) basic.2).1,?_⟩
  intro a n
  simp [char_eq]

private theorem Test.combine (hp : Test A P) (hq : Test A Q)
    (r : ℕ → ℕ → Prop) (hr : PrimrecRel r) (S : α → ℕ → Prop)
    (he : ∀ a n, r (flag (P a n)) (flag (Q a n)) ↔ S a n) : Test A S := by
  obtain ⟨f,hf,ef⟩ := hp
  obtain ⟨g,hg,eg⟩ := hq
  obtain ⟨basic,comp,_⟩ := OraclePrograms.closure
  have h : Primrec (fun n => flag (r (fstT n) (sndT n))) :=
    Primrec.ite (hr.comp fstT_pr sndT_pr) (.const 1) (.const 0)
  refine ⟨_,(comp _ _ (comp _ _ hf hg).2 (basic.1 _ h)).1,?_⟩
  intro a n
  simp [ef,eg,he]

private theorem Test.conj (hp : Test A P) (hq : Test A Q) :
    Test A (fun a n => P a n ∧ Q a n) :=
  hp.combine hq (fun i j => i = 1 ∧ j = 1)
    ((Primrec.eq.comp .fst (.const 1)).and (Primrec.eq.comp .snd (.const 1))) _
    (by intros; simp [flag])
private theorem Test.disj (hp : Test A P) (hq : Test A Q) :
    Test A (fun a n => P a n ∨ Q a n) :=
  hp.combine hq (fun i j => i = 1 ∨ j = 1)
    ((Primrec.eq.comp .fst (.const 1)).or (Primrec.eq.comp .snd (.const 1))) _
    (by intros; simp [flag])
private theorem Test.neg (hp : Test A P) : Test A (fun a n => ¬ P a n) :=
  hp.combine hp (fun i _ => i = 0) (Primrec.eq.comp .fst (.const 0)) _
    (by intros; simp [flag])

private theorem Test.out (B : α → Set ℕ) (hp : Test A P)
    (he : ∀ a n, P a n ↔ n ∈ B a) : ∃ e, ∀ a, computes e (A a) (characteristic (B a)) := by
  obtain ⟨f,⟨e,he'⟩,hf⟩ := hp
  exact ⟨e,fun a n => by rw [he',hf,he,char_eq]; exact Part.mem_some _⟩

private theorem domTest {f} (hf : Primrec f) :
    Test name (fun c n => f n ∈ c.dom) := by
  simpa only [(bits _ _ 0).1] using
    (Test.ask (A := name) (pairT_pr.comp (.const 0) hf))

private theorem relTest {f g} (hf : Primrec f) (hg : Primrec g) :
    Test name (fun c n => c.rel (f n) (g n)) := by
  simpa only [(bits _ _ _).2] using
    (Test.ask (A := name) (pairT_pr.comp (Primrec.succ.comp hf) hg))

private def row (q : ℕ) := fstT q - 1
private theorem row_pr : Primrec row := Primrec.nat_sub.comp fstT_pr (.const 1)
private theorem zeroTest : Test A (fun _ q => fstT q = 0) :=
  Test.pr (Primrec.eq.comp fstT_pr (.const 0))

theorem effective : Expected.effective := by
  constructor
  · have i := Test.ask (A := id) row_pr
    have j := Test.ask (A := id) sndT_pr
    have k := Test.pr (A := id) (kb_pr.comp (decode_pr.comp row_pr) (decode_pr.comp sndT_pr))
    apply Test.out (fun a => name (kbCode a))
      ((zeroTest.conj j).disj (zeroTest.neg.conj (i.conj (j.conj k))))
    intro a n
    by_cases h : fstT n = 0 <;> simp [name,kbCode,h,row]
  · have i := domTest row_pr
    have j := domTest sndT_pr
    have k := Test.pr (A := name) (Primrec.nat_lt.comp row_pr sndT_pr)
    apply Test.out (fun c => name (complete c))
      (zeroTest.disj ((relTest row_pr sndT_pr).disj (j.neg.conj (i.disj k))))
    intro c n
    by_cases h : fstT n = 0 <;> simp [name,complete,h,row]


theorem transfer {X Y Z : Set ℕ} (hy : turingLE Y X) (hz : turingLE Z Y) :
    turingLE Z X := by
  obtain ⟨d,hd⟩ := hy
  obtain ⟨e,he⟩ := hz
  obtain ⟨sub,_,hs⟩ := OraclePrograms.substitution
  exact ⟨sub d e,fun n => by rw [hs d e X Y hd]; exact he n⟩

theorem recursiveKB {T : SequenceTrees.Tree ℕ} {z : Base} (h : RecursiveTree z T) :
    turingLE (name (kbCode (code '' T.val))) (oracle z) :=
  transfer h ⟨effective.1.choose,effective.1.choose_spec _⟩

private def cut (a : ℕ) (c : Code) : Code :=
  ⟨{i | c.rel i a},fun i j => c.rel i a ∧ c.rel j a ∧ c.rel i j⟩

private theorem cutRed (a : ℕ) (c : Code) : turingLE (name (cut a c)) (name c) := by
  have i := relTest row_pr (.const a)
  have j := relTest sndT_pr (.const a)
  have h := (zeroTest.conj j).disj
    (zeroTest.neg.conj (i.conj (j.conj (relTest row_pr sndT_pr))))
  obtain ⟨e,he⟩ := Test.out (fun d => name (cut a d)) h (by
    intro d n
    by_cases hn : fstT n = 0 <;> simp [cut,name,hn,row])
  exact ⟨e,he c⟩

private theorem cutType (c : Code) (h : c ∈ WO) (b : Ordinal) (hb : b < orderType c h) :
    ∃ n, ∃ g : cut n c ∈ WO, orderType (cut n c) g = b := by
  let _ : IsWellOrder _ (onField c) := h.2
  obtain ⟨a,rfl⟩ := Ordinal.typein_surj (onField c) hb
  let e : RelEmbedding (onField (cut a c)) (Subrel (onField c) (onField c · a)) := {
    toFun := fun i => ⟨⟨i.val,(h.1 _ _ i.property).1⟩,i.property⟩
    inj' := fun i j he => Subtype.ext (congrArg (fun x => x.val.val) he)
    map_rel_iff' := by
      intro i j
      exact ⟨fun hij => ⟨i.property,j.property,hij⟩,fun hij => hij.2.2⟩ }
  have sur : Function.Surjective e := fun i => ⟨⟨i.val.val,i.property⟩,rfl⟩
  have g : cut a c ∈ WO := ⟨fun _ _ hij => ⟨hij.1,hij.2.1⟩,e.isWellOrder⟩
  let _ : IsWellOrder _ (onField (cut a c)) := g.2
  exact ⟨a,g,(RelIso.ofSurjective e sur).ordinalType_congr⟩

private def above (c : Code) : Code :=
  ⟨{i | i = 0 ∨ i-1 ∈ c.dom},
    fun i j => i ≠ 0 ∧ i-1 ∈ c.dom ∧ (j = 0 ∨ c.rel (i-1) (j-1))⟩

private theorem aboveRed (c : Code) : turingLE (name (above c)) (name c) := by
  have i := Primrec.nat_sub.comp row_pr (.const 1)
  have j := Primrec.nat_sub.comp sndT_pr (.const 1)
  have iz := Test.pr (A := name) (Primrec.eq.comp row_pr (.const 0))
  have jz := Test.pr (A := name) (Primrec.eq.comp sndT_pr (.const 0))
  have h := (zeroTest.conj (jz.disj (domTest j))).disj
    (zeroTest.neg.conj (iz.neg.conj ((domTest i).conj (jz.disj (relTest i j)))))
  obtain ⟨e,he⟩ := Test.out (fun d => name (above d)) h (by
    intro d n
    by_cases hn : fstT n = 0 <;> simp [above,name,hn,row])
  exact ⟨e,he c⟩

private theorem aboveWO (c : Code) (h : c ∈ WO) : above c ∈ WO := by
  have hs : supported (above c) := by
    rintro i j ⟨_,hi,hj⟩
    exact ⟨.inr hi,hj.imp_right (fun u => (h.1 _ _ u).2)⟩
  refine ⟨hs,{ trichotomous := ?_, wf := ?_ }⟩
  · rintro ⟨i,hi⟩ ⟨j,hj⟩ a b
    apply Subtype.ext
    change i = j
    by_cases ei : i = 0
    · by_cases ej : j = 0
      · exact ei.trans ej.symm
      exact (b ⟨ej,hj.resolve_left ej,.inl ei⟩).elim
    by_cases ej : j = 0
    · exact (a ⟨ei,hi.resolve_left ei,.inl ej⟩).elim
    have di := hi.resolve_left ei
    have dj := hj.resolve_left ej
    have eq : i-1 = j-1 := congrArg Subtype.val (h.2.trichotomous ⟨_,di⟩ ⟨_,dj⟩
      (fun u => a ⟨ei,di,.inr u⟩) (fun u => b ⟨ej,dj,.inr u⟩))
    omega
  · apply wellFounded_iff_isEmpty_descending_chain.mpr
    constructor
    rintro ⟨f,hf⟩
    exact ((descent c).mp h).2 ⟨fun n => (f (n+1)).val - 1,
      fun n => (hf (n+1)).2.2.resolve_left (hf n).1⟩

private theorem aboveType (c : Code) (h : c ∈ WO) :
    orderType c h < orderType (above c) (aboveWO c h) := by
  let _ : IsWellOrder _ (onField c) := h.2
  let _ : IsWellOrder _ (onField (above c)) := (aboveWO c h).2
  let e : PrincipalSeg (onField c) (onField (above c)) := {
    toFun := fun i => ⟨i.val+1,.inr i.property⟩
    inj' := fun i j he => Subtype.ext (Nat.succ.inj (congrArg Subtype.val he))
    map_rel_iff' := by
      intro i j
      exact ⟨fun hij => hij.2.2.resolve_left (Nat.succ_ne_zero _),
        fun hij => ⟨Nat.succ_ne_zero _,i.property,.inr hij⟩⟩
    top := ⟨0,.inl rfl⟩
    mem_range_iff_rel' := by
      intro b
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨Nat.succ_ne_zero _,i.property,.inl rfl⟩
      · intro hb
        exact ⟨⟨b.val-1,hb.2.1⟩,Subtype.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hb.1))⟩ }
  exact e.ordinal_type_lt

theorem initialSegment : Expected.initialSegment := by
  intro z
  constructor
  · rintro _ ⟨c,h,hr,rfl⟩ b hb
    obtain ⟨n,g,e⟩ := cutType c h b hb
    exact ⟨_,g,transfer hr (cutRed n c),e⟩
  · rintro _ ⟨c,h,hr,rfl⟩
    exact ⟨_,⟨_,aboveWO c h,transfer hr (aboveRed c),rfl⟩,aboveType c h⟩


theorem name_injective : Function.Injective name := by
  rintro ⟨s,r⟩ ⟨t,u⟩ he
  have hs : s = t := Set.ext fun i =>
    ((bits ⟨s,r⟩ i 0).1.symm.trans (by rw [he]; exact (bits ⟨t,u⟩ i 0).1))
  have hr : r = u := funext fun i => funext fun j => propext
    ((bits ⟨s,r⟩ i j).2.symm.trans (by rw [he]; exact (bits ⟨t,u⟩ i j).2))
  rw [hs,hr]

private theorem uniqueCode {e X c d} (hc : computes e X (characteristic (name c)))
    (hd : computes e X (characteristic (name d))) : c = d := by
  apply name_injective
  ext n
  have h := Part.mem_unique (hc n) (hd n)
  rw [char_eq,char_eq] at h
  by_cases a : n ∈ name c <;> by_cases b : n ∈ name d <;> simp_all [flag]

theorem countableTypes (z : Base) : (recursiveTypes z).Countable := by
  have ex (a : recursiveTypes z) : ∃ e c, ∃ h : c ∈ WO,
      computes e (oracle z) (characteristic (name c)) ∧ orderType c h = a.val := by
    obtain ⟨c,h,⟨e,he⟩,ht⟩ := a.property
    exact ⟨e,c,h,he,ht⟩
  apply Set.countable_iff_exists_injective.mpr
  refine ⟨fun a => (ex a).choose,?_⟩
  intro a b eq
  obtain ⟨c,h,hc,ha⟩ := (ex a).choose_spec
  obtain ⟨d,g,hd,hb⟩ := (ex b).choose_spec
  change (ex a).choose = (ex b).choose at eq
  rw [eq] at hc
  obtain rfl := uniqueCode hc hd
  exact Subtype.ext (ha.symm.trans hb)

theorem bound : Expected.bound := by
  intro z
  have hc := countableTypes z
  let _ := hc.to_subtype
  have hb : BddAbove (recursiveTypes z) := Ordinal.bddAbove_of_small
  have he : recursiveTypes z = Set.Iio (omegaOne z) := by
    ext a
    change a ∈ recursiveTypes z ↔ a < sSup (recursiveTypes z)
    rw [lt_csSup_iff' hb]
    exact ⟨(initialSegment z).2 a,fun ⟨b,hb,h⟩ => (initialSegment z).1 b hb a h⟩
  exact ⟨he,he ▸ hc⟩


@[simp] theorem name_ofName (X : Set ℕ) : name (ofName X) = X := by
  ext n
  have aux (i j : ℕ) : pairT i j ∈ name (ofName X) ↔ pairT i j ∈ X := by
    cases i with
    | zero => exact (bits (ofName X) j 0).1
    | succ i => exact (bits (ofName X) i j).2
  simpa only [(reconstruction n).1] using aux (fstT n) (sndT n)

@[simp] theorem ofName_name (c : Code) : ofName (name c) = c :=
  name_injective (name_ofName _)

theorem coding : Expected.coding :=
  ⟨ofName_name,name_ofName,fun c => by simp [woNames]⟩

end
end PC2D1.FND05.KBOrder
