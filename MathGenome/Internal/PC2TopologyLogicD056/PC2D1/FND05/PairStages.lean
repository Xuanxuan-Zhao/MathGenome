import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PairStages
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.StageApprox

namespace PC2D1.FND05.PairStages
open FND04 PairData Oracle StageApprox Enumeration
noncomputable section

theorem first_none {n : ℕ} {p : ℕ → Bool} :
    first n p = none ↔ ∀ i < n, p i = false := by
  suffices ∀ l : List ℕ, l.foldr (fun i r => cond (p i) (some i) r) none = none ↔
      ∀ i ∈ l, p i = false by simpa [first] using this (List.range n)
  intro l
  induction l with
  | nil => simp
  | cons i l ih => cases h : p i <;> simp [h] at ih ⊢; exact ih

theorem first_some {n x : ℕ} {p : ℕ → Bool} (h : first n p = some x) :
    x < n ∧ p x = true ∧ ∀ i < x, p i = false := by
  have aux (l : List ℕ) (hl : l.Pairwise (· < ·))
      (he : l.foldr (fun i r => cond (p i) (some i) r) none = some x) :
      x ∈ l ∧ p x = true ∧ ∀ i ∈ l, i < x → p i = false := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hl
      cases hp : p a with
      | true =>
        simp [hp] at he
        subst x
        exact ⟨by simp,hp,fun i hi hi' => by
          rcases List.mem_cons.mp hi with rfl|hm
          · omega
          · exact (Nat.lt_asymm hi' (ha i hm)).elim⟩
      | false =>
        obtain ⟨hm,hy,hz⟩ := ih ht (by simpa [hp] using he)
        exact ⟨.tail _ hm,hy,fun i hi hi' => by
          rcases List.mem_cons.mp hi with rfl|hi
          · exact hp
          · exact hz i hi hi'⟩
  obtain ⟨hm,hy,hz⟩ := aux _ List.pairwise_lt_range h
  have hx := List.mem_range.mp hm
  exact ⟨hx,hy,fun i hi => hz i (List.mem_range.mpr (hi.trans hx)) hi⟩

theorem first_exists {n : ℕ} {p : ℕ → Bool} :
    (first n p).isSome = true ↔ ∃ i < n, p i = true := by
  cases h : first n p with
  | none => simp
            exact fun i hi => first_none.mp h i hi
  | some x => exact iff_of_true rfl ⟨x,(first_some h).1,(first_some h).2.1⟩

theorem peak_le {α : Type} (l : List α) (f : α → ℕ) (r : ℕ) :
    peak l f ≤ r ↔ ∀ i ∈ l, f i ≤ r := by
  induction l with
  | nil => simp [peak]
  | cons i l ih => simp [peak] at ih ⊢; exact fun _ => ih

theorem pools : Expected.pools := by
  constructor
  · intro a r
    let c := Encodable.encode a
    have h := (Pair.reconstruction (pairT c (r+1))).2.2
    rw [(Pair.projections ..).2] at h
    exact ⟨_,h,decide_eq_true (Pair.projections c (r+1)).1⟩
  · intro a b x h k
    exact Encodable.encode_injective ((of_decide_eq_true h).symm.trans (of_decide_eq_true k))

theorem trial_output (s l n x i) :
    output (trial s l n x i) = phiStage (index n i) (oracleSet l i) x s :=
  (correspondence ..).2

theorem trial_log (s l n x i) :
    (trial s l n x i).2 = (stage (index n i) (full (oracleSet l i)) x s).log :=
  congrArg Prod.snd (correspondence ..).1

theorem agreement : Expected.agreement := by
  intro s l n h
  constructor
  · simp only [agreesTo, Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, first_none,
      Bool.not_eq_false', Nat.lt_succ_iff, good, Bool.and_eq_true, decide_eq_true_eq,
      trial_output, Option.isSome_iff_exists]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro _
    constructor
    · rintro ⟨⟨y,hy⟩,he⟩
      exact ⟨y,fun i => by cases i; exact hy; exact he.symm.trans hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨⟨y,hy false⟩,(hy false).trans (hy true).symm⟩
  · intro r
    simp only [uses, peak_le, List.mem_range, Nat.lt_succ_iff, max_le_iff, trial_log,
      Bool.forall_bool]

private theorem splitAtBit {a : Node} {j : ℕ} {i : Bool} (h : a[j]? = some i) :
    a = a.take j ++ i :: a.drop (j+1) := by
  obtain ⟨hj,hi⟩ := List.getElem?_eq_some_iff.mp h
  rw [← hi, ← List.drop_eq_getElem_cons hj, List.take_append_drop]

theorem rules : Expected.rules := by
  intro a b
  simp only [protect,first_exists,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,⟨hb,he⟩,ha|ha⟩
    · exact Or.inl ⟨_,_,splitAtBit hb,by rw [← he, ← ha, List.take_length]⟩
    · exact Or.inr ⟨_,_,_,splitAtBit hb,by rw [← he]; exact splitAtBit ha⟩
  · rintro (⟨p,t,rfl,hp⟩|⟨p,t,u,rfl,rfl⟩) <;>
      exact ⟨p.length,by simp,by simp_all⟩

theorem exactBound : Expected.exactBound := by
  intro book b r
  rw [bound,peak_le]
  constructor
  · intro h a ha
    cases he : book.lookup a with
    | none => simp [readBook,he]
    | some v =>
      obtain ⟨p,t,ht,_⟩ := List.lookup_eq_some_iff.mp he
      simpa [ha] using h (a,v) (by rw [ht]; simp)
  · intro h z _
    cases he : protect z.1 b
    · simp
    · exact h _ he

theorem walk_length (s d n) : (walk s d n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk,visit]; split_ifs <;> simp [ih]

theorem updates : Expected.updates := by
  intro s n a
  refine ⟨walk_length ..,?_⟩
  rw [walk]
  simp only [visit]
  split_ifs <;> simp_all [readBook,List.lookup_cons]
  split <;> simp_all

theorem entry_step (s) : (state (s+1)).2 = commit (state s).2 (action s) := by
  rw [state]; rfl

theorem book_step (s) : (state (s+1)).1 = (path s).2 := by rw [state]; rfl

theorem entries_mono {s t : ℕ} (h : s ≤ t) : (state s).2.Sublist (state t).2 := by
  induction t, h using Nat.le_induction with
  | base => exact .refl _
  | succ t _ ih =>
    rw [entry_step]
    cases action t with
    | none => exact ih
    | some z => exact .cons _ ih

theorem mem_set (i s x) : x ∈ sets i s ↔ ∃ z ∈ (state s).2, side z.1 = i ∧ z.2 = x := by
  change member _ _ _ = true ↔ _
  generalize (state s).2 = l
  induction l with
  | nil => simp [member]
  | cons z l ih => simp [member] at ih ⊢; exact or_congr Iff.rfl ih

theorem sets_mono (i) : Monotone (sets i) := by
  intro s t h x hx
  obtain ⟨z,hz,he⟩ := (mem_set ..).mp hx
  exact (mem_set ..).mpr ⟨z,(entries_mono h).subset hz,he⟩

theorem action_none (s) :
    action s = none ↔ ∀ n ≤ s, eligible s (state s).2 (path s) n = false := by
  unfold action chooseEntry
  cases he : first (s+1) (eligible s (state s).2 (path s)) with
  | none => simpa [Nat.lt_succ_iff] using (iff_of_true (show Option.bind (none : Option ℕ)
      (fun n => (witness s (path s) n).map (fun x => (n,x))) = none from rfl) (first_none.mp he))
  | some n =>
    obtain ⟨hn,hp,_⟩ := first_some he
    have hw := (Bool.and_eq_true_iff.mp hp).2
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hw
    simp [hx]
    exact ⟨n,Nat.le_of_lt_succ hn,hp⟩

theorem selection : Expected.selection := by
  intro s
  refine ⟨action_none s,?_⟩
  intro n x he
  have hs := he
  unfold action chooseEntry at hs
  obtain ⟨m,hm,hmx⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨y,hy,hxy⟩ := Option.map_eq_some_iff.mp hmx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
  obtain ⟨hn,hp,hl⟩ := first_some hm
  obtain ⟨hx,hq,hmin⟩ := first_some hy
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hp
  obtain ⟨hb,hg⟩ := Bool.and_eq_true_iff.mp hq
  have hent : (state (s+1)).2 = (m,y) :: (state s).2 := by rw [entry_step,he]; rfl
  refine ⟨Nat.le_of_lt_succ hn,hp.1.1,?_,hl,Nat.le_of_lt_succ hx,hb,hg,?_,?_,?_,?_⟩
  · simpa [flag] using hp.1.2
  · intro z hz hz'
    simpa [hz'] using hmin z hz
  · intro a ha
    rw [book_step]
    have hr := (exactBound (path s).2 ((path s).1.take m) _).mp le_rfl a ha
    exact lt_of_le_of_lt hr (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hg).1).1)
  · intro t ht
    have hm' : (m,y) ∈ (state t).2 := (entries_mono (show s+1 ≤ t from ht)).subset
      (by rw [hent]; simp)
    exact ⟨List.lookup_isSome_iff.mpr ⟨_,hm',by simp⟩,(mem_set ..).mpr ⟨_,hm',rfl,rfl⟩⟩
  · intro i
    ext z
    by_cases hi : side m = i <;> simp [hi,mem_set,hent, Ne.symm, eq_comm]

section Primitive
variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem first_pr {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) : Primrec (fun a => first (n a) (p a)) :=
  Primrec.list_foldr (Primrec.list_range.comp hn) (.const none)
    (Primrec.cond (hp.comp .fst (Primrec.fst.comp .snd))
      (Primrec.option_some.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂

private theorem peak_pr {l : α → List β} {f : α → β → ℕ}
    (hl : Primrec l) (hf : Primrec₂ f) : Primrec (fun a => peak (l a) (f a)) :=
  Primrec.list_foldr hl (.const 0)
    (Primrec.nat_max.comp (hf.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂

theorem pool_pr : Primrec₂ pool :=
  (Primrec.eq.comp (Pair.fstT_pr.comp .snd) (Primrec.encode.comp .fst)).decide.to₂

theorem readBook_pr : Primrec₂ readBook := by
  apply (Primrec.option_getD.comp (Primrec.listLookup.comp (@Primrec.snd Book Node _ _) .fst) (.const (0,0))).to₂.of_eq
  intro b a
  unfold readBook
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨k,v⟩ := z
    simp only [List.lookup_cons] at ih ⊢
    split <;> split <;> simp_all

theorem side_pr : Primrec side :=
  (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp .id (.const 2)) (.const 2))
    (.const 1)).decide

theorem member_pr {l : α → Entries} {i : α → Bool} {x : α → ℕ}
    (hl : Primrec l) (hi : Primrec i) (hx : Primrec x) :
    Primrec (fun a => member (l a) (i a) (x a)) := by
  have z : Primrec (fun a : α × (ℕ × ℕ) × Bool => a.2.1) := Primrec.fst.comp .snd
  exact Primrec.list_foldr hl (.const false) (Primrec.or.comp
    (Primrec.and.comp (Primrec.beq.comp (side_pr.comp (Primrec.fst.comp z)) (hi.comp .fst))
      (Primrec.eq.comp (Primrec.snd.comp z) (hx.comp .fst)).decide) (Primrec.snd.comp .snd)).to₂

theorem bit_member (l i x) : bit (oracleSet l i) x = member l i x := by
  by_cases h : member l i x = true <;> simp [bit,oracleSet,h]

theorem trial_pr {s : α → ℕ} {l : α → Entries} {n x : α → ℕ} {i : α → Bool}
    (hs : Primrec s) (hl : Primrec l) (hn : Primrec n) (hx : Primrec x) (hi : Primrec i) :
    Primrec (fun a => trial (s a) (l a) (n a) (x a) (i a)) := by
  have ha : Primrec₂ (fun a : Entries × Bool => full (oracleSet a.1 a.2)) := by
    apply (Primrec.option_some.comp (member_pr (Primrec.fst.comp .fst)
      (Primrec.snd.comp .fst) .snd)).to₂.of_eq
    intro a x
    simp [full, bit_member]
  have k := Primrec.nat_div.comp hn (.const 2)
  have e := Primrec.cond hi (Pair.sndT_pr.comp k) (Pair.fstT_pr.comp k)
  exact (uniform _ ha).2.comp (e.pair ((hl.pair hi).pair (hx.pair hs)))

theorem use_pr : Primrec use := by
  have h : Primrec (fun l : Log => peak l fun z => z.1+1) :=
    peak_pr .id (Primrec.succ.comp (Primrec.fst.comp .snd)).to₂
  apply h.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons z l ih => rw [use, ← ih]; rfl

theorem agrees_pr {s : α → ℕ} {l : α → Entries} {n h : α → ℕ}
    (hs : Primrec s) (hl : Primrec l) (hn : Primrec n) (hh : Primrec h) :
    Primrec (fun a => agreesTo (s a) (l a) (n a) (h a)) := by
  have out (i : Bool) : Primrec (fun a : α × ℕ =>
      output (trial (s a.1) (l a.1) (n a.1) a.2 i)) :=
    output_pr.comp (trial_pr (hs.comp .fst) (hl.comp .fst) (hn.comp .fst) .snd (.const i))
  have g := Primrec.and.comp (Primrec.option_isSome.comp (out false))
    (Primrec.eq.comp (out false) (out true)).decide
  exact Primrec.not.comp (Primrec.option_isSome.comp
    (first_pr (Primrec.succ.comp hh) (Primrec.not.comp g).to₂))

theorem uses_pr {s : α → ℕ} {l : α → Entries} {n h : α → ℕ}
    (hs : Primrec s) (hl : Primrec l) (hn : Primrec n) (hh : Primrec h) :
    Primrec (fun a => uses (s a) (l a) (n a) (h a)) := by
  have u (i : Bool) : Primrec (fun a : α × ℕ =>
      use (trial (s a.1) (l a.1) (n a.1) a.2 i).2) :=
    use_pr.comp (Primrec.snd.comp (trial_pr (hs.comp .fst) (hl.comp .fst)
      (hn.comp .fst) .snd (.const i)))
  exact peak_pr (Primrec.list_range.comp (Primrec.succ.comp hh))
    (Primrec.nat_max.comp (u false) (u true)).to₂

theorem protect_pr : Primrec₂ protect := by
  have a : Primrec (fun z : (Node × Node) × ℕ => z.1.1) := Primrec.fst.comp .fst
  have b : Primrec (fun z : (Node × Node) × ℕ => z.1.2) := Primrec.snd.comp .fst
  have test := Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (Primrec.list_getElem?.comp b .snd) (.const (some true))).decide
    (Primrec.eq.comp (Primrec.list_take.comp .snd a) (Primrec.list_take.comp .snd b)).decide)
    (Primrec.or.comp (Primrec.eq.comp (Primrec.list_length.comp a) .snd).decide
      (Primrec.eq.comp (Primrec.list_getElem?.comp a .snd) (.const (some false))).decide)
  exact (Primrec.option_isSome.comp
    (first_pr (Primrec.list_length.comp .snd) test.to₂)).to₂

theorem bound_pr : Primrec₂ bound := by
  have a : Primrec (fun z : (Book × Node) × Node × ℕ × ℕ => z.2.1) := Primrec.fst.comp .snd
  exact (peak_pr .fst (Primrec.cond (protect_pr.comp a (Primrec.snd.comp .fst))
    (Primrec.snd.comp (readBook_pr.comp (Primrec.fst.comp .fst) a)) (.const 0)).to₂).to₂

theorem witness_pr {s n : α → ℕ} {q : α → PathData}
    (hs : Primrec s) (hq : Primrec q) (hn : Primrec n) :
    Primrec (fun a => witness (s a) (q a) (n a)) := by
  have b := Primrec.list_take.comp hn (Primrec.fst.comp hq)
  have r := bound_pr.comp (Primrec.snd.comp hq) b
  have t : Primrec (fun p : α × ℕ => (n p.1 / 4,p.2,s p.1)) :=
    ((Primrec.nat_div.comp hn (.const 4)).comp .fst).pair (.pair .snd (hs.comp .fst))
  have c := Primrec.and.comp (Primrec.and.comp (Primrec.nat_lt.comp (r.comp .fst) .snd).decide
    (Primrec.eq.comp (BoundedRun.H_pr.comp t) (.const 1)).decide)
    (Primrec.eq.comp (BoundedRun.V_pr.comp t) (.const 0)).decide
  exact first_pr (Primrec.succ.comp hs)
    (Primrec.and.comp (pool_pr.comp (b.comp .fst) .snd) c).to₂

theorem choose_pr {s : α → ℕ} {l : α → Entries} {q : α → PathData}
    (hs : Primrec s) (hl : Primrec l) (hq : Primrec q) :
    Primrec (fun a => chooseEntry (s a) (l a) (q a)) := by
  have w : Primrec (fun a : α × ℕ => witness (s a.1) (q a.1) a.2) :=
    witness_pr (hs.comp .fst) (hq.comp .fst) .snd
  have e : Primrec₂ (fun a => eligible (s a) (l a) (q a)) :=
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 2)) (.const 1)).decide
      (Primrec.not.comp (Primrec.option_isSome.comp (Primrec.listLookup.comp .snd (hl.comp .fst)))))
      (Primrec.option_isSome.comp w)).to₂
  exact Primrec.option_bind (first_pr (Primrec.succ.comp hs) e)
    (Primrec.option_map w ((Primrec.snd.comp .fst).pair .snd).to₂).to₂

theorem walk_pr : Primrec₂ (fun z : ℕ × Data => walk z.1 z.2) := by
  have hv : Primrec₂ (fun z : ℕ × Data => fun t : ℕ × PathData => visit z.1 z.2 t.1 t.2) := by
    have s : Primrec (fun p : (ℕ × Data) × ℕ × PathData => p.1.1) := Primrec.fst.comp .fst
    have d : Primrec (fun p : (ℕ × Data) × ℕ × PathData => p.1.2) := Primrec.snd.comp .fst
    have n : Primrec (fun p : (ℕ × Data) × ℕ × PathData => p.2.1) := Primrec.fst.comp .snd
    have q : Primrec (fun p : (ℕ × Data) × ℕ × PathData => p.2.2) := Primrec.snd.comp .snd
    have a := Primrec.fst.comp q
    have b := Primrec.snd.comp q
    have v := readBook_pr.comp (Primrec.fst.comp d) a
    have h := Primrec.fst.comp v
    have l := Primrec.snd.comp d
    have u := Primrec.nat_max.comp (Primrec.snd.comp v) (uses_pr s l n h)
    have b' := Primrec.list_cons.comp (a.pair ((Primrec.succ.comp h).pair u)) b
    have leftPath := Primrec.list_concat.comp a (.const false)
    exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp n (.const 2)) (.const 0))
      (Primrec.ite (Primrec.eq.comp (agrees_pr s l n h) (.const true))
        (leftPath.pair b') ((Primrec.list_concat.comp a (.const true)).pair b))
      (leftPath.pair b)).to₂
  have base : Primrec (fun z : ℕ × Data => (([] : Node),z.2.1)) :=
    Primrec.pair (.const []) (Primrec.fst.comp .snd)
  apply (Primrec.nat_rec base hv).of_eq
  intro z n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (visit z.1 z.2 n) ih

theorem fullWalk_pr : Primrec₂ (fun s d => walk s d (s+1)) :=
  (walk_pr.comp .id (Primrec.succ.comp .fst)).to₂

theorem step_pr : Primrec₂ step := by
  have q : Primrec (fun p : ℕ × Data => walk p.1 p.2 (p.1+1)) := fullWalk_pr.comp .fst .snd
  have l : Primrec (fun p : ℕ × Data => p.2.2) := Primrec.snd.comp .snd
  exact ((Primrec.snd.comp q).pair (Primrec.option_casesOn (choose_pr .fst l q) l
    (Primrec.list_cons.comp .snd (l.comp .fst)).to₂)).to₂

theorem state_pr : Primrec state := by
  have g : Primrec₂ (fun _ : ℕ => fun p : ℕ × Data => step p.1 p.2) :=
    (step_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  apply ((Primrec.nat_rec (.const (([],[]) : Data)) g).comp (.const 0) .id).of_eq
  intro s
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg (step s) ih

theorem path_pr : Primrec path := fullWalk_pr.comp .id state_pr

theorem action_pr : Primrec action :=
  choose_pr .id (Primrec.snd.comp state_pr) path_pr

theorem presentation (i) : Presentation (sets i) (finalSet i) := by
  refine ⟨?_,?_,sets_mono i,rfl⟩
  · have h : Primrec₂ (fun s x => member (state s).2 i x) :=
      (member_pr (Primrec.snd.comp (state_pr.comp .fst)) (.const i) .snd).to₂
    exact (h.of_eq fun s x => (bit_member (state s).2 i x).symm).to_comp
  · intro s
    apply ((List.finite_toSet ((state s).2.map Prod.snd))).subset
    intro x hx
    obtain ⟨z,hz,_,he⟩ := (mem_set ..).mp hx
    exact List.mem_map.mpr ⟨_,hz,he⟩

theorem effective : Expected.effective := by
  refine ⟨state_pr,path_pr,action_pr,readBook_pr,protect_pr,bound_pr,pool_pr,?_,
    fun i => ⟨presentation i,enumerableUnion _ _ (presentation i)⟩⟩
  exact trial_pr .fst (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))

end Primitive

theorem walk_take (s d) {n t : ℕ} (h : n ≤ t) :
    (walk s d t).1.take n = (walk s d n).1 := by
  induction t,h using Nat.le_induction with
  | base => exact List.take_of_length_le (walk_length ..).le
  | succ t ht ih =>
    have hl : n ≤ (walk s d t).1.length := by rwa [walk_length]
    rw [walk]
    simp only [visit]
    split_ifs <;> rw [List.take_append_of_le_length hl, ih]

theorem path_take (s) {n : ℕ} (h : n ≤ s+1) :
    (path s).1.take n = (walk s (state s) n).1 := walk_take _ _ h

/-- A record changes exactly at the unique visit to its level, on expansion. -/
theorem stage_update (s : ℕ) (a : Node) :
    let v := readBook (state s).1 a
    readBook (state (s+1)).1 a =
      if a.length ≤ s ∧ a = (path s).1.take a.length ∧ a.length % 2 = 0 ∧
        agreesTo s (state s).2 a.length v.1 = true
      then (v.1+1,max v.2 (uses s (state s).2 a.length v.1))
      else v := by
  have aux (t : ℕ) :
      let v := readBook (state s).1 a
      readBook (walk s (state s) t).2 a =
        if a.length < t ∧ a = (walk s (state s) a.length).1 ∧ a.length % 2 = 0 ∧
          agreesTo s (state s).2 a.length v.1 = true
        then (v.1+1,max v.2 (uses s (state s).2 a.length v.1))
        else v := by
    induction t with
    | zero => simp [walk]
    | succ t ih =>
      rw [(updates s t a).2,ih]
      by_cases he : a = (walk s (state s) t).1
      · simp [he,walk_length]
      · by_cases hl : a.length = t
        · simp [hl,he]
        · have ht : a.length < t+1 ↔ a.length < t := by omega
          simp [he,ht]
  rw [book_step]
  unfold path
  rw [aux]
  by_cases h : a.length ≤ s
  · simp only [walk_take _ _ (Nat.le_succ_of_le h), Nat.lt_succ_iff]
  · simp [h]

theorem even_level (e j : ℕ) :
    ∃! n, n % 2 = 0 ∧ index n false = e ∧ index n true = j := by
  refine ⟨2 * pairT e j,by simp [index],?_⟩
  rintro n ⟨hn,hf,ht⟩
  change fstT (n/2) = e at hf
  change sndT (n/2) = j at ht
  rw [← hf, ← ht, (Pair.reconstruction _).1]
  omega

theorem odd_level (k : ℕ) (i : Bool) :
    ∃! n, n % 2 = 1 ∧ n / 4 = k ∧ side n = i := by
  cases i
  · refine ⟨4*k+1,?_,?_⟩
    · simp [side]; omega
    · intro n hn; simp [side] at hn; omega
  · refine ⟨4*k+3,?_,?_⟩
    · simp [side]; omega
    · intro n hn; simp [side] at hn; omega

end
end PC2D1.FND05.PairStages
