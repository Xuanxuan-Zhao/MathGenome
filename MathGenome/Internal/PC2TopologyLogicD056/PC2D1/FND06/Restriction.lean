import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Restriction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_01
import Mathlib.Topology.GDelta.Basic

namespace PC2D1.FND06.Restriction
open GameRules C06_01
open PC2D1.FND05.SequenceTrees (Word body initial cylinder length_initial)
open PC2D1.FND05.SequenceTrees renaming Tree → Tr, Stream → Run
open scoped List
universe u
variable {M : Type u} {T S W : Tr M} {p s t : Word M} {A B : Set (Run M)}

private theorem ip (x : Run M) {i j : ℕ} (h : i ≤ j) : initial x i <+: initial x j := by
  refine List.prefix_iff_getElem.mpr ⟨by simpa using h, ?_⟩
  intros
  simp [initial]

private theorem past (h : p <+: s) (ne : p ≠ s) : p.length < s.length :=
  lt_of_le_of_ne h.length_le (fun e => ne (h.eq_of_length e))

private theorem child (h : p <+: s) (ne : p ≠ s) : ∃ a, p ++ [a] <+: s := by
  obtain ⟨l,rfl⟩ := h
  cases l with
  | nil => simp at ne
  | cons a l => exact ⟨a,l,by simp⟩

private def Local (T : Tr M) (s : Word M) (E : M → Prop) :=
  (∃ a, E a) ∧ (∀ a, E a → s ++ [a] ∈ T.val) ∧
  (turn s ≠ .I → ∀ a, s ++ [a] ∈ T.val → E a) ∧
  (turn s = .I → ∀ a b, E a → E b → a = b)

private def Cert (T : Tr M) (A : Set (Run M)) (p : Word M) (W : Tr M) :=
  p ∈ T.val ∧ p ∈ W.val ∧
  (∀ s ∈ W.val, p <+: s → Local T s (fun a => s ++ [a] ∈ W.val)) ∧
  ∀ x ∈ body W, initial x p.length = p → x ∈ A

private def Win (T : Tr M) (A : Set (Run M)) (p : Word M) := ∃ W, Cert T A p W

private theorem later {x : Run M} {k : ℕ} (h : ∀ i ≥ k, initial x i ∈ W.val) :
    x ∈ body W := fun i => W.property (ip x (le_max_left i k)) (h _ (le_max_right i k))

private theorem Cert.sub (h : Cert T A p W) (hs : s ∈ W.val) (ps : p <+: s) :
    s ∈ T.val := by
  by_cases e : p = s
  · exact e ▸ h.1
  obtain ⟨a,l,el⟩ := child ps e
  rw [← el] at hs ⊢
  induction l using List.reverseRecOn with
  | nil => simp only [List.append_nil] at hs ⊢; exact (h.2.2.1 p h.2.1 (List.prefix_refl _)).2.1 a hs
  | append_singleton l b ih =>
    rw [← List.append_assoc] at hs ⊢
    exact (h.2.2.1 _ (W.property (List.prefix_append _ _) hs)
      (List.prefix_append_of_prefix (List.prefix_append _ _))).2.1 b hs

private def cone (W : Tr M) (p : Word M) : Tr M :=
  ⟨{s | s ∈ W.val ∧ (s <+: p ∨ p <+: s)}, by
    rintro s t h ⟨ht,h'|h'⟩
    · exact ⟨W.property h ht,.inl (h.trans h')⟩
    · exact ⟨W.property h ht,List.prefix_or_prefix_of_prefix h h'⟩⟩

private theorem win_iff (G : Game M) : CanWin G p ↔ Win G.tree G.payoff p := by
  constructor
  · rintro ⟨hp,W,⟨⟨r,l,d,o⟩,u⟩,w⟩
    exact ⟨W,hp,r,fun s hs ps => ⟨d s hs,fun _ ha => (l ha).1,o s hs ps,
      fun e _ _ a b => (u s hs ps e).unique a b⟩,fun x hx _ => w x hx⟩
  rintro ⟨W,h⟩
  refine ⟨h.1,cone W p,⟨⟨⟨h.2.1,.inl (List.prefix_refl _)⟩,?_,?_,?_⟩,?_⟩,?_⟩
  · rintro s ⟨hs,hh⟩
    exact ⟨hh.elim (fun e => G.tree.property e h.1) (h.sub hs),hh⟩
  · rintro s ⟨hs,hh⟩
    by_cases ps : p <+: s
    · obtain ⟨a,ha⟩ := (h.2.2.1 s hs ps).1
      exact ⟨a,ha,.inr (List.prefix_append_of_prefix ps)⟩
    obtain ⟨a,ha⟩ := child (hh.resolve_right ps) (fun e => ps (e ▸ List.prefix_refl _))
    exact ⟨a,W.property ha h.2.1,.inl ha⟩
  · intro s hs ps e a ha
    exact ⟨(h.2.2.1 s hs.1 ps).2.2.1 e a ha,.inr (List.prefix_append_of_prefix ps)⟩
  · intro s hs ps e
    obtain ⟨a,ha⟩ := (h.2.2.1 s hs.1 ps).1
    exact ⟨a,⟨ha,.inr (List.prefix_append_of_prefix ps)⟩,
      fun b hb => (h.2.2.1 s hs.1 ps).2.2.2 e b a hb.1 ha⟩
  · intro x hx
    apply h.2.2.2 x (fun i => (hx i).1)
    rcases (hx p.length).2 with e|e
    · exact e.eq_of_length (length_initial ..)
    · exact (e.eq_of_length (length_initial ..).symm).symm

private def build (T : Tr M) (p : Word M) (E : Word M → M → Prop) : Tr M :=
  ⟨{s | s ∈ (cone T p).val ∧ ∀ t a, p <+: t → t ++ [a] <+: s → E t a},
    fun _ _ h hs => ⟨(cone T p).property h hs.1,fun t a pt ta => hs.2 t a pt (ta.trans h)⟩⟩

variable {E : Word M → M → Prop}

private theorem base (hp : p ∈ T.val) : p ∈ (build T p E).val := by
  refine ⟨⟨hp,.inl (List.prefix_refl _)⟩,?_⟩
  intro t a pt ta
  have := pt.length_le
  have h := ta.length_le
  simp at h
  omega

private theorem edge (hs : s ∈ (build T p E).val) (ps : p <+: s) (a : M) :
    s ++ [a] ∈ (build T p E).val ↔ s ++ [a] ∈ T.val ∧ E s a := by
  refine ⟨fun h => ⟨h.1.1,h.2 s a ps (List.prefix_refl _)⟩,?_⟩
  rintro ⟨ha,e⟩
  refine ⟨⟨ha,.inr (List.prefix_append_of_prefix ps)⟩,?_⟩
  intro t b pt tb
  rcases List.prefix_concat_iff.mp tb with eq|h
  · have et := List.append_inj_left' eq rfl
    subst t
    simpa using (show E s b from (by
      have : b = a := by simpa using eq
      exact this.symm ▸ e))
  exact hs.2 t b pt h

private theorem reach {I : Word M → Prop} (i : I p)
    (step : ∀ s, p <+: s → I s → ∀ a, s ++ [a] ∈ T.val → E s a → I (s ++ [a]))
    (hs : s ∈ (build T p E).val) (ps : p <+: s) : I s := by
  obtain ⟨l,rfl⟩ := ps
  induction l using List.reverseRecOn with
  | nil => simpa
  | append_singleton l a ih =>
    rw [← List.append_assoc] at hs ⊢
    have h := (build T p E).property (List.prefix_append _ _) hs
    exact step _ (List.prefix_append _ _) (ih h) a hs.1.1
      (hs.2 _ _ (List.prefix_append _ _) (List.prefix_refl _))

private theorem follows {x : Run M} (xp : initial x p.length = p) {i : ℕ}
    (hi : p.length ≤ i) : p <+: initial x i :=
  xp ▸ ip x hi

private theorem switch {D : Type u} (hp : p ∈ T.val)
    (d : D) (next : D → Word M → D) (moves : D → Word M → M → Prop)
    (I : D → Word M → Prop) (startI : I d p)
    (loc : ∀ z s, I z s → Local T s (moves z s))
    (step : ∀ z s, I z s → ∀ a, moves z s a → I (next z (s ++ [a])) (s ++ [a]))
    (endI : ∀ x ∈ body T, initial x p.length = p → ∀ f : ℕ → D, f p.length = d →
      (∀ i ≥ p.length, I (f i) (initial x i)) →
      (∀ i ≥ p.length, f (i+1) = next (f i) (initial x (i+1))) → x ∈ A) :
    Win T A p := by
  let loop (q : Word M × D) (a : M) : Word M × D :=
    (q.1 ++ [a], if p.length ≤ q.1.length then next q.2 (q.1 ++ [a]) else q.2)
  let F (s : Word M) := s.foldl loop ([],d)
  have fst (s : Word M) : (F s).1 = s := by
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton s a ih =>
      unfold F at *
      rw [List.foldl_append]
      exact congrArg (· ++ [a]) ih
  let g (s : Word M) := (F s).2
  have recg (s : Word M) (a : M) :
      g (s ++ [a]) = if p.length ≤ s.length then next (g s) (s ++ [a]) else g s := by
    have eq : F (s ++ [a]) = loop (F s) a := by simp [F]
    unfold g
    rw [eq]
    simp only [loop,fst]
  have init (s : Word M) (h : s.length ≤ p.length) : g s = d := by
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton s a ih =>
      simp at h
      rw [recg,ite_eq_right (by omega),ih (by omega)]
  let R := fun s => moves (g s) s
  have inv (s) (hs : s ∈ (build T p R).val) (ps : p <+: s) : I (g s) s := by
    refine reach (I := fun s => I (g s) s) (by rw [init p le_rfl]; exact startI) ?_ hs ps
    intro t pt ht a _ ha
    rw [recg,ite_eq_left pt.length_le]
    exact step _ _ ht a ha
  refine ⟨build T p R,hp,base hp,?_,?_⟩
  · intro s hs ps
    have L := loc _ _ (inv s hs ps)
    have eq : (fun a => s ++ [a] ∈ (build T p R).val) = moves (g s) s :=
      funext fun a => propext ((edge hs ps a).trans ⟨And.right,fun e => ⟨L.2.1 a e,e⟩⟩)
    rw [eq]
    exact L
  · intro x hx xp
    refine endI x (fun i => (hx i).1.1) xp (fun i => g (initial x i))
      (by rw [xp,init p le_rfl]) (fun i hi => inv _ (hx i) (follows xp hi)) ?_
    intro i hi
    rw [snoc,recg,ite_eq_left (by simpa using hi)]


private theorem onPath {x : Run M} {i : ℕ} (h : s <+: initial x i) :
    initial x s.length = s := by
  have hi := h.length_le
  rw [length_initial] at hi
  exact (List.prefix_of_prefix_length_le (ip x hi) h (length_initial ..).le).eq_of_length
    (length_initial ..)

private theorem paste (hp : p ∈ T.val) (R : Word M → Prop) (r : R p)
    (L : Word M → M → Prop) (loc : ∀ s, R s → Local T s (L s))
    (step : ∀ s, R s → ∀ a, L s a → R (s ++ [a]) ∨ Win T A (s ++ [a]))
    (done : ∀ x ∈ body T, initial x p.length = p →
      (∀ i ≥ p.length, R (initial x i)) → x ∈ A) : Win T A p := by
  classical
  let V (s : Word M) := if h : Win T A s then h.choose else T
  have cert (s) (h : Win T A s) : Cert T A s (V s) := by
    simp only [V,dite_eq_left h]
    exact h.choose_spec
  let next : Option (Word M) → Word M → Option (Word M)
    | none,t => if R t then none else some t
    | some q,_ => some q
  let moves : Option (Word M) → Word M → M → Prop
    | none,s => L s
    | some q,s => fun a => s ++ [a] ∈ (V q).val
  let I : Option (Word M) → Word M → Prop
    | none,s => R s
    | some q,s => Win T A q ∧ q <+: s ∧ s ∈ (V q).val
  refine switch hp none next moves I r ?_ ?_ ?_
  · rintro (_|q) s hs
    · exact loc s hs
    exact (cert q hs.1).2.2.1 s hs.2.2 hs.2.1
  · rintro (_|q) s hs a ha
    · by_cases e : R (s ++ [a])
      · simp only [next,ite_eq_left e]; exact e
      have w := (step s hs a ha).resolve_left e
      simp only [next,ite_eq_right e]
      exact ⟨w,List.prefix_refl _,(cert _ w).2.1⟩
    exact ⟨hs.1,List.prefix_append_of_prefix hs.2.1,ha⟩
  · intro x hx xp f _ inv recf
    by_cases h : ∀ i ≥ p.length, f i = none
    · apply done x hx xp
      intro i hi
      have := inv i hi
      rw [h i hi] at this
      exact this
    push Not at h
    obtain ⟨i,hi,e⟩ := h
    obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp e
    have st (j) (hj : i ≤ j) : f j = some q := by
      induction j, hj using Nat.le_induction with
      | base => exact hq
      | succ j hj ih => rw [recf j (hi.trans hj),ih]
    have k (j) (hj : i ≤ j) : I (some q) (initial x j) := st j hj ▸ inv j (hi.trans hj)
    exact (cert q (k i le_rfl).1).2.2.2 x (later (k := i) fun j hj => (k j hj).2.2)
      (onPath (k i le_rfl).2.1)

private theorem local_loss (pr : Pruned T) (hs : s ∈ T.val) (loss : ¬ Win T A s) :
    (∃ a, s ++ [a] ∈ T.val ∧ ¬ Win T A (s ++ [a])) ∧
    (turn s ≠ .II → ∀ a, s ++ [a] ∈ T.val → ¬ Win T A (s ++ [a])) := by
  classical
  have bad (L : M → Prop) (l : Local T s L) (w : ∀ a, L a → Win T A (s ++ [a])) : False := by
    apply loss
    refine paste hs (· = s) rfl (fun _ => L) (by rintro _ rfl; exact l)
      (by rintro _ rfl a ha; exact .inr (w a ha)) ?_
    intro x _ _ h
    have e := congrArg List.length (h (s.length+1) (by omega))
    simp at e
  have i (e : turn s ≠ .II) (a) (ha : s ++ [a] ∈ T.val) (w : Win T A (s ++ [a])) : False := by
    have eq : turn s = .I := by cases h : turn s <;> simp_all
    exact bad (· = a) ⟨⟨a,rfl⟩,by rintro _ rfl; exact ha,fun ne => (ne eq).elim,
      fun _ _ _ b c => b.trans c.symm⟩ (by rintro _ rfl; exact w)
  refine ⟨?_,i⟩
  by_cases e : turn s = .II
  · by_contra! h
    exact bad _ ⟨pr s hs,fun _ ha => ha,fun _ _ ha => ha,by simp [e]⟩ h
  obtain ⟨a,ha⟩ := pr s hs
  exact ⟨a,ha,i e a ha⟩

private def Q (T : Tr M) (p : Word M) (S : Tr M) :=
  p ∈ S.val ∧ S.val ⊆ (cone T p).val ∧ Pruned S ∧
    ∀ s ∈ S.val, p <+: s → turn s ≠ .II → ∀ a, s ++ [a] ∈ T.val → s ++ [a] ∈ S.val

private theorem buildQ (hp : p ∈ T.val)
    (l : ∀ s ∈ (build T p E).val, p <+: s →
      (∃ a, s ++ [a] ∈ T.val ∧ E s a) ∧
      (turn s ≠ .II → ∀ a, s ++ [a] ∈ T.val → E s a)) : Q T p (build T p E) := by
  refine ⟨base hp,fun _ hs => hs.1,?_,fun s hs ps e a ha =>
    (edge hs ps a).mpr ⟨ha,(l s hs ps).2 e a ha⟩⟩
  intro s hs
  by_cases ps : p <+: s
  · obtain ⟨a,ha⟩ := (l s hs ps).1
    exact ⟨a,(edge hs ps a).mpr ha⟩
  obtain ⟨a,ha⟩ := child (hs.1.2.resolve_right ps) (fun e => ps (e ▸ List.prefix_refl _))
  exact ⟨a,(build T p E).property ha (base hp)⟩


private theorem fullLoss (pr : Pruned T) (hp : p ∈ T.val) (h : ¬ Win T A p) :
    ∃ S, Q T p S ∧ (∀ s, s ∈ S.val ↔ s ∈ (cone T p).val ∧
      ∀ t, p <+: t → t <+: s → ¬ Win T A t) ∧
      ∀ s ∈ S.val, p <+: s → ¬ Win S A s := by
  classical
  let E := fun (s : Word M) (a : M) => ¬ Win T A (s ++ [a])
  let U := build T p E
  have loss (s) (hs : s ∈ U.val) (ps : p <+: s) : ¬ Win T A s :=
    reach (I := fun s => ¬ Win T A s) h (fun _ _ _ _ _ e => e) hs ps
  have q : Q T p U := buildQ hp (fun s hs ps => local_loss pr hs.1.1 (loss s hs ps))
  refine ⟨U,q,?_,?_⟩
  · intro s
    exact ⟨fun hs => ⟨hs.1,fun t pt ts => loss t (U.property ts hs) pt⟩,
      fun hs => ⟨hs.1,fun t a pt ta => hs.2 _ (List.prefix_append_of_prefix pt) ta⟩⟩
  · rintro s hs ps ⟨W,w⟩
    let R := fun t => t ∈ W.val ∧ s <+: t
    let L := fun (t : Word M) (a : M) => t ++ [a] ∈ W.val ∨
      (turn t ≠ .I ∧ t ++ [a] ∈ T.val ∧ t ++ [a] ∉ U.val)
    apply loss s hs ps
    refine paste hs.1.1 R ⟨w.2.1,List.prefix_refl _⟩ L ?_ ?_ ?_
    · rintro t ⟨ht,st⟩
      obtain ⟨⟨a,ha⟩,l,o,u⟩ := w.2.2.1 t ht st
      refine ⟨⟨a,.inl ha⟩,fun b hb => hb.elim (fun e => (l b e).1.1) (fun e => e.2.1),?_,?_⟩
      · intro ne b hb
        by_cases e : t ++ [b] ∈ U.val
        · exact .inl (o ne b e)
        exact .inr ⟨ne,hb,e⟩
      · intro e b c hb hc
        exact u e b c (hb.resolve_right (fun k => k.1 e)) (hc.resolve_right (fun k => k.1 e))
    · rintro t ⟨ht,st⟩ a (ha|⟨_,ha,ne⟩)
      · exact .inl ⟨ha,List.prefix_append_of_prefix st⟩
      right
      by_contra hn
      exact ne ((edge (w.sub ht st) (ps.trans st) a).mpr ⟨ha,hn⟩)
    · exact fun x _ xp inv => w.2.2.2 x (later (k := s.length) fun j hj => (inv j hj).1) xp

private theorem mono (h : Win T A p) (ab : A ⊆ B) : Win T B p := by
  obtain ⟨W,r,l,d,w⟩ := h
  exact ⟨W,r,l,d,fun x hx e => ab (w x hx e)⟩

theorem nonlosing (G : Game M) (p : Subgame G) (h : ¬ CanWin G p.val) :
    ∃ S : Tr M, ∃ r : [] ∈ S.val, ∃ d : Pruned S,
      QuasistrategyAt G p .II S ∧
      (∀ s, s ∈ S.val ↔ s ∈ (subgameTree G p).val ∧
        ∀ t, p.val <+: t → t <+: s → ¬ CanWin G t) ∧
      ∀ s ∈ S.val, p.val <+: s → ¬ CanWin (restricted G S r d) s := by
  obtain ⟨S,q,m,n⟩ := fullLoss G.pruned p.property (mt (win_iff G).mpr h)
  refine ⟨S,S.property List.nil_prefix q.1,q.2.2.1,q,?_,?_⟩
  · intro s
    simp only [win_iff]
    exact m s
  · intro s hs ps w
    exact n s hs ps (mono ((win_iff _).mp w) (fun _ a => a.1))


private def Good (T : Tr M) (A B : Set (Run M)) (p : Word M) :=
  ∃ S, Q T p S ∧ Disjoint (body S) B ∧ ¬ Win S A p

private theorem Q.path (q : Q T p S) {x : Run M} (hx : x ∈ body S) :
    x ∈ body T ∧ initial x p.length = p := by
  refine ⟨fun i => (q.2.1 (hx i)).1,?_⟩
  rcases (q.2.1 (hx p.length)).2 with e|e
  · exact e.eq_of_length (length_initial ..)
  exact onPath e

private theorem graft (q : Q T p S) (loss : ¬ Win S A p)
    (H : Word M → Prop) (early : ¬ ∃ t, t <+: p ∧ H t)
    (hit : ∀ s ∈ S.val, H s → Good T A B s)
    (cover : ∀ x ∈ body T, initial x p.length = p → x ∈ B →
      ∃ i ≥ p.length, H (initial x i)) : Good T A B p := by
  classical
  let V (t : Word M) := if h : Good T A B t then h.choose else T
  have spec (t) (ht : t ∈ S.val) (h : H t) :
      Q T t (V t) ∧ Disjoint (body (V t)) B ∧ ¬ Win (V t) A t := by
    simp only [V,dite_eq_left (hit t ht h)]
    exact (hit t ht h).choose_spec
  let clean (s : Word M) := ∀ t, t <+: s → ¬ H t
  let first (t : Word M) := t ∈ S.val ∧ H t ∧ ∀ u, u <+: t → H u → u = t
  have uniq {t u s : Word M} (ft : first t) (fu : first u) (ts : t <+: s) (us : u <+: s) :
      t = u := by
    rcases List.prefix_or_prefix_of_prefix ts us with h|h
    · exact fu.2.2 t h ft.2.1
    exact (ft.2.2 u h fu.2.1).symm
  let E := fun (s : Word M) (a : M) =>
    (clean s → s ++ [a] ∈ S.val) ∧ ∀ t, first t → t <+: s → s ++ [a] ∈ (V t).val
  let U := build T p E
  have hp := (q.2.1 q.1).1
  have pre (s) (hs : s ∈ U.val) (ps : p <+: s) (c : clean s) (a) :
      s ++ [a] ∈ U.val ↔ s ++ [a] ∈ S.val := by
    rw [edge hs ps]
    exact ⟨fun h => h.2.1 c,fun h => ⟨(q.2.1 h).1,fun _ => h,
      fun t ft ts => (c t ts ft.2.1).elim⟩⟩
  have post (s) (hs : s ∈ U.val) (ps : p <+: s) (t) (ft : first t) (ts : t <+: s) (a) :
      s ++ [a] ∈ U.val ↔ s ++ [a] ∈ (V t).val := by
    rw [edge hs ps]
    refine ⟨fun h => h.2.2 t ft ts,fun h => ⟨((spec t ft.1 ft.2.1).1.2.1 h).1,
      fun c => (c t ts ft.2.1).elim,?_⟩⟩
    intro u fu us
    rw [uniq fu ft us ts]
    exact h
  let R := fun s => (clean s ∧ s ∈ S.val) ∨ ∃ t, first t ∧ t <+: s ∧ s ∈ (V t).val
  have inv (s) (hs : s ∈ U.val) (ps : p <+: s) : R s := by
    refine reach (I := R) (.inl ⟨fun t tp h => early ⟨t,tp,h⟩,q.1⟩) ?_ hs ps
    rintro u pu (⟨c,_⟩|⟨t,ft,tu,_⟩) a _ e
    · have ha := e.1 c
      by_cases h : H (u ++ [a])
      · refine .inr ⟨_,⟨ha,h,?_⟩,List.prefix_refl _,(spec _ ha h).1.1⟩
        intro v hv hh
        exact (List.prefix_concat_iff.mp hv).resolve_right (fun vu => c v vu hh)
      refine .inl ⟨?_,ha⟩
      intro v hv
      rcases List.prefix_concat_iff.mp hv with rfl|vu
      · exact h
      exact c v vu
    exact .inr ⟨t,ft,List.prefix_append_of_prefix tu,e.2 t ft tu⟩
  have qu : Q T p U := by
    apply buildQ hp
    intro s hs ps
    have aux {D : Tr M} {t} (d : Q T t D) (hd : s ∈ D.val) (ts : t <+: s)
        (eq : ∀ a, s ++ [a] ∈ U.val ↔ s ++ [a] ∈ D.val) :
        (∃ a, s ++ [a] ∈ T.val ∧ E s a) ∧
        (turn s ≠ .II → ∀ a, s ++ [a] ∈ T.val → E s a) := by
      obtain ⟨a,ha⟩ := d.2.2.1 s hd
      exact ⟨⟨a,(edge hs ps a).mp ((eq a).mpr ha)⟩,fun e b hb =>
        ((edge hs ps b).mp ((eq b).mpr (d.2.2.2 s hd ts e b hb))).2⟩
    rcases inv s hs ps with ⟨c,h⟩|⟨t,ft,ts,h⟩
    · exact aux q h ps (pre s hs ps c)
    exact aux (spec t ft.1 ft.2.1).1 h ts (post s hs ps t ft ts)
  refine ⟨U,qu,Set.disjoint_left.mpr ?_,?_⟩
  · intro x hx xb
    obtain ⟨xt,xp⟩ := qu.path hx
    obtain ⟨i,hi,hh⟩ := cover x xt xp xb
    rcases inv _ (hx i) (follows xp hi) with ⟨c,_⟩|⟨t,ft,ts,_⟩
    · exact c _ (List.prefix_refl _) hh
    apply Set.disjoint_left.mp (spec t ft.1 ft.2.1).2.1 _ xb
    apply later (k := i)
    intro j hj
    have tj := ts.trans (ip x hj)
    rcases inv _ (hx j) (follows xp (hi.trans hj)) with ⟨c,_⟩|⟨u,fu,us,h⟩
    · exact (c t tj ft.2.1).elim
    rw [uniq ft fu tj us]
    exact h
  · rintro ⟨W,w⟩
    have safe (s) (hs : s ∈ W.val) (ps : p <+: s) : clean s := by
      rcases inv s (w.sub hs ps) ps with ⟨c,_⟩|⟨t,ft,ts,_⟩
      · exact c
      exfalso
      have pt : p <+: t := (List.prefix_or_prefix_of_prefix ps ts).resolve_right
        (fun tp => early ⟨t,tp,ft.2.1⟩)
      apply (spec t ft.1 ft.2.1).2.2
      refine ⟨W,(spec t ft.1 ft.2.1).1.1,W.property ts hs,?_,?_⟩
      · intro u hu tu
        have pu := pt.trans tu
        have eq := post u (w.sub hu pu) pu t ft tu
        obtain ⟨d,l,o,k⟩ := w.2.2.1 u hu pu
        exact ⟨d,fun a ha => (eq a).mp (l a ha),fun e a ha => o e a ((eq a).mpr ha),k⟩
      · intro x hx xt
        apply w.2.2.2 x hx
        exact onPath (show p <+: initial x t.length by rw [xt]; exact pt)
    apply loss
    refine ⟨W,q.1,w.2.1,?_,w.2.2.2⟩
    intro s hs ps
    have eq := pre s (w.sub hs ps) ps (safe s hs ps)
    obtain ⟨d,l,o,k⟩ := w.2.2.1 s hs ps
    exact ⟨d,fun a ha => (eq a).mp (l a ha),fun e a ha => o e a ((eq a).mpr ha),k⟩


private theorem automatic (pr : Pruned T) (hp : p ∈ T.val)
    (h : ∀ x ∈ body T, initial x p.length = p → x ∈ A) : Win T A p := by
  classical
  let L := fun (s : Word M) (a : M) => s ++ [a] ∈ T.val ∧
    ∀ hs : s ∈ T.val, turn s = .I → a = (pr s hs).choose
  refine paste hp (· ∈ T.val) hp L ?_ (fun _ _ _ e => .inl e.1) (fun x hx xp _ => h x hx xp)
  intro s hs
  exact ⟨⟨_,(pr s hs).choose_spec,fun _ _ => rfl⟩,fun _ e => e.1,
    fun ne _ e => ⟨e,fun _ he => (ne he).elim⟩,
    fun he _ _ a b => (a.2 hs he).trans (b.2 hs he).symm⟩

private def Entry (T : Tr M) (U : Set (Run M)) (p s : Word M) :=
  p.length < s.length ∧ body T ∩ cylinder s ⊆ U

private def enlarged (T : Tr M) (A B U : Set (Run M)) (p : Word M) : Set (Run M) :=
  A ∪ {x | ∃ i, Entry T U p (initial x i) ∧ ¬ Good T A B (initial x i)}

private theorem forceEntry (pr : Pruned T) (hp : p ∈ T.val) (bad : ¬ Good T A B p)
    (U : Set (Run M)) (bu : B ⊆ U)
    (op : ∀ x ∈ body T, x ∈ U → ∃ k, body T ∩ cylinder (initial x k) ⊆ U) :
    Win T (enlarged T A B U p) p := by
  classical
  by_contra fail
  obtain ⟨S,q,_,loss⟩ := fullLoss pr hp fail
  apply bad
  refine graft q (fun w => loss p q.1 (List.prefix_refl _) (mono w (fun _ a => .inl a)))
    (Entry T U p) ?_ ?_ ?_
  · rintro ⟨t,tp,h⟩
    exact (not_lt_of_ge tp.length_le) h.1
  · intro s hs hit
    by_contra ng
    have ps := (q.2.1 hs).2.resolve_left (fun sp => (not_lt_of_ge sp.length_le) hit.1)
    apply loss s hs ps
    apply automatic q.2.2.1 hs
    intro x _ xs
    right
    exact ⟨s.length,by rw [xs]; exact hit,by rw [xs]; exact ng⟩
  · intro x hx _ xb
    obtain ⟨k,hk⟩ := op x hx (bu xb)
    let i := max k (p.length+1)
    refine ⟨i,by unfold i; omega,by rw [length_initial]; unfold i; omega,?_⟩
    rintro y ⟨hy,eq⟩
    apply hk
    change initial y (initial x i).length = initial x i at eq
    rw [length_initial] at eq
    refine ⟨hy,?_⟩
    change initial y (initial x k).length = initial x k
    rw [length_initial]
    have h := onPath (show initial x k <+: initial y i by rw [eq]; exact ip x (le_max_left ..))
    simpa using h


/-- At a bad position request the next open set. A request is discharged
only by a strictly later bad position witnessing entry. -/
private theorem badWins (pr : Pruned T) (hp : p ∈ T.val) (bad : ¬ Good T A B p)
    (ba : B ⊆ A) (gd : RelativeGDelta T B) : Win T A p := by
  classical
  obtain ⟨U,eq,op⟩ := gd
  let D := ℕ × Word M
  let pay (z : D) := enlarged T A B (U z.1) z.2
  let V (z : D) := if h : Win T (pay z) z.2 then h.choose else T
  have cert (z : D) (hz : z.2 ∈ T.val) (b : ¬ Good T A B z.2) :
      Cert T (pay z) z.2 (V z) := by
    have h : Win T (pay z) z.2 :=
      forceEntry pr hz b (U z.1) (by
        rw [eq]
        exact fun _ a => Set.mem_iInter.mp a.2 z.1) (op z.1)
    simp only [V,dite_eq_left h]
    exact h.choose_spec
  let hit (z : D) (s : Word M) := Entry T (U z.1) z.2 s ∧ ¬ Good T A B s
  let next (z : D) (s : Word M) : D := if hit z s then (z.1+1,s) else z
  let I (z : D) (s : Word M) :=
    z.2 ∈ T.val ∧ ¬ Good T A B z.2 ∧ z.2 <+: s ∧ s ∈ (V z).val
  let moves (z : D) (s : Word M) (a : M) := s ++ [a] ∈ (V z).val
  refine switch hp (0,p) next moves I
    ⟨hp,bad,List.prefix_refl _,(cert (0,p) hp bad).2.1⟩ ?_ ?_ ?_
  · rintro z s ⟨hz,b,ps,hs⟩
    exact (cert z hz b).2.2.1 s hs ps
  · rintro z s ⟨hz,b,ps,hs⟩ a ha
    unfold next
    split
    · next h =>
        have ht := ((cert z hz b).2.2.1 s hs ps).2.1 a ha
        exact ⟨ht,h.2,List.prefix_refl _,(cert (z.1+1,s ++ [a]) ht h.2).2.1⟩
    exact ⟨hz,b,List.prefix_append_of_prefix ps,ha⟩
  intro x hx xp f startF inv recf
  by_contra xa
  have advance (n i : ℕ) (hi : p.length ≤ i) (fi : f i = (n,initial x i)) :
      x ∈ U n ∧ ∃ j ≥ p.length, f j = (n+1,initial x j) := by
    let z : D := (n,initial x i)
    have jump : ∃ j ≥ i, f j = z ∧ hit z (initial x (j+1)) := by
      by_contra! no
      have stable (j) (hj : i ≤ j) : f j = z := by
        induction j, hj using Nat.le_induction with
        | base => exact fi
        | succ j hj ih =>
          rw [recf j (hi.trans hj),ih]
          exact ite_eq_right (no j hj ih)
      have mem (j) (hj : i ≤ j) : I z (initial x j) := stable j hj ▸ inv j (hi.trans hj)
      have m := mem i le_rfl
      have w := (cert z m.1 m.2.1).2.2.2 x
        (later (k := i) (fun j hj => (mem j hj).2.2.2))
        (by change initial x (initial x i).length = initial x i; rw [length_initial])
      rcases w with a|⟨k,hk,bk⟩
      · exact xa a
      have lt := hk.1
      change (initial x i).length < (initial x k).length at lt
      simp only [length_initial] at lt
      cases k with
      | zero => omega
      | succ j => exact no j (by omega) (stable j (by omega)) ⟨hk,bk⟩
    obtain ⟨j,hj,fj,e⟩ := jump
    refine ⟨e.1.2 ⟨hx,?_⟩,j+1,by omega,?_⟩
    · change initial x (initial x (j+1)).length = initial x (j+1)
      rw [length_initial]
    rw [recf j (hi.trans hj),fj]
    exact ite_eq_left e
  have stages (n : ℕ) : ∃ i ≥ p.length, f i = (n,initial x i) := by
    induction n with
    | zero => exact ⟨_,le_rfl,by rw [xp]; exact startF⟩
    | succ n ih =>
      obtain ⟨i,hi,fi⟩ := ih
      exact (advance n i hi fi).2
  apply xa
  apply ba
  rw [eq]
  refine ⟨hx,Set.mem_iInter.mpr ?_⟩
  intro n
  obtain ⟨i,hi,fi⟩ := stages n
  exact (advance n i hi fi).1

theorem excludeGDelta (G : Game M) (B : Set (Run M)) (ba : B ⊆ G.payoff)
    (gd : RelativeGDelta G.tree B) (loss : ¬ HasWin G .I) :
    ∃ S : Tr M, ∃ r : [] ∈ S.val, ∃ h : Pruned S,
      Quasistrategy G .II S ∧ Disjoint (body S) B ∧ ¬ HasWin (restricted G S r h) .I := by
  classical
  have good : Good G.tree G.payoff B [] := by
    by_contra bad
    obtain ⟨_,w⟩ := (win_iff G).mpr (badWins G.pruned G.root bad ba gd)
    exact loss w
  obtain ⟨S,q,d,w⟩ := good
  refine ⟨S,q.1,q.2.2.1,q,d,?_⟩
  intro win
  have c : CanWin (restricted G S q.1 q.2.2.1) [] := ⟨q.1,win⟩
  exact w (mono ((win_iff _).mp c) (fun _ h => h.1))


theorem relativeGDelta_of_isGδ [TopologicalSpace M] [DiscreteTopology M]
    (sub : B ⊆ body T) (h : IsGδ ((Subtype.val : body T → Run M) ⁻¹' B)) :
    RelativeGDelta T B := by
  obtain ⟨U,op,eq⟩ := h.eq_iInter_nat
  have lift (n : ℕ) : ∃ V : Set (Run M), IsOpen V ∧
      (Subtype.val : body T → Run M) ⁻¹' V = U n := op n
  choose V vo ve using lift
  refine ⟨V,?_,?_⟩
  · have mem (x : Run M) (hx : x ∈ body T) : x ∈ B ↔ x ∈ ⋂ n, V n := by
      change (⟨x,hx⟩ : body T) ∈ (Subtype.val : body T → Run M) ⁻¹' B ↔ _
      rw [eq]
      simp only [Set.mem_iInter,← ve,Set.mem_preimage]
    exact Set.ext fun x => ⟨fun hx => ⟨sub hx,(mem x (sub hx)).mp hx⟩,
      fun hx => (mem x hx.1).mpr hx.2⟩
  · intro n x _ hx
    obtain ⟨_,⟨y,k,rfl⟩,hy,inc⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => M)).exists_subset_of_mem_open hx (vo n)
    refine ⟨k,?_⟩
    rw [FND05.SequenceTrees.cylinder_initial,PiNat.mem_cylinder_iff_eq.mp hy]
    exact fun _ a => inc a.2

end PC2D1.FND06.Restriction
