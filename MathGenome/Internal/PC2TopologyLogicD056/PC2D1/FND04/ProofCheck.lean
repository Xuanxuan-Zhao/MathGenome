import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FinCases
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProofCheck
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ArithCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.EnumPrograms

namespace PC2D1.FND04.ProofCheck
open Arithmetic SyntaxCodes HilbertSyntax Pack
variable {P : List ℕ} {T : Theory (lang P)} {a b : Fm P} {d : ℕ}

theorem Logical.derives (h : Logical P d a) : Derives T a := by
  cases h with
  | taut p s h => exact ⟨.taut p s h⟩
  | inst x a t b h => exact ⟨.inst x a t b h⟩
  | dist x a b h => exact ⟨.dist x a b h⟩
  | refl t => exact ⟨.refl t⟩
  | replace x a s t b c h k => exact ⟨.replace x a s t b c h k⟩

theorem deriveInduction {C : Fm P → Prop}
    (pre : ∀ s : Sentence (lang P), s ∈ T → C s.val)
    (log : ∀ {d a}, Logical P d a → C a)
    (mp : ∀ {a b}, C (.imp a b) → C a → C b)
    (gen : ∀ x {a}, C a → C (.all x a)) (h : Derives T a) : C a := by
  obtain ⟨h⟩ := h
  induction h with
  | premise s h => exact pre s h
  | taut p s h => exact log (.taut p s h)
  | inst x a t b h => exact log (.inst x a t b h)
  | dist x a b h => exact log (.dist x a b h)
  | refl t => exact log (.refl t)
  | replace x a s t b c h k => exact log (.replace x a s t b c h k)
  | mp _ _ i j => exact mp i j
  | gen x _ i => exact gen x i

theorem cert_eq (t e : ℕ) (l : List ℕ) : cert (dataCode t (e::l)) = e := by
  unfold cert dataCode
  rw [(decode _ _).2, (project _ _).2]
  rfl

theorem decoration : Spec.decoration := by
  intro P f E a
  constructor
  · rintro ⟨p,h⟩
    induction h with
    | leaf h =>
      cases h with
      | logic h => exact h.derives
      | base s h k => exact ⟨.premise s (.inl ⟨h,k⟩)⟩
      | ind x a h => exact ⟨.premise _ (.inr (.inl ⟨x,a,h,rfl⟩))⟩
      | extra s e h =>
        rw [cert_eq] at h
        exact ⟨.premise s (.inr (.inr ⟨e,h⟩))⟩
    | mp _ _ i j => exact ⟨.mp i.some j.some⟩
    | gen x _ i => exact ⟨.gen x i.some⟩
  · apply deriveInduction (C := fun b => ∃ p, Tree P f E p b)
    · rintro s (⟨h,k⟩ | ⟨x,b,h,rfl⟩ | ⟨e,h⟩)
      · exact ⟨_, .leaf (.base s h k)⟩
      · exact ⟨_, .leaf (.ind x b h)⟩
      · exact ⟨_, .leaf (.extra s e (by rw [cert_eq,h]))⟩
    · exact fun h => ⟨_, .leaf (.logic h)⟩
    · rintro a b ⟨_,i⟩ ⟨_,j⟩
      exact ⟨_, .mp i j⟩
    · rintro x a ⟨_,i⟩
      exact ⟨_, .gen x i⟩

theorem Lines.concat {l r : List (Fm P)} (hl : Lines T l) (hr : Lines T r) :
    Lines T (l ++ r) := by
  induction hr with
  | nil => simpa
  | append _ h ih =>
    rw [← List.append_assoc]
    apply Lines.append ih
    cases h with
    | premise s h => exact .premise s h
    | logic h => exact .logic h
    | mp h k => exact .mp (List.mem_append_right _ h) (List.mem_append_right _ k)
    | gen x h => exact .gen x (List.mem_append_right _ h)

theorem Lines.sound {l : List (Fm P)} (h : Lines T l) : ∀ b ∈ l, Derives T b := by
  induction h with
  | nil => simp
  | append _ h ih =>
    intro b hb
    rcases List.mem_append.mp hb with k | k
    · exact ih b k
    obtain rfl := List.mem_singleton.mp k
    cases h with
    | premise s h => exact ⟨.premise s h⟩
    | logic h => exact h.derives
    | mp h k => exact ⟨.mp (ih _ h).some (ih _ k).some⟩
    | gen x h => exact ⟨.gen x (ih _ h).some⟩

theorem linearization : Spec.linearization := by
  intro P T a
  constructor
  · apply deriveInduction (C := fun b => ∃ l, Lines T (l ++ [b]))
    · exact fun s h => ⟨[], .append .nil (.premise s h)⟩
    · exact fun h => ⟨[], .append .nil (.logic h)⟩
    · rintro a b ⟨l,h⟩ ⟨r,k⟩
      exact ⟨_, .append (h.concat k) (.mp (a := a) (by simp) (by simp))⟩
    · rintro x a ⟨l,h⟩
      exact ⟨_, .append h (.gen x (by simp))⟩
  · rintro ⟨l,h⟩
    exact h.sound _ (by simp)

theorem realization : Spec.realization := by
  intro E h
  obtain ⟨s,hs⟩ := (PRScheme.tuple_iff (fun x : Fin 2 → ℕ => E (x 0) (x 1))).mpr
    (h.comp (Primrec.fin_app.comp .id (.const _)) (Primrec.fin_app.comp .id (.const _)))
  exact ⟨s, by funext a e; unfold tester; rw [hs]; rfl⟩

theorem enumeration : Spec.enumeration := by
  intro M
  have h : PrimrecRel (emitted M) :=
    (Machine.stages M 0).2.1.comp ((Primrec.const _).pair
      (Primrec.snd.pair ((Primrec.const false).pair Primrec.fst)))
  classical
  obtain ⟨s,hs⟩ := realization (fun a e => if emitted M a e then 1 else 0)
    (Primrec.ite h (.const _) (.const _))
  have he : ∀ a e, tester s a e = 1 ↔ emitted M a e := by simp [hs]
  refine ⟨s,he,?_⟩
  intro P f a
  rw [decoration, certified, show (fun b => ∃ e, tester s b e = 1) =
    (fun b => ∃ e, emitted M b e) by simp only [he]]

variable {f : Flags} {E : ℕ → ℕ → ℕ} {p q k r : ℕ}

theorem Tree.root (h : Tree P f E p a) : left p = form a := by
  cases h <;> exact (decode _ _).1

theorem childBound (b t : ℕ) (l : List ℕ) (h : p ∈ l) : p < node b t l :=
  (smaller l p h).trans (((bounds t _).2).trans (bounds b _).2)

theorem validForm (a : Fm P) : validF P (form a) := by
  unfold validF
  rw [parseF]

theorem pass_iff
    (ih : ∀ j < k, read r (k - (j+1)) = 1 ↔ ∃ a, Tree P f E j a) :
    pass P f k r (E (left k) (cert (right k))) ↔ ∃ a, Tree P f E k a := by
  have prev : ∀ j, earlier k r j ↔ j < k ∧ ∃ a, Tree P f E j a := by
    intro j
    unfold earlier
    exact and_congr_right (ih j)
  constructor
  · unfold pass
    simp only [prev]
    rintro (⟨hk,hb,h⟩ | ⟨hk,hb,he,⟨_,a,h⟩,_,c,g⟩ | ⟨hk,he,_,a,h⟩)
    · have t := Tree.leaf (E := E) (a := (parse P (left k)).2) (d := right k) (f := f) (by rw [show form (parse P (left k)).2 = left k from hb]; exact h)
      rw [show form (parse P (left k)).2 = left k from hb,hk] at t
      exact ⟨_,t⟩
    · let b := (parse P (left k)).2
      have eb : form b = left k := hb
      have ea : a = .imp c b := by
        apply form_injective
        rw [← h.root, he, g.root, form, eb]
        rfl
      subst a
      have t := Tree.mp h g
      rw [eb,hk] at t
      exact ⟨_,t⟩
    · have t := Tree.gen (cert (right k)) h
      have eb : form (.all (cert (right k)) a) = left k := by
        rw [he,h.root]; rfl
      rw [eb,hk] at t
      exact ⟨_,t⟩
  · rintro ⟨a,h⟩
    cases h with
    | @leaf d a h =>
      simp only [pass,(decode _ _).1,(decode _ _).2,parseF]
      exact .inl ⟨trivial,validForm _,h⟩
    | @mp p q c _ h g =>
      have hp : p < mpCode (form a) p q := childBound _ _ _ (by simp)
      have hq : q < mpCode (form a) p q := childBound _ _ _ (by simp)
      simp only [pass,prev]
      simp only [mpCode,node,dataCode,(decode _ _).1,(decode _ _).2,
        cert,(project _ _).2,List.getD_cons_zero,List.getD_cons_succ]
      exact .inr (.inl ⟨trivial,validForm _,by rw [h.root,g.root]; rfl,⟨hp,_,h⟩,hq,_,g⟩)
    | @gen x p a h =>
      have hp : p < genCode (form (.all x a)) x p := childBound _ _ _ (by simp)
      simp only [pass,prev]
      simp only [genCode,node,dataCode,(decode _ _).1,(decode _ _).2,
        cert,(project _ _).2,List.getD_cons_zero,List.getD_cons_succ]
      exact .inr (.inr ⟨trivial,by rw [h.root]; rfl,hp,_,h⟩)

def history (c : Parts) (s : PRScheme 2) (k : ℕ) :=
  (PRScheme.prec (n := 0) .zero (stepScheme c s)).eval ![k]

variable {c : Parts} {s : PRScheme 2}
theorem next (hc : Correct P f c) (k : ℕ) :
    history c s (k+1) = update P f k (history c s k) (tester s (left k) (cert (right k))) := by
  have e (n : ℕ) : (![n] : Fin 1 → ℕ) = Fin.snoc (α := fun _ => ℕ) ![] n := by
    funext i
    fin_cases i
    simp
  unfold history
  rw [e,e,PRScheme.eval_prec_succ,stepScheme,PRScheme.eval_comp_eq,hc.2.2.1]
  simp [tester,pairArgs, Matrix.cons_val]
  congr 2
  funext i
  fin_cases i <;> simp [hc.1,hc.2.1]

theorem history_correct (hc : Correct P f c) (k : ℕ) :
    ∀ j < k, read (history c s k) (k - (j+1)) = 1 ↔ ∃ a, Tree P f (tester s) j a := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro j hj
    rw [next hc,update]
    by_cases e : j = k
    · subst j
      rw [Nat.sub_self, show ∀ u v, read (pack u v) 0 = u from fun u v => (decode u v).1]
      simp [pass_iff ih]
    · have h : j < k := by omega
      rw [show k+1-(j+1) = (k-(j+1))+1 by omega,Pack.read,Pack.rest,Function.iterate_succ_apply,
        (decode _ _).2]
      exact ih j h

theorem testerPR (s : PRScheme 2) : Primrec₂ (tester s) := by
  apply (PRScheme.evalPR s).comp
  apply Primrec.fin_curry.mpr
  apply Primrec₂.swap
  apply Primrec.fin_curry₁.mpr
  intro i
  fin_cases i
  · exact .fst
  · exact .snd

theorem checking : Spec.checking := by
  intro P T c hc
  refine ⟨testerPR _,?_⟩
  intro p b
  have eq : tester (V c T.E) p b = output p b (history c T.E (p+1)) := by
    unfold tester V
    rw [PRScheme.eval_comp_eq,hc.2.2.2]
    rfl
  rw [eq,output,next hc,update,(decode _ _).1]
  have h := pass_iff (history_correct (s := T.E) hc p)
  constructor
  · split_ifs <;> decide
  · by_cases e : left p = b
    · rw [ite_eq_left e]
      simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not,h]
      exact ⟨fun ⟨a,t⟩ => ⟨a,t.root.symm.trans e,t⟩,fun ⟨a,_,t⟩ => ⟨a,t⟩⟩
    · rw [ite_eq_right e]
      exact ⟨by simp,fun ⟨a,g,t⟩ => (e (t.root.trans g)).elim⟩

abbrev Row := ℕ × ℕ × Bool
def negRow (u : Row) : Row := (pack 1 u.1,pack 6 (payload [u.2.1]),!u.2.2)
def impRow (u v : Row) : Row := (pack 2 (pack u.1 v.1),impCode u.2.1 v.2.1,!u.2.2 || v.2.2)
def grow (l : List Row) := l ++ l.map negRow ++ l.flatMap fun u => l.map (impRow u)
def seeds (n s : ℕ) (v : List Bool) : List Row :=
  (List.range n).map fun i => (pack 0 i, read s i, v.getD i false)
def valuations (n : ℕ) :=
  (fun l : List (List Bool) => l.map (false :: ·) ++ l.map (true :: ·))^[n] [[]]

theorem val_mem {n} (v : Fin n → Bool) : List.ofFn v ∈ valuations n := by
  induction n with
  | zero => simp [valuations]
  | succ n ih =>
    rw [valuations, Function.iterate_succ_apply',List.ofFn_succ]
    specialize ih (fun i => v i.succ)
    cases v 0 <;> simp [valuations] at ih ⊢ <;> exact ih

theorem valsPR : Primrec valuations := by
  apply Primrec.nat_iterate (h := fun (_ : ℕ) (l : List (List Bool)) => l.map (false :: ·) ++ l.map (true :: ·)) .id (.const [[]])
  exact Primrec.list_append.comp
    (Primrec.list_map Primrec.snd (Primrec.list_cons.comp (.const _) .snd))
    (Primrec.list_map Primrec.snd (Primrec.list_cons.comp (.const _) .snd))

theorem impPR : Primrec₂ impCode :=
  packPR.comp (.const _) (packPR.comp .fst (packPR.comp .snd (.const _)))

theorem growPR : Primrec grow := by
  have h : Primrec negRow := (packPR.comp (.const _) Primrec.fst).pair
    ((packPR.comp (.const _) (packPR.comp (Primrec.fst.comp .snd) (.const _))).pair
      (Primrec.not.comp (Primrec.snd.comp .snd)))
  have g : Primrec₂ impRow := (packPR.comp (.const _) (packPR.comp
    (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))).pair
    ((impPR.comp (Primrec.fst.comp (Primrec.snd.comp .fst))
      (Primrec.fst.comp (Primrec.snd.comp .snd))).pair
      (Primrec.or.comp (Primrec.not.comp (Primrec.snd.comp (Primrec.snd.comp .fst)))
        (Primrec.snd.comp (Primrec.snd.comp .snd))))
  exact Primrec.list_append.comp (Primrec.list_append.comp .id
    (Primrec.list_map .id (h.comp .snd)))
    (Primrec.list_flatMap .id (Primrec.list_map .fst
      (g.comp (Primrec.snd.comp .fst) .snd)))

def rowOf {n} (s : Fin n → Fm P) (v : Fin n → Bool) (p : Pattern n) : Row :=
  (pat p,form (p.fill s),p.eval v)

theorem rows {n} (s : Fin n → Fm P) (v : List Bool) (k : ℕ) :
    let l := grow^[k] (seeds n (payload (List.ofFn fun i => form (s i))) v)
    let R := rowOf s (fun i => v.getD i.val false)
    (∀ u ∈ l, ∃ p, R p = u) ∧ (∀ p, pat p ≤ k → R p ∈ l) := by
  let L := fun j => grow^[j] (seeds n (payload (List.ofFn fun i => form (s i))) v)
  let R := rowOf s (fun i => v.getD i.val false)
  have letters (i : Fin n) : R (.letter i) ∈ L 0 := by
    apply List.mem_map.mpr
    refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
    simp [R,rowOf,pat,Pattern.fill,Pattern.eval,(project _ _).2,List.getD]
  have keep (j) : ∀ u ∈ L j, u ∈ L (j+1) := by
    intro u h
    rw [show L (j+1) = grow (L j) from Function.iterate_succ_apply' ..]
    exact List.mem_append_left _ (List.mem_append_left _ h)
  have keepAll (j) (i : Fin n) : R (.letter i) ∈ L j := by
    induction j with
    | zero => exact letters i
    | succ j h => exact keep j _ h
  change (∀ u ∈ L k, ∃ p, R p = u) ∧ (∀ p, pat p ≤ k → R p ∈ L k)
  induction k with
  | zero =>
    constructor
    · intro u h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      refine ⟨.letter ⟨i,List.mem_range.mp hi⟩,?_⟩
      simp [R,rowOf,pat,Pattern.fill,Pattern.eval,(project _ _).2,List.getD,List.mem_range.mp hi]
    · intro p h
      cases p <;> simp [pat,pack] at h
  | succ k ih =>
    rw [show L (k+1) = grow (L k) from Function.iterate_succ_apply' ..]
    constructor
    · intro u h
      simp only [grow,List.mem_append,List.mem_flatMap,List.mem_map] at h
      rcases h with (h|⟨u,h,rfl⟩)|⟨u,h,w,g,rfl⟩
      · exact ih.1 _ h
      · obtain ⟨p,rfl⟩ := ih.1 _ h
        exact ⟨.neg p,rfl⟩
      · obtain ⟨p,rfl⟩ := ih.1 _ h
        obtain ⟨q,rfl⟩ := ih.1 _ g
        exact ⟨.imp p q,rfl⟩
    · intro p h
      cases p with
      | letter i => exact List.mem_append_left _ (List.mem_append_left _ (keepAll k i))
      | neg p =>
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
          ⟨_,ih.2 p (Nat.le_of_lt_succ (lt_of_lt_of_le (bounds 1 _).2 h)),rfl⟩))
      | imp p q =>
        have t := Nat.le_of_lt_succ (lt_of_lt_of_le (bounds 2 (pack (pat p) (pat q))).2 h)
        obtain ⟨u,w⟩ := bounds (pat p) (pat q)
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨_,ih.2 p (by omega),List.mem_map.mpr ⟨_,ih.2 q (by omega),rfl⟩⟩)

theorem pat_inj {n} : Function.Injective (@pat n) := by
  intro p
  induction p with
  | letter i =>
    intro q h
    cases q <;> simp only [pat] at h <;> obtain ⟨e,g⟩ := Pack.injective h
    · exact congrArg Pattern.letter (Fin.ext g)
    all_goals contradiction
  | neg p ih =>
    intro q h
    cases q <;> simp only [pat] at h <;> obtain ⟨e,g⟩ := Pack.injective h
    · contradiction
    · exact congrArg Pattern.neg (ih g)
    · contradiction
  | imp p q i j =>
    intro r h
    cases r <;> simp only [pat] at h <;> obtain ⟨e,g⟩ := Pack.injective h
    · contradiction
    · contradiction
    · exact congrArg₂ Pattern.imp (i (Pack.injective g).1) (j (Pack.injective g).2)

def truth (P : List ℕ) (n w s b : ℕ) :=
  HasLength s n ∧ (∀ i < n, validF P (read s i)) ∧
    ∀ v ∈ valuations n, (w,b,true) ∈ grow^[w] (seeds n s v)

theorem truth_iff (n w s b : ℕ) : truth P n w s b ↔
    ∃ (p : Pattern n) (u : Fin n → Fm P), pat p = w ∧
    payload (List.ofFn fun i => form (u i)) = s ∧ form (p.fill u) = b ∧ ∀ v, p.eval v = true := by
  constructor
  · rintro ⟨hs,hf,h⟩
    let u := fun i : Fin n => (parse P (read s i.val)).2
    have eu : payload (List.ofFn fun i => form (u i)) = s := by
      suffices e : (List.ofFn fun i => form (u i)) = entries s n from e ▸ hs
      apply List.ext_getElem
      · simp [entries]
      · intro i hi _
        simp only [List.length_ofFn] at hi
        simp [entries,u,hf i hi]
    rw [← eu] at h
    have pick (v : Fin n → Bool) : ∃ p, rowOf u v p = (w,b,true) := by
      have g := (rows u (List.ofFn v) w).1 _ (h _ (val_mem v))
      simpa [List.getD] using g
    obtain ⟨p,hp⟩ := pick (fun _ => false)
    simp only [rowOf,Prod.mk.injEq] at hp
    refine ⟨p,u,hp.1,eu,hp.2.1,fun v => ?_⟩
    obtain ⟨q,hq⟩ := pick v
    simp only [rowOf,Prod.mk.injEq] at hq
    rw [pat_inj (hp.1.trans hq.1.symm)]
    exact hq.2.2
  · rintro ⟨p,u,rfl,rfl,rfl,h⟩
    refine ⟨(length_iff ..).mpr ⟨_,rfl,List.length_ofFn⟩,?_,?_⟩
    · intro i hi
      simp [ (project _ _).2,List.getD,hi]
      exact validForm _
    · intro v _
      simpa only [rowOf,h] using (rows u v (pat p)).2 p le_rfl


section
variable {X : Type} [Primcodable X]
theorem truthPR (P : List ℕ) {n w s b : X → ℕ}
    (hn : Primrec n) (hw : Primrec w) (hs : Primrec s) (hb : Primrec b) :
    PrimrecPred (fun x => truth P (n x) (w x) (s x) (b x)) := by
  have h : PrimrecRel (fun i t => validF P (read t i)) :=
    ((recognition P).2.1.comp (projectionsPR.2.1.comp .snd .fst))
  refine (lengthPR.comp hs hn).and ((h.forall_lt.comp hn hs).and ?_)
  have u : PrimrecRel (fun v x => (w x,b x,true) ∈ grow^[w x] (seeds (n x) (s x) v)) := by
    have m : PrimrecRel (fun (r : Row) (l : List Row) => r ∈ l) :=
      Primrec.eq.exists_mem_list.swap.of_eq fun x l => by simp
    apply m.comp ((hw.comp .snd).pair ((hb.comp .snd).pair (.const _)))
    apply Primrec.nat_iterate (h := fun _ => grow) (hw.comp .snd) _ (growPR.comp .snd)
    apply Primrec.list_map (Primrec.list_range.comp (hn.comp .snd))
    exact (packPR.comp (.const _) .snd).pair
      ((projectionsPR.2.1.comp (hs.comp (Primrec.snd.comp .fst)) .snd).pair
        ((Primrec.list_getD false).comp (Primrec.fst.comp .fst) .snd))
  exact u.forall_mem_list.comp (valsPR.comp hn) .id
end

def ordered (l : List ℕ) := (List.range (l.foldr max 0 + 1)).filter (fun i => decide (i ∈ l))
theorem ordered_eq (l : List ℕ) (s : Finset ℕ) (h : ∀ i, i ∈ l ↔ i ∈ s) :
    ordered l = s.sort (· ≤ ·) := by
  have hlt : (ordered l).SortedLT := by
    exact (List.Pairwise.filter _ (List.sortedLT_range _).pairwise).sortedLT
  apply hlt.eq_of_mem_iff s.sortedLT_sort
  intro i
  have bound (t : List ℕ) (hi : i ∈ t) : i ≤ t.foldr max 0 := by
    induction t with
    | nil => simp at hi
    | cons j t ih =>
      rcases List.mem_cons.mp hi with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)
  simp only [ordered,List.mem_filter,List.mem_range,decide_eq_true_eq,Finset.mem_sort,← h]
  exact ⟨And.right,fun g => ⟨Nat.lt_succ_of_le (bound _ g),g⟩⟩


theorem orderedPR : Primrec ordered :=
  memPR.listFilter.comp (Primrec.list_range.comp (Primrec.succ.comp
    (Primrec.list_foldr (h := fun (_ : List ℕ) z => max z.1 z.2) .id (.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))))) .id

theorem varsPR (P : List ℕ) : Primrec fun k => (parse P k).2.fv.sort (· ≤ ·) :=
  (orderedPR.comp (Primrec.snd.comp (fvPR P))).of_eq fun _ =>
    ordered_eq _ _ (mem_fvList _)

theorem paramsPR (P : List ℕ) : Primrec₂ fun x k => parameters x (parse P k).2 := by
  refine (orderedPR.comp (erasePR.comp .fst (Primrec.snd.comp ((fvPR P).comp .snd)))).to₂.of_eq ?_
  intro x k
  apply ordered_eq
  simp [mem_fvList,and_comm]

open private stable identitySubst from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SyntaxCodes
open FirstOrder.Language in
theorem simpleSub (x : ℕ) (r : Tm P) (hr : r.varFinset ⊆ {x}) (a : Fm P) :
    SyntaxCodes.replace x r a = a.inst x r := by
  have sub : ∀ i, (FOL.single x r i).varFinset ⊆ {i} := by
    intro i
    by_cases h : i = x
    · simpa [FOL.single,h] using hr
    · simp [FOL.single,h]
  induction a with
  | all y a ih =>
    unfold Formula.inst at *
    rw [SyntaxCodes.replace,Formula.subst,stable a _ sub]
    by_cases h : y = x
    · subst y
      simp [FOL.single,identitySubst]
    · have e : Function.update (FOL.single x r) y (Term.var y) = FOL.single x r := by
        funext i
        by_cases hi : i = y <;> simp [FOL.single,hi,h]
      simp [h,e,ih]
  | _ => unfold Formula.inst at *; simp [SyntaxCodes.replace,Formula.subst, *]

def body (x : ℕ) (a : Fm P) : Fm P :=
  .imp (.conj (a.inst x zero) (.all x (.imp a (a.inst x (succ (.var x)))))) (.all x a)

theorem allPR : Primrec₂ allCode :=
  packPR.comp (.const _) (packPR.comp .fst (packPR.comp .snd (.const _)))
theorem negPR : Primrec (fun k => pack 6 (payload [k])) :=
  packPR.comp (.const _) (packPR.comp .id (.const _))

theorem bodyPR (P : List ℕ) : Primrec₂ fun x k => form (body x (parse P k).2) := by
  have sub (t : ℕ → Tm P) (ht : Primrec fun i => term (t i))
      (h : ∀ i, (t i).varFinset ⊆ {i}) :
      Primrec₂ fun i k => form ((parse P k).2.inst i (t i)) := by
    refine (Primrec.snd.comp (Primrec.snd.comp ((changePR P).comp
      (Primrec.fst.pair (ht.comp .fst)) .snd))).to₂.of_eq ?_
    intro i k
    simp [changeF,parseT,simpleSub i _ (h i)]
  have z := sub (fun _ => zero) (.const _) (by simp [zero])
  have s := sub (fun i => succ (.var i)) (by
    simp only [succ,term,List.ofFn_succ,List.ofFn_zero]
    exact packPR.comp (.const _) (packPR.comp (packPR.comp (.const _) .id) (.const _)))
    (by simp [succ])
  have a := Primrec.snd.comp ((codePR P).comp (Primrec.snd (α := ℕ)))
  exact impPR.comp (negPR.comp (impPR.comp z (negPR.comp
    (allPR.comp .fst (impPR.comp a s))))) (allPR.comp .fst a)

theorem indPR (P : List ℕ) : Primrec₂ fun x k => form (inductionAxiom x (parse P k).2).val := by
  have u : Primrec₂ fun (xs : List ℕ) k => form (allBlock xs (parse P k).2) := by
    refine (Primrec.list_foldr (h := fun (_ : List ℕ × ℕ) z => allCode z.1 z.2)
      .fst (Primrec.snd.comp ((codePR P).comp .snd))
      (allPR.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))).to₂.of_eq ?_
    intro l k
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.foldr_cons,ih]
      rfl
  refine (u.comp ((varsPR P).comp (bodyPR P)) (bodyPR P)).to₂.of_eq ?_
  intro x k
  simp only [parseF]
  rfl


def arith : Fm P → Bool
  | .atom .. => false
  | .equal .. => true
  | .imp a b => arith a && arith b
  | .neg a | .all _ a => arith a

theorem arith_eq (a : Fm P) : arith a = true ↔ IsArithmetic a := by
  induction a <;> simp_all [arith,IsArithmetic]

theorem arithPR (P : List ℕ) : PrimrecPred fun k => IsArithmetic (parse P k).2 := by
  have h : Primrec₂ fun (_ : ℕ) k => (true,arith (parse P k).2) := by
    apply liftPR (fun _ _ => true) (fun _ => arith)
    · intros; exact .const _
    · intros; exact .const _
    · intros; exact .const _
    · intros; exact .const _
    · intro X Y _ e q a h; exact h
    · intro X Y _ e q a b h g; exact h.bin g Primrec.and
    · intro X Y _ e q a i _ _ h; exact h
  exact (Primrec.eq.comp (Primrec.snd.comp (h.comp (.const 0) .id)) (.const true)).of_eq
    fun _ => arith_eq _

theorem constPred {X : Type} [Primcodable X] (p : Prop) : PrimrecPred fun _ : X => p := by
  classical
  exact ⟨fun _ => Classical.propDecidable p, .const (decide p)⟩

theorem allowedPR (P : List ℕ) (f : Flags) :
    PrimrecPred fun k => allowed f (parse P k).2 :=
  (constPred _).or ((constPred _).and (arithPR P))

theorem alphaPR (P : List ℕ) :
    PrimrecPred fun z : ℕ × ℕ × ℕ × ℕ =>
      ((parse P z.2.1).2.inst z.1 (parse P z.2.2.1).1).Alpha (parse P z.2.2.2).2 := by
  have a := Primrec.snd.comp (codePR P)
  have t := Primrec.fst.comp (codePR P)
  refine ((ArithCodes.comparison P).1.comp ((ArithCodes.insertCodePR P).comp
    (Primrec.fst.pair (t.comp (Primrec.fst.comp (Primrec.snd.comp .snd))))
    (a.comp (Primrec.fst.comp .snd))) (a.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))).of_eq ?_
  rintro ⟨x,i,j,k⟩
  obtain ⟨b,e,h⟩ := (ArithCodes.insertAgreement P x (parse P j).1).2.1 (parse P i).2
  dsimp only
  rw [e,(ArithCodes.comparison P).2]
  unfold Formula.Alpha FOL.Formula.Alpha at *
  rw [h]

def field (d i : ℕ) := read (right d) i
theorem field_data (t : ℕ) (l : List ℕ) (i : ℕ) :
    field (dataCode t l) i = l.getD i 0 := by
  unfold field dataCode
  rw [(decode _ _).2,(project _ _).2]

def A (P : List ℕ) (d i : ℕ) := (parse P (field d i)).2
def U (P : List ℕ) (d i : ℕ) := (parse P (field d i)).1

def L0 (P : List ℕ) (d b : ℕ) :=
  d = dataCode 0 [field d 0,field d 1,field d 2] ∧ truth P (field d 0) (field d 1) (field d 2) b
def L1 (P : List ℕ) (d b : ℕ) :=
  d = dataCode 1 [field d 0,form (A P d 1),term (U P d 2),form (A P d 3)] ∧
  ((A P d 1).inst (field d 0) (U P d 2)).Alpha (A P d 3) ∧
  b = form (((A P d 1).all (field d 0)).imp (A P d 3))
def L2 (P : List ℕ) (d b : ℕ) :=
  let x := field d 0
  let a := A P d 1
  let c := A P d 2
  d = dataCode 2 [x,form a,form c] ∧ x ∉ a.fv ∧
  b = form (((a.imp c).all x).imp (a.imp (c.all x)))
def L3 (P : List ℕ) (d b : ℕ) :=
  d = dataCode 3 [term (U P d 0)] ∧ b = form (.equal (U P d 0) (U P d 0))
def L4 (P : List ℕ) (d b : ℕ) :=
  let x := field d 0
  let a := A P d 1
  let u := U P d 2
  let v := U P d 3
  let g := A P d 4
  let h := A P d 5
  d = dataCode 4 [x,form a,term u,term v,form g,form h] ∧
    (a.inst x u).Alpha g ∧ (a.inst x v).Alpha h ∧ b = form (.imp (.equal u v) (.imp g h))
def L5 (P : List ℕ) (f : Flags) (d b : ℕ) :=
  f.base = true ∧ d = dataCode 5 [b] ∧ b ∈ ((qBodies P).map close).map (fun s => form s.val)
def L6 (P : List ℕ) (f : Flags) (d b : ℕ) :=
  let x := field d 0
  let a := A P d 1
  d = dataCode 6 [x,form a,payload (parameters x a)] ∧ allowed f a ∧ b = form (inductionAxiom x a).val
def L7 (P : List ℕ) (z d b : ℕ) :=
  d = dataCode 7 [field d 0] ∧ z = 1 ∧ (parse P b).2.fv = ∅

def leafTest (P : List ℕ) (f : Flags) (z d b : ℕ) :=
  L0 P d b ∨ L1 P d b ∨ L2 P d b ∨ L3 P d b ∨ L4 P d b ∨
  L5 P f d b ∨ L6 P f d b ∨ L7 P z d b

set_option maxHeartbeats 1000000 in
theorem leaf_iff {z : ℕ} : Leaf P f z d a ↔ leafTest P f z d (form a) := by
  constructor
  · intro h
    cases h with
    | logic h =>
      cases h with
      | taut p s h =>
        left
        simp only [L0,field_data,List.getD_cons_zero,List.getD_cons_succ]
        exact ⟨trivial,(truth_iff ..).mpr ⟨p,s,rfl,rfl,rfl,h⟩⟩
      | inst x a t b h =>
        right; left
        simp [L1,A,U,field_data,parseF,parseT,h]
      | dist x a b h =>
        right; right; left
        simp [L2,A,field_data,parseF,h]
      | refl t =>
        right; right; right; left
        simp [L3,U,field_data,parseT]
      | replace x a s t b c h k =>
        right; right; right; right; left
        simp [L4,A,U,field_data,parseF,parseT,h,k]
    | base s h k =>
      right; right; right; right; right; left
      exact ⟨h,rfl,List.mem_map.mpr ⟨s,k,rfl⟩⟩
    | ind x a h =>
      right; right; right; right; right; right; left
      simp [L6,A,field_data,parseF,h]
    | extra s e h =>
      right; right; right; right; right; right; right
      simp [L7,field_data,parseF,h,s.property]
  · have transfer {i : ℕ} {b : Fm P} (e : d = i) (g : form a = form b)
        (h : Leaf P f z i b) : Leaf P f z d a := by rw [e,form_injective g]; exact h
    rintro (⟨e,h⟩ | ⟨e,h,g⟩ | ⟨e,h,g⟩ | ⟨e,g⟩ | ⟨e,h,k,g⟩ | ⟨h,e,k⟩ | ⟨e,h,g⟩ | ⟨e,h,k⟩)
    · obtain ⟨p,s,hp,hs,g,u⟩ := (truth_iff ..).mp h
      rw [← hp,← hs] at e
      exact transfer e g.symm (.logic (.taut p s u))
    · exact transfer e g (.logic (.inst _ _ _ _ h))
    · exact transfer e g (.logic (.dist _ _ _ h))
    · exact transfer e g (.logic (.refl _))
    · exact transfer e g (.logic (.replace _ _ _ _ _ _ h k))
    · obtain ⟨s,hs,g⟩ := List.mem_map.mp k
      rw [← g] at e
      exact transfer e g.symm (.base s h hs)
    · exact transfer e g (.ind _ _ h)
    · rw [parseF] at k
      exact transfer e rfl (.extra ⟨a,k⟩ _ h)

theorem sentencePR (P : List ℕ) : PrimrecPred fun b => (parse P b).2.fv = ∅ := by
  refine (Primrec.eq.comp (varsPR P) (.const [])).of_eq ?_
  intro b
  constructor
  · intro h
    ext i
    rw [← Finset.mem_sort (· ≤ ·),h]
    simp
  · intro h
    rw [h,Finset.sort_empty]

section
variable {X : Type} [Primcodable X] {D B Z : X → ℕ}
theorem equalPR {s t : X → Tm P} (hs : Primrec fun x => term (s x))
    (ht : Primrec fun x => term (t x)) : Primrec fun x => form (.equal (s x) (t x)) := by
  simp only [form]
  exact packPR.comp (.const _) (packPR.comp hs (packPR.comp ht (.const _)))

set_option maxHeartbeats 1200000 in
theorem leafPR (P : List ℕ) (f : Flags) (hz : Primrec Z) (hd : Primrec D) (hb : Primrec B) :
    PrimrecPred fun x => leafTest P f (Z x) (D x) (B x) := by
  have r (i : ℕ) : Primrec fun x => field (D x) i :=
    projectionsPR.2.1.comp (decodePR.2.comp hd) (.const i)
  have a (i : ℕ) : Primrec fun x => form (A P (D x) i) :=
    Primrec.snd.comp ((codePR P).comp (r i))
  have u (i : ℕ) : Primrec fun x => term (U P (D x) i) :=
    Primrec.fst.comp ((codePR P).comp (r i))
  have al (i j : ℕ) := (alphaPR P).comp ((r 0).pair ((r 1).pair ((r i).pair (r j))))
  have nf : PrimrecPred fun x => field (D x) 0 ∉ (A P (D x) 1).fv :=
    (memPR.comp (r 0) (Primrec.snd.comp ((fvPR P).comp (r 1)))).not.of_eq
      (fun x => not_congr (mem_fvList _ _))
  unfold leafTest
  refine PrimrecPred.or ?_ (.or ?_ (.or ?_ (.or ?_ (.or ?_ (.or ?_ (.or ?_ ?_))))))
  · exact (Primrec.eq.comp hd (packPR.comp (.const 0) (packPR.comp (r 0)
      (packPR.comp (r 1) (packPR.comp (r 2) (.const 0)))))).and
        (truthPR P (r 0) (r 1) (r 2) hb)
  · unfold L1
    simp only [form]
    exact (Primrec.eq.comp hd (packPR.comp (.const 1) (packPR.comp (r 0)
      (packPR.comp (a 1) (packPR.comp (u 2) (packPR.comp (a 3) (.const 0))))))).and
        ((al 2 3).and (Primrec.eq.comp hb (impPR.comp (allPR.comp (r 0) (a 1)) (a 3))))
  · unfold L2
    simp only [form]
    exact (Primrec.eq.comp hd (packPR.comp (.const 2) (packPR.comp (r 0)
      (packPR.comp (a 1) (packPR.comp (a 2) (.const 0)))))).and
        (nf.and (Primrec.eq.comp hb (impPR.comp (allPR.comp (r 0) (impPR.comp (a 1) (a 2)))
          (impPR.comp (a 1) (allPR.comp (r 0) (a 2))))))
  · exact (Primrec.eq.comp hd (packPR.comp (.const 3) (packPR.comp (u 0) (.const 0)))).and
      (Primrec.eq.comp hb (equalPR (u 0) (u 0)))
  · unfold L4
    simp only [form]
    exact (Primrec.eq.comp hd (packPR.comp (.const 4) (packPR.comp (r 0) (packPR.comp (a 1)
      (packPR.comp (u 2) (packPR.comp (u 3) (packPR.comp (a 4) (packPR.comp (a 5) (.const 0))))))))).and
        ((al 2 4).and ((al 3 5).and (Primrec.eq.comp hb (impPR.comp
          (packPR.comp (.const 5) (packPR.comp (u 2) (packPR.comp (u 3) (.const 0))))
          (impPR.comp (a 4) (a 5))))))
  · exact (constPred (f.base = true)).and ((Primrec.eq.comp hd
      (packPR.comp (.const 5) (packPR.comp hb (.const 0)))).and
      (memPR.comp hb (.const _)))
  · exact (Primrec.eq.comp hd (packPR.comp (.const 6) (packPR.comp (r 0)
      (packPR.comp (a 1) (packPR.comp (payloadPR.comp ((paramsPR P).comp (r 0) (r 1)))
        (.const 0)))))).and (((allowedPR P f).comp (r 1)).and
          (Primrec.eq.comp hb ((indPR P).comp (r 0) (r 1))))
  · exact (Primrec.eq.comp hd (packPR.comp (.const 7) (packPR.comp (r 0) (.const 0)))).and
      ((Primrec.eq.comp hz (.const 1)).and ((sentencePR P).comp hb))
end

theorem certificatePR : Primrec cert := projectionsPR.2.1.comp decodePR.2 (.const 0)

section
variable {X : Type} [Primcodable X] {K R Z : X → ℕ}
theorem passPR (P : List ℕ) (f : Flags) (hk : Primrec K) (hr : Primrec R) (hz : Primrec Z) :
    PrimrecPred fun x => pass P f (K x) (R x) (Z x) := by
  have b := decodePR.1.comp hk
  have d := decodePR.2.comp hk
  have p := certificatePR.comp d
  have q := projectionsPR.2.1.comp (decodePR.2.comp d) (.const 1)
  have valid := (recognition P).2.1.comp b
  have prev {J : X → ℕ} (h : Primrec J) : PrimrecPred fun x => earlier (K x) (R x) (J x) :=
    (Primrec.nat_lt.comp h hk).and (Primrec.eq.comp
      (projectionsPR.2.1.comp hr (Primrec.nat_sub.comp hk (Primrec.succ.comp h))) (.const 1))
  have nodePR (i : ℕ) := packPR.comp b (packPR.comp (.const i) (packPR.comp p (packPR.comp q (.const 0))))
  unfold pass
  refine PrimrecPred.or ((Primrec.eq.comp (packPR.comp b d) hk).and (valid.and ?_))
    (.or ((Primrec.eq.comp (nodePR 8) hk).and (valid.and
      ((Primrec.eq.comp (decodePR.1.comp p) (impPR.comp (decodePR.1.comp q) b)).and
        ((prev p).and (prev q)))))
      ((Primrec.eq.comp (nodePR 9) hk).and ((Primrec.eq.comp b
        (allPR.comp p (decodePR.1.comp q))).and (prev q))))
  exact (leafPR P f hz d (Primrec.snd.comp ((codePR P).comp b))).of_eq fun _ => leaf_iff.symm

theorem coordinate {n : ℕ} (i : Fin n) : Primrec fun x : Fin n → ℕ => x i :=
  Primrec.fin_app.comp .id (.const i)

theorem components : Spec.components := by
  intro P f
  classical
  have hu : Primrec fun x : Fin 3 → ℕ => update P f (x 0) (x 1) (x 2) := by
    unfold update
    exact packPR.comp (Primrec.ite (passPR P f (coordinate 0) (coordinate 1) (coordinate 2))
      (.const _) (.const _)) (coordinate 1)
  have ho : Primrec fun x : Fin 3 → ℕ => output (x 0) (x 1) (x 2) :=
    Primrec.ite (Primrec.eq.comp (decodePR.1.comp (coordinate 0)) (coordinate 1))
      (decodePR.1.comp (coordinate 2)) (.const _)
  obtain ⟨l,hl⟩ := (PRScheme.tuple_iff (n := 1) _).mpr (decodePR.1.comp (coordinate 0))
  obtain ⟨w,hw⟩ := (PRScheme.tuple_iff (n := 1) _).mpr
    (certificatePR.comp (decodePR.2.comp (coordinate 0)))
  obtain ⟨u,hu⟩ := (PRScheme.tuple_iff _).mpr hu
  obtain ⟨o,ho⟩ := (PRScheme.tuple_iff _).mpr ho
  exact ⟨⟨l,w,u,o⟩,congrFun hl,congrFun hw,congrFun hu,congrFun ho⟩
end
end PC2D1.FND04.ProofCheck
