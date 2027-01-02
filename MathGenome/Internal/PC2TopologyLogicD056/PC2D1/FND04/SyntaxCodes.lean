import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SyntaxCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Pack

namespace PC2D1.FND04.SyntaxCodes
open Arithmetic Pack HilbertSyntax
variable {P : List ℕ}

theorem table_eq (P : List ℕ) (k : ℕ) :
    table P k = (List.range k).map (parse P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [table, List.range_succ, List.map_append, ← ih]
    rfl

private theorem lookup (P : List ℕ) (t : ℕ) (xs : List ℕ) (i : ℕ) (h : i < xs.length) :
    (table P (pack t (payload xs))).getD (read (payload xs) i) (base P) =
      parse P xs[i] := by
  have lt := lt_trans (smaller xs xs[i] (List.getElem_mem h)) (bounds t (payload xs)).2
  simp [table_eq, (project xs i).2, List.getD, h, lt]

private theorem lp (x y : ℕ) : left (pack x y) = x := (decode x y).1
private theorem rp (x y : ℕ) : right (pack x y) = y := (decode x y).2
open FirstOrder.Language in
theorem parseT (t : Tm P) : (parse P (term t)).1 = t := by
  induction t with
  | var i => simp [parse, step, term, lp, rp]
  | @func n f ts ih =>
    have aux (i : Fin n) :
        ((table P (term (.func f ts : Tm P))).getD
          (read (payload (List.ofFn fun j => term (ts j))) i.val) (base P)).1 = ts i := by
      rw [term, lookup _ _ _ _ (by simp)]
      simpa using ih i
    unfold parse step
    rw [term, lp, rp]
    rw [term] at aux
    cases f with
    | zero =>
      simp only [opTag, zero, ↓reduceIte, Nat.reduceEqDiff]
      congr 1
      exact Subsingleton.elim _ _
    | succ =>
      simp only [opTag, succ, ↓reduceIte, Nat.reduceEqDiff]
      congr 1
      funext i
      exact (aux 0).trans (congrArg ts (Subsingleton.elim _ _))
    | add | mul =>
      simp only [opTag, add, mul, ↓reduceIte, Nat.reduceEqDiff]
      congr 1
      funext i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact aux 0
      · exact aux 1

theorem parseF (a : Fm P) : (parse P (form a)).2 = a := by
  induction a with
  | @atom n r ts =>
    obtain ⟨j,h⟩ := r
    change P.get j = n at h
    subst n
    unfold parse step
    rw [form, lp, rp]
    have h5 : 9 + j.val ≠ 5 := by omega
    have h6 : 9 + j.val ≠ 6 := by omega
    have h7 : 9 + j.val ≠ 7 := by omega
    have h8 : 9 + j.val ≠ 8 := by omega
    simp only [h5,h6,h7,h8, ↓reduceIte]
    rw [Nat.add_sub_cancel_left, predTree, dite_eq_left j.isLt]
    congr 1
    funext i
    rw [lookup _ _ _ _ (by simp)]
    simp [parseT]
  | equal s t | neg a ih | imp a b ih jh | all x a ih =>
    unfold parse step
    rw [form, lp, rp]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    repeat rw [lookup _ _ _ _ (by simp)]
    simp_all [parseT, Pack.read, rest, lp]

theorem roundtrip : Spec.roundtrip := fun _ => ⟨parseT, parseF⟩

theorem disjoint (s : Tm P) (a : Fm P) : term s ≠ form a := by
  have ht : left (term s) < 5 := by
    cases s with
    | var => simp [term,lp]
    | func f => cases f <;> simp [term,lp,opTag]
  have hf : 5 ≤ left (form a) := by
    cases a <;> rw [form, lp] <;> omega
  exact fun h => (Nat.not_lt_of_ge hf) (h ▸ ht)

section Tracking
variable {X Y A B C : Type} [Primcodable Y] [Primcodable A] [Primcodable B] [Primcodable C]
def Tracks (e : X → Y) (f : X → A) := ∃ g : Y → A, Primrec g ∧ ∀ x, g (e x) = f x
variable {e : X → Y} {f : X → A} {g : X → B}

theorem Tracks.const (a : A) : Tracks e (fun _ => a) := ⟨_, .const a, fun _ => rfl⟩
theorem Tracks.map (h : Tracks e f) {u : A → B} (hu : Primrec u) :
    Tracks e (fun x => u (f x)) := by
  obtain ⟨_,p,q⟩ := h
  exact ⟨_, hu.comp p, fun x => congrArg u (q x)⟩
theorem Tracks.bin (h : Tracks e f) (k : Tracks e g) {u : A → B → C} (hu : Primrec₂ u) :
    Tracks e (fun x => u (f x) (g x)) := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨_,r,s⟩ := k
  exact ⟨_, hu.comp p r, fun x => congrArg₂ u (q x) (s x)⟩
theorem Tracks.pair (h : Tracks e f) (k : Tracks e g) :
    Tracks e (fun x => (f x,g x)) := h.bin k (Primrec.fst.pair .snd).to₂
theorem Tracks.casesEq [DecidableEq A] {v w : X → B} {a : X → A}
    (h : Tracks e f) (k : Tracks e a) (l : Tracks e v) (m : Tracks e w) :
    Tracks e (fun x => if f x = a x then v x else w x) := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨_,r,s⟩ := k
  obtain ⟨_,t,u⟩ := l
  obtain ⟨_,b,c⟩ := m
  exact ⟨_, Primrec.ite (Primrec.eq.comp p r) t b, fun x => by simp only [q,s,u,c]⟩

theorem Tracks.vec {n : ℕ} {v : Fin n → X → A} (h : ∀ i, Tracks e (v i)) :
    Tracks e (fun x => List.ofFn fun i => v i x) := by
  unfold Tracks at h
  choose u p q using h
  exact ⟨_, Primrec.list_ofFn p, fun x => by simp only [q]⟩

theorem Tracks.finiteCases {k : X → ℕ} (hk : Tracks e k) (n : ℕ)
    (v : ℕ → X → A) (d : X → A) (hd : Tracks e d)
    (h : ∀ i < n, Tracks e (v i)) :
    Tracks e (fun x => if k x < n then v (k x) x else d x) := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    convert hk.casesEq (.const n) (h n (by omega)) (ih fun i hi => h i (by omega)) using 1
    funext x
    split_ifs <;> first | rfl | omega | congr 2
end Tracking

section Lift
variable {Q A : Type} [Primcodable Q] [Primcodable A]
abbrev Input (Q : Type) (P : List ℕ) := Q × ℕ × List (Trees P)
def encodeInput (T : Q → Tm P → A) (F : Q → Fm P → A) (x : Input Q P) :=
  (x.1, x.2.1, x.2.2.map fun z => (T x.1 z.1, F x.1 z.2))

theorem liftPR (T : Q → Tm P → A) (F : Q → Fm P → A)
    (hv : ∀ {X Y : Type} [Primcodable Y] {e : X → Y} {q : X → Q} {i : X → ℕ},
      Tracks e q → Tracks e i → Tracks e (fun x => T (q x) (.var (i x))))
    (ho : ∀ {X Y : Type} [Primcodable Y] {e : X → Y} {q : X → Q} {n} (o : Op n)
      (s : X → Fin n → Tm P), Tracks e q → (∀ j, Tracks e (fun x => T (q x) (s x j))) →
      Tracks e (fun x => T (q x) (.func o (s x))))
    (hp : ∀ {X Y : Type} [Primcodable Y] {e : X → Y} {q : X → Q} {n} (r : Letter P n)
      (s : X → Fin n → Tm P), Tracks e q → (∀ j, Tracks e (fun x => T (q x) (s x j))) →
      Tracks e (fun x => F (q x) (.atom r (s x))))
    (he : ∀ {X Y : Type} [Primcodable Y] {e : X → Y} {q : X → Q} {s t : X → Tm P},
      Tracks e (fun x => T (q x) (s x)) → Tracks e (fun x => T (q x) (t x)) →
      Tracks e (fun x => F (q x) (.equal (s x) (t x))))
    (hn : ∀ {X Y : Type} [Primcodable Y] {e : X → Y} {q : X → Q} {a : X → Fm P},
      Tracks e (fun x => F (q x) (a x)) → Tracks e (fun x => F (q x) (.neg (a x))))
    (hi : ∀ {X Y : Type} [Primcodable Y] {e : X → Y} {q : X → Q} {a b : X → Fm P},
      Tracks e (fun x => F (q x) (a x)) → Tracks e (fun x => F (q x) (b x)) →
      Tracks e (fun x => F (q x) (.imp (a x) (b x))))
    (ha : ∀ {X Y : Type} [Primcodable Y] {e : X → Y} {q : X → Q} {a : X → Fm P} {i : X → ℕ},
      Tracks e q → Tracks e i → Tracks e (fun x => F (q x) (a x)) →
      Tracks e (fun x => F (q x) (.all (i x) (a x)))) :
    Primrec₂ (fun q k => (T q (parse P k).1, F q (parse P k).2)) := by
  let e := encodeInput T F
  let q : Input Q P → Q := Prod.fst
  let k : Input Q P → ℕ := fun x => x.2.1
  let c (i : ℕ) (x : Input Q P) := x.2.2.getD (read (right (k x)) i) (base P)
  have hq : Tracks e q := ⟨_, .fst, fun _ => rfl⟩
  have hk : Tracks e k := ⟨_, Primrec.fst.comp .snd, fun _ => rfl⟩
  have ht := hk.map decodePR.1
  have hy := hk.map decodePR.2
  have hr (i : ℕ) := hy.bin (.const i) projectionsPR.2.1
  have hz := ho Op.zero (fun _ => Fin.elim0) hq (fun j => j.elim0)
  have hb := hz.pair (he hz hz)
  have hc (i : ℕ) : Tracks e (fun x => (T (q x) (c i x).1,F (q x) (c i x).2)) := by
    obtain ⟨_,p,b⟩ := hb
    obtain ⟨_,u,v⟩ := hr i
    refine ⟨_, Primrec.option_getD.comp (Primrec.list_getElem?.comp
      (Primrec.snd.comp .snd) u) p, fun x => ?_⟩
    simp only [v,b]
    simp only [c,e,encodeInput,List.getD,List.getElem?_map]
    cases x.2.2[read (right (k x)) i]? <;> rfl
  have hs (i : ℕ) := (hc i).map Primrec.fst
  have hf (i : ℕ) := (hc i).map Primrec.snd
  have pred : Tracks e (fun x => F (q x)
      (predTree P (left (k x) - 9) (fun i => (c i x).1))) := by
    have h := ht.bin (.const 9) Primrec.nat_sub
    convert h.finiteCases P.length
      (fun j x => F (q x) (predTree P j (fun i => (c i x).1))) _ (he hz hz) ?_ using 1
    · funext x
      split
      · rfl
      · rw [predTree, dite_eq_right (by assumption)]
        rfl
    · intro j hj
      simp only [predTree,dite_eq_left hj]
      exact hp _ _ hq fun i => hs i.val
  have st : Tracks e (fun x => (T (q x) (step P (k x) x.2.2).1,
      F (q x) (step P (k x) x.2.2).2)) := by
    simp only [step, apply_ite (T _), apply_ite (F _)]
    apply Tracks.pair
    · refine ht.casesEq (.const 0) (hv hq hy) (ht.casesEq (.const 2) ?_
        (ht.casesEq (.const 3) ?_ (ht.casesEq (.const 4) ?_ hz)))
      · exact ho Op.succ _ hq (fun _ => hs 0)
      all_goals
        first | apply ho Op.add _ hq | apply ho Op.mul _ hq
        intro i
        split <;> first | exact hs 0 | exact hs 1
    · exact ht.casesEq (.const 5) (he (hs 0) (hs 1))
        (ht.casesEq (.const 6) (hn (hf 0)) (ht.casesEq (.const 7) (hi (hf 0) (hf 1))
          (ht.casesEq (.const 8) (ha hq (hr 0) (hf 1)) pred)))
  obtain ⟨u,hu,eq⟩ := st
  refine Primrec.nat_strong_rec _ (g := fun a l => some (u (a,l.length,l)))
    (Primrec.option_some.comp (hu.comp (Primrec.fst.pair
      ((Primrec.list_length.comp .snd).pair .snd)))) ?_
  intro a n
  apply congrArg some
  rw [List.length_map,List.length_range]
  have z := eq (a,n,table P n)
  simp only [e,encodeInput,q,k,table_eq,List.map_map,Function.comp_def] at z
  unfold parse at *
  rw [table_eq]
  exact z
end Lift

section
variable {X Y : Type} [Primcodable Y] {e : X → Y} {f g : X → ℕ}
theorem Tracks.unary (t : ℕ) (h : Tracks e f) :
    Tracks e (fun x => pack t (payload [f x])) :=
  (Tracks.const t).bin ((h.bin (.const []) Primrec.list_cons).map payloadPR) packPR

theorem Tracks.binary (t : ℕ) (h : Tracks e f) (k : Tracks e g) :
    Tracks e (fun x => pack t (payload [f x,g x])) :=
  (Tracks.const t).bin ((h.bin (k.bin (.const []) Primrec.list_cons)
    Primrec.list_cons).map payloadPR) packPR

theorem Tracks.node (t : ℕ) {n : ℕ} {v : Fin n → X → ℕ} (h : ∀ i, Tracks e (v i)) :
    Tracks e (fun x => pack t (payload (List.ofFn fun i => v i x))) :=
  (Tracks.const t).bin ((Tracks.vec h).map payloadPR) packPR
end

theorem codePR (P : List ℕ) :
    Primrec (fun k => (term (parse P k).1,form (parse P k).2)) := by
  suffices h : Primrec₂ (fun (_ : ℕ) k => (term (parse P k).1,form (parse P k).2)) from
    h.comp (.const 0) .id
  apply liftPR (fun _ => term) (fun _ => form)
  · intro X Y _ e q i _ h
    simp only [term]
    exact (Tracks.const 0).bin h packPR
  · intro X Y _ e q n o s _ h
    simp only [term]
    exact Tracks.node _ h
  · intro X Y _ e q n r s _ h
    simp only [form]
    exact Tracks.node _ h
  · intro X Y _ e q s t h k
    simp only [form]
    exact Tracks.binary _ h k
  · intro X Y _ e q a h
    simp only [form]
    exact Tracks.unary _ h
  · intro X Y _ e q a b h k
    simp only [form]
    exact Tracks.binary _ h k
  · intro X Y _ e q a i _ h k
    simp only [form]
    exact Tracks.binary _ h k

theorem recognition : Spec.recognition := by
  intro P
  refine ⟨Primrec.eq.comp (Primrec.fst.comp (codePR P)) .id,
    Primrec.eq.comp (Primrec.snd.comp (codePR P)) .id, fun k =>
    ⟨⟨fun h => ⟨_,h⟩, ?_⟩, ⟨fun h => ⟨_,h⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨s,rfl⟩
    rw [validT,parseT]
  · rintro ⟨a,rfl⟩
    rw [validF,parseF]
  · rintro ⟨h,j⟩
    exact disjoint _ _ (Eq.trans h (Eq.symm j))

theorem listsPR (P : List ℕ) :
    Primrec (fun k => (indicesT (parse P k).1,indicesF (parse P k).2)) := by
  suffices h : Primrec₂ (fun (_ : ℕ) k => (indicesT (parse P k).1,indicesF (parse P k).2)) from
    h.comp (.const 0) .id
  apply liftPR (fun _ => indicesT) (fun _ => indicesF)
  · intro X Y _ e q i _ h
    simp only [indicesT]
    exact h.bin (.const []) Primrec.list_cons
  · intro X Y _ e q n o s _ h
    simp only [indicesT]
    exact (Tracks.vec h).map Primrec.list_flatten
  · intro X Y _ e q n r s _ h
    simp only [indicesF]
    exact (Tracks.vec h).map Primrec.list_flatten
  · intro X Y _ e q s t h k
    simp only [indicesF]
    exact h.bin k Primrec.list_append
  · intro X Y _ e q a h
    simp only [indicesF]
    exact h
  · intro X Y _ e q a b h k
    simp only [indicesF]
    exact h.bin k Primrec.list_append
  · intro X Y _ e q a i _ h k
    simp only [indicesF]
    exact h.bin k Primrec.list_cons

theorem mem_indices (t : Tm P) (x : ℕ) : x ∈ indicesT t ↔ x ∈ t.varFinset := by
  induction t with
  | var => simp [indicesT]
  | func o ts ih => simp [indicesT,List.mem_flatten,List.mem_ofFn,ih]

def fvList : Fm P → List ℕ
  | .atom _ ts => (List.ofFn fun j => indicesT (ts j)).flatten
  | .equal s t => indicesT s ++ indicesT t
  | .neg a => fvList a
  | .imp a b => fvList a ++ fvList b
  | .all x a => (fvList a).filter (fun y => decide (y ≠ x))

theorem mem_fvList (a : Fm P) (x : ℕ) : x ∈ fvList a ↔ x ∈ a.fv := by
  induction a <;> simp_all [fvList, List.mem_flatten, List.mem_ofFn, mem_indices,
    Formula.fv, Formula.toFOL, FOL.Formula.neg, FOL.Formula.fv,and_comm]

theorem erasePR : Primrec₂ (fun i (l : List ℕ) => l.filter (fun y => decide (y ≠ i))) := by
  refine (Primrec.list_foldr (h := fun p : ℕ × List ℕ => fun z : ℕ × List ℕ =>
      if z.1 = p.1 then z.2 else z.1 :: z.2)
    Primrec.snd (.const []) (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd)
      (Primrec.fst.comp .fst)) (Primrec.snd.comp .snd)
        (Primrec.list_cons.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)))).to₂.of_eq ?_
  intro i l
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : y = i <;> simp [h, ih]

theorem fvPR (P : List ℕ) :
    Primrec (fun k => (indicesT (parse P k).1,fvList (parse P k).2)) := by
  suffices h : Primrec₂ (fun (_ : ℕ) k => (indicesT (parse P k).1,fvList (parse P k).2)) from
    h.comp (.const 0) .id
  apply liftPR (fun _ => indicesT) (fun _ => fvList)
  · intro X Y _ e q i _ h
    simp only [indicesT]
    exact h.bin (.const []) Primrec.list_cons
  · intro X Y _ e q n o s _ h
    simp only [indicesT]
    exact (Tracks.vec h).map Primrec.list_flatten
  · intro X Y _ e q n r s _ h
    simp only [fvList]
    exact (Tracks.vec h).map Primrec.list_flatten
  · intro X Y _ e q s t h k
    simp only [fvList]
    exact h.bin k Primrec.list_append
  · intro X Y _ e q a h
    simp only [fvList]
    exact h
  · intro X Y _ e q a b h k
    simp only [fvList]
    exact h.bin k Primrec.list_append
  · intro X Y _ e q a i _ h k
    simp only [fvList]
    exact h.bin k erasePR

theorem memPR : PrimrecRel (fun x (l : List ℕ) => x ∈ l) :=
  Primrec.eq.exists_mem_list.swap.of_eq fun x l => by simp

theorem closedPR (P : List ℕ) : PrimrecPred (closed P) := by
  refine ((recognition P).1.and (Primrec.eq.comp (Primrec.fst.comp (listsPR P))
    (.const []))).of_eq ?_
  intro k
  change validT P k ∧ indicesT (parse P k).1 = [] ↔ _
  unfold closed
  exact and_congr_right fun _ => by
    simp only [Finset.ext_iff, ← mem_indices, Finset.notMem_empty, iff_false]
    cases indicesT (parse P k).1 <;> simp
    exact ⟨_, fun h => False.elim (h rfl)⟩

theorem freePR (P : List ℕ) : PrimrecRel (free P) := by
  refine (((recognition P).1.comp Primrec.snd).and
    (memPR.comp .fst (Primrec.fst.comp ((fvPR P).comp .snd)))).or
    (((recognition P).2.1.comp Primrec.snd).and
    (memPR.comp .fst (Primrec.snd.comp ((fvPR P).comp .snd)))) |>.of_eq ?_
  intro p
  simp [free,mem_indices,mem_fvList]

def changeT (P : List ℕ) (q : ℕ × ℕ) (t : Tm P) :=
  (term t, term (t.subst (FOL.single q.1 (parse P q.2).1)))
def changeF (P : List ℕ) (q : ℕ × ℕ) (a : Fm P) :=
  (form a, form (replace q.1 (parse P q.2).1 a))

theorem changePR (P : List ℕ) :
    Primrec₂ (fun q k => (changeT P q (parse P k).1, changeF P q (parse P k).2)) := by
  apply liftPR (changeT P) (changeF P)
  · intro X Y _ e q i h u
    have v := (Tracks.const 0).bin u packPR
    have w := (h.map Primrec.snd).map (Primrec.fst.comp (codePR P))
    convert v.pair (u.casesEq (h.map Primrec.fst) w v) using 1
    funext x
    simp only [changeT, FOL.single, Function.update_apply, apply_ite term,
      FirstOrder.Language.Term.subst, term]
  · intro X Y _ e q n o s _ h
    simp only [changeT,FirstOrder.Language.Term.subst,term]
    exact (Tracks.node _ (fun j => (h j).map Primrec.fst)).pair
      (Tracks.node _ (fun j => (h j).map Primrec.snd))
  · intro X Y _ e q n r s _ h
    simp only [changeF, replace, form]
    exact (Tracks.node _ (fun j => (h j).map Primrec.fst)).pair
      (Tracks.node _ (fun j => (h j).map Primrec.snd))
  · intro X Y _ e q s t h k
    simp only [changeF,replace,form]
    exact (Tracks.binary _ (h.map Primrec.fst) (k.map Primrec.fst)).pair
      (Tracks.binary _ (h.map Primrec.snd) (k.map Primrec.snd))
  · intro X Y _ e q a h
    simp only [changeF,replace,form]
    exact (Tracks.unary _ (h.map Primrec.fst)).pair (Tracks.unary _ (h.map Primrec.snd))
  · intro X Y _ e q a b h k
    simp only [changeF,replace,form]
    exact (Tracks.binary _ (h.map Primrec.fst) (k.map Primrec.fst)).pair
      (Tracks.binary _ (h.map Primrec.snd) (k.map Primrec.snd))
  · intro X Y _ e q a i p h k
    simp only [changeF,replace,apply_ite form,form]
    have old := Tracks.binary 8 h (k.map Primrec.fst)
    exact old.pair (h.casesEq (p.map Primrec.fst) old (Tracks.binary 8 h (k.map Primrec.snd)))

theorem numeralPR (P : List ℕ) : Primrec (fun n => term (numeral (P := P) n)) := by
  refine (Primrec.nat_rec₁ (term (zero (P := P))) (f := fun _ t => pack 2 (payload [t]))
    (packPR.comp (.const 2) (payloadPR.comp (Primrec.list_cons.comp .snd (.const []))))).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.rec, ih]
    simp [numeral,succ,term,opTag,List.ofFn_succ]

theorem operations : Spec.operations := by
  intro P
  obtain ⟨ht,hf,_⟩ := recognition P
  have l := listsPR P
  have a : Primrec (indices P) := Primrec.ite ht (Primrec.fst.comp l)
    (Primrec.ite hf (Primrec.snd.comp l) (.const []))
  have c := (changePR P).comp Primrec.fst Primrec.snd
  exact ⟨numeralPR P,a,memPR.comp .fst (a.comp .snd),
    Primrec.list_foldr (h := fun (_ : ℕ) z => max z.1 z.2) a (.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)),
    freePR P,closedPR P,
    Primrec.ite ((closedPR P).comp (Primrec.snd.comp .fst))
      (Primrec.ite (ht.comp .snd) (Primrec.snd.comp (Primrec.fst.comp c))
        (Primrec.ite (hf.comp .snd) (Primrec.snd.comp (Primrec.snd.comp c)) (.const 0)))
      (.const 0)⟩

open FirstOrder.Language in
private theorem substVar (t : Tm P) : t.subst Term.var = t := by
  induction t with
  | var => rfl
  | func f ts ih => simp [ih]

private theorem stable (a : Fm P) (σ : ℕ → Tm P)
    (h : ∀ i, (σ i).varFinset ⊆ {i}) (x : ℕ) : a.toFOL.binderName x σ = x := by
  unfold FOL.Formula.binderName
  apply ite_eq_right
  intro hx
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_erase.mp hi).1 (Finset.mem_singleton.mp (h i hx)).symm

open FirstOrder.Language in
private theorem identitySubst (a : Fm P) : a.subst Term.var = a := by
  induction a with
  | all y a ih =>
    rw [Formula.subst,stable a _ (by simp)]
    simp [ih]
  | _ => simp [Formula.subst,substVar, *]

open FirstOrder.Language in
theorem replace_eq (x : ℕ) (r : Tm P) (hr : r.varFinset = ∅) (a : Fm P) :
    replace x r a = a.inst x r := by
  have sub : ∀ i, (FOL.single x r i).varFinset ⊆ {i} := by
    intro i
    by_cases h : i = x <;> simp [FOL.single,h,hr]
  unfold Formula.inst
  induction a with
  | all y a ih =>
    rw [replace,Formula.subst,stable a _ sub]
    by_cases h : y = x
    · subst y
      simp [FOL.single,identitySubst]
    · have e : Function.update (FOL.single x r) y (Term.var y) = FOL.single x r := by
        funext i
        by_cases hi : i = y <;> simp [FOL.single,hi,h]
      simp [h,e,ih]
  | _ => simp [replace,Formula.subst, *]

theorem agreement : Spec.agreement := by
  intro P x r hr
  constructor
  · intro t
    simp [subst,closed,validT,parseT,hr]
  · intro a
    have ht : ¬ validT P (form a) := disjoint _ _
    exact ⟨replace_eq x r hr a, by simp [subst,closed,validF,ht,parseT,parseF,hr,
      replace_eq x r hr]⟩

theorem term_injective : Function.Injective (term (P := P)) := by
  intro a b h
  simpa only [parseT] using congrArg (fun k => (parse P k).1) h

theorem form_injective : Function.Injective (form (P := P)) := by
  intro a b h
  simpa only [parseF] using congrArg (fun k => (parse P k).2) h

theorem term_queries (t : Tm P) (x : ℕ) :
    indices P (term t) = indicesT t ∧ (free P x (term t) ↔ x ∈ t.varFinset) := by
  have h : ¬ validF P (term t) := fun e => disjoint t _ (Eq.symm e)
  simp [indices,free,h,validT,parseT]

theorem form_queries (a : Fm P) (x : ℕ) :
    indices P (form a) = indicesF a ∧ (free P x (form a) ↔ x ∈ a.fv) := by
  have h : ¬ validT P (form a) := disjoint _ _
  simp [indices,free,h,validF,parseF]

theorem reject (k : ℕ) (ht : ¬validT P k) (hf : ¬validF P k) (x r : ℕ) :
    indices P k = [] ∧ maximum P k = 0 ∧ ¬occurs P x k ∧ ¬free P x k ∧
    subst P (x,r) k = 0 ∧ subst P (x,k) r = 0 := by
  simp [indices,maximum,occurs,free,subst,closed,ht,hf]

end PC2D1.FND04.SyntaxCodes
