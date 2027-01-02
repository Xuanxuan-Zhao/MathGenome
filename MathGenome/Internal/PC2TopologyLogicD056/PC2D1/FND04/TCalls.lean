import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TCalls
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TCodes

namespace PC2D1.FND04.TCalls
open TCodes TCodes.Alphabet TInterpret.Internal JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection (D)
open private evalD constD varD pD relD eqD tagEq pairEq tripleD orD foldD foldNil foldCons
  foldStepD foldInd pairByD executeMono executeSet executeChange executeAgree ruleD stableD StableAt
  nilChange joinLaw changeCons atomLaw prepend numInj detD Determinate from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe v
variable {M : Type v} [Nonempty M] {E : M → M → Prop} {c : Alphabet M}
variable (Z : modelsZF E) (hc : Realizes E c)
variable {α : Type} {e r i t a z : M}
include Z hc
set_option maxHeartbeats 2500000

local macro "simpleD" z:ident h:ident : tactic =>
  `(tactic| repeat' first
    | apply D.and
    | apply orD
    | apply D.neg
    | apply D.imp
    | apply D.all
    | apply D.ex
    | apply relD (P := Eq) (eqD _)
    | apply relD (P := _) (D.mem _)
    | apply varD
    | apply constD
    | apply pD $z $h)

private theorem prepD : Reflection.Def₂ E (Prepend c E) := by
  intro α i j
  unfold Prepend
  simpleD Z hc

theorem tailD (i j : α) : D E (fun s => Tail c E (s i) (s j)) := by
  unfold Tail Generated Supports
  unfold Prepend
  simpleD Z hc

private theorem tailCases (e r : M) :
    Tail c E e r ↔ e = r ∨ ∃ x l, e = c.p x l ∧ Tail c E l r := by
  rw [Tail,(generate E Z _ (prepD Z hc)).2.1]
  constructor
  · rintro ⟨S,(⟨t,h⟩|⟨x,l,t,h,p⟩),q⟩
    · obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp h
      exact .inl rfl
    · obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp h
      exact .inr ⟨x,l,rfl,q _ p⟩
  · rintro (rfl|⟨x,l,rfl,p⟩)
    · exact ⟨c.nil,.inl ⟨_,rfl⟩,fun i h => (hc.1 i h).elim⟩
    obtain ⟨S,h⟩ := two Z (c.p l r) (c.p l r)
    refine ⟨S,.inr ⟨x,l,r,rfl,(h _).mpr (.inl rfl)⟩,?_⟩
    intro j hj
    obtain rfl := ((h j).mp hj).elim id id
    exact p

theorem tailRefl (r : M) : Tail c E r r := (tailCases Z hc _ _).mpr (.inl rfl)

theorem tailNil (r : M) : Tail c E c.nil r ↔ r = c.nil := by
  rw [tailCases Z hc]
  have dis := ((TCodes.coding E Z).2 c hc).2.1
  simp [Ne.symm (dis _ _),eq_comm (a := c.nil)]

theorem tailCons (x e r : M) : Tail c E (c.p x e) r ↔ c.p x e = r ∨ Tail c E e r := by
  rw [tailCases Z hc]
  simp [pairEq Z hc]

private theorem tailInd (P : M → M → Prop) (d : Reflection.Def₂ E P)
    (b : ∀ r, P r r) (k : ∀ x e r, Tail c E e r → P e r → P (c.p x e) r)
    (h : Tail c E e r) : P e r := by
  let W (j) := ∀ u v, j = c.p u v → Tail c E u v ∧ P u v
  have w : D E (fun s : Unit → M => W (s ())) := by
    unfold W
    apply D.all
    apply D.all
    apply D.imp
    · simpleD Z hc
    exact (tailD Z hc _ _).and (d _ _)
  refine ((generate E Z _ (prepD Z hc)).2.2 W w ?_ _ h _ _ rfl).2
  rintro j S (⟨t,h⟩|⟨x,l,t,h,p⟩) ih u v rfl
  · obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp h
    exact ⟨tailRefl Z hc _,b _⟩
  · obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp h
    obtain ⟨a,b'⟩ := ih _ p _ _ rfl
    exact ⟨(tailCons Z hc _ _ _).mpr (.inr a),k _ _ _ a b'⟩

theorem tailTrans (e s r : M) (h : Tail c E e s) (p : Tail c E s r) : Tail c E e r := by
  refine tailInd Z hc (fun x y => Tail c E y r → Tail c E x r) ?_ (fun _ => id)
    (fun x l t _ ih q => (tailCons Z hc _ _ _).mpr (.inr (ih q))) h p
  intro α i j
  exact ((tailD Z hc true false).sub (fun b => if b then .inl j else .inr r)).imp
    ((tailD Z hc true false).sub (fun b => if b then .inl i else .inr r))

private theorem comparable (s : M) (h : Tail c E e r) (p : Tail c E e s) :
    Tail c E r s ∨ Tail c E s r := by
  refine tailInd Z hc (fun x y => ∀ t, Tail c E x t → Tail c E y t ∨ Tail c E t y)
    ?_ (fun _ _ q => .inl q) ?_ h s p
  · intro α i j
    apply D.all
    apply D.imp
    · apply tailD Z hc
    apply orD <;> apply tailD Z hc
  · intro x l y u ih t q
    rcases (tailCons Z hc _ _ _).mp q with rfl|v
    · exact .inr ((tailCons Z hc _ _ _).mpr (.inr u))
    exact ih _ v

private def App (c : Alphabet M) (E : M → M → Prop) (j : M) :=
  ∀ l r e, j = c.append l r e → Tail c E e r

private theorem otherApp (n : Nat) (l : List M) (h : n ≠ 4) : App c E (c.tag n l) := by
  simp [App,Alphabet.append,tagEq Z hc,h]

theorem tailAppend (l r e : M) (p : c.Accepted E (c.append l r e)) : Tail c E e r := by
  refine (TCodes.verification E Z c hc).2.2.2 (App c E) ?_ ?_ _ p l r e rfl
  · unfold App
    simp only [Alphabet.append,tag,seq,List.foldr_cons,List.foldr_nil]
    apply D.all
    apply D.all
    apply D.all
    apply D.imp
    · simpleD Z hc
    apply tailD Z hc
  intro j ps a ih
  cases a with
  | nilAppend t =>
    intro l r e eq
    simp [Alphabet.append,tagEq Z hc,seq,pairEq Z hc] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact tailRefl Z hc _
  | consAppend x l r t =>
    intro l' r' e eq
    simp [Alphabet.append,tagEq Z hc,seq,pairEq Z hc] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact (tailCons Z hc _ _ _).mpr (.inr (ih _ (.head _) l r t rfl))
  | _ => exact otherApp Z hc _ _ (by decide)

omit Z hc in
theorem suffixes : Expected.suffixes.{v} := by
  intro M _ E Z c hc
  exact ⟨tailD Z hc,tailRefl Z hc,tailTrans Z hc,tailNil Z hc,tailCons Z hc,tailAppend Z hc⟩

private def inc (c : Alphabet M) : HeadRule M := fun _ _ i j => j = c.p c.nil i
private def Len (c : Alphabet M) (E : M → M → Prop) (r i : M) :=
  Fold c E c.nil (inc c) c.nil r i

private theorem incD : HeadD E (inc c) := by
  intro α d x i j
  unfold inc
  simpleD Z hc

private theorem lenD (i j : α) : D E (fun s => Len c E (s i) (s j)) :=
  (foldD Z hc (incD Z hc) c.nil (0 : Fin 3) 1 2).sub ![.inr c.nil,.inl i,.inl j]

private def Sizing (c : Alphabet M) (E : M → M → Prop) (j : M) :=
  ∀ l i, j = c.sizeOfList l i → Len c E l i

private theorem otherSize (n : Nat) (l : List M) (h : n ≠ 15) : Sizing c E (c.tag n l) := by
  simp [Sizing,sizeOfList,tagEq Z hc,h]

private theorem lengthOf (p : c.Accepted E (c.sizeOfList r i)) : Len c E r i := by
  refine (TCodes.verification E Z c hc).2.2.2 (Sizing c E) ?_ ?_ _ p r i rfl
  · unfold Sizing
    simp only [sizeOfList,tag,seq,List.foldr_cons,List.foldr_nil]
    apply D.all
    apply D.all
    apply D.imp
    · simpleD Z hc
    apply lenD Z hc
  intro j ps a ih
  cases a with
  | lenZero =>
    intro l i eq
    simp [sizeOfList,tagEq Z hc,seq,pairEq Z hc] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact (foldNil Z hc (incD Z hc) _ _ _).mpr rfl
  | lenNext x l i =>
    intro l' i' eq
    simp [sizeOfList,tagEq Z hc,seq,pairEq Z hc] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact (foldCons Z hc (incD Z hc) _ _ _ _ _).mpr ⟨i,ih _ (.head _) l i rfl,rfl⟩
  | _ => exact otherSize Z hc _ _ (by decide)

private theorem peel (h : Len c E r (c.p c.nil i)) :
    ∃ x l, r = c.p x l ∧ Len c E l i := by
  unfold Len Fold at h
  obtain ⟨S,q,p⟩ := (generate E Z _ (foldStepD Z hc (incD Z hc) c.nil c.nil)).2.1 _ |>.mp h
  rcases q with eq|⟨x,l,y,z,eq,u,k⟩
  · exact (((TCodes.coding E Z).2 c hc).2.1 _ _ ((pairEq Z hc _ _ _ _).mp eq).2).elim
  obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp eq
  obtain rfl := ((pairEq Z hc _ _ _ _).mp k).2
  exact ⟨x,l,rfl,p _ u⟩

private theorem shorter (h : Len c E e i) (x : M) (p : Tail c E e (c.p x r)) :
    ¬ Len c E r i := by
  let P (l j : M) := ∀ y s, Tail c E l (c.p y s) → ¬ Len c E s j
  have d : Reflection.Def₂ E P := by
    intro α a b
    unfold P
    apply D.all
    apply D.all
    apply D.imp
    · apply relD (P := Tail c E) (tailD Z hc)
      simpleD Z hc
    apply D.neg
    apply lenD Z hc
  refine foldInd Z hc (incD Z hc) P d ?_ ?_ h x r p
  · intro y s q
    exact (((TCodes.coding E Z).2 c hc).2.1 _ _ ((tailNil Z hc _).mp q)).elim
  · rintro y l j k ih eq a b q v
    change k = c.p c.nil j at eq
    subst k
    obtain ⟨w,s,rfl,u⟩ := peel Z hc v
    apply ih w s _ u
    rcases (tailCons Z hc _ _ _).mp q with g|g
    · rw [((pairEq Z hc _ _ _ _).mp g).2]
      exact tailRefl Z hc _
    exact tailTrans Z hc _ _ _ g ((tailCons Z hc _ _ _).mpr (.inr (tailRefl Z hc _)))

private def Located (c : Alphabet M) (E : M → M → Prop) (e i t : M) :=
  ∃ d a r, Tail c E e (c.p (c.decl d t a) r) ∧ Len c E r i

private theorem locatedUnique {u : M} (p : Located c E e i t) (q : Located c E e i u) :
    t = u := by
  obtain ⟨d,a,r,h,v⟩ := p
  obtain ⟨b,f,s,k,w⟩ := q
  rcases comparable Z hc _ h k with l|l
  · rcases (tailCons Z hc _ _ _).mp l with g|g
    · simp [decl,seq,pairEq Z hc] at g
      exact g.1.2.1
    exact (shorter Z hc v _ g w).elim
  · rcases (tailCons Z hc _ _ _).mp l with g|g
    · simp [decl,seq,pairEq Z hc] at g
      exact g.1.2.1.symm
    exact (shorter Z hc w _ g v).elim

private def reader (c : Alphabet M) (t r : M) := c.p (c.n 2) (c.p t r)

private def ReadStep (c : Alphabet M) (Q : M → Prop) (t r a z : M) :=
  (a = c.nil ∧ Q (fact c t r c.nil c.nil z)) ∨
  ∃ x d l y, a = c.p (c.p x d) l ∧ Q (fact c x d c.nil c.nil y) ∧
    Q (fact c (c.atom (reader c t (c.p r y))) c.nil c.nil l z)

private def Action (c : Alphabet M) (E : M → M → Prop) (U one o e : M)
    (Q : M → Prop) (i a z : M) :=
  (∃ j : Fin 36, i = c.n j.val ∧ Execute c E Q (table c E U one o j.val) a z) ∨
  (∃ k t, i = c.p (c.n 1) k ∧ Located c E e k t ∧
    Q (fact c (c.atom (reader c t c.nil)) c.nil c.nil a z)) ∨
  ∃ t r, i = reader c t r ∧ ReadStep c Q t r a z

private def dispatch (c : Alphabet M) (E : M → M → Prop) (U one o e : M) : HeadRule M :=
  fun i a z S => Action c E U one o e (fun j => E j S) i a z

variable {U one o : M}

private theorem locD (e : M) (i j : α) : D E (fun s => Located c E e (s i) (s j)) := by
  unfold Located
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.and
  · simp only [decl,seq,List.foldr_cons,List.foldr_nil]
    apply relD (P := Tail c E) (tailD Z hc) <;> simpleD Z hc
  apply lenD Z hc

private theorem dispatchD (U one o e : M) : HeadD E (dispatch c E U one o e) := by
  intro α i a z S
  unfold dispatch Action
  apply orD
  · exact headsD Z hc U one o i a z S
  apply orD
  · apply D.ex
    apply D.ex
    apply D.and
    · simpleD Z hc
    apply D.and
    · apply locD Z hc
    simp only [fact,atom,tag,seq,List.foldr_cons,List.foldr_nil,reader]
    simpleD Z hc
  simp only [ReadStep,fact,atom,tag,seq,List.foldr_cons,List.foldr_nil,reader]
  simpleD Z hc

private theorem fires (i a z : M) :
    Fires c E (dispatch c E U one o e) i a z ↔
    Action c E U one o e (Generated E (Rule c E (dispatch c E U one o e))) i a z := by
  constructor
  · rintro ⟨S,(⟨j,g,v⟩|⟨k,t,g,u,v⟩|⟨t,r,g,(⟨b,v⟩|⟨x,d,l,y,b,u,v⟩)⟩),h⟩
    · exact .inl ⟨j,g,executeMono h v⟩
    · exact .inr (.inl ⟨k,t,g,u,h _ v⟩)
    · exact .inr (.inr ⟨t,r,g,.inl ⟨b,h _ v⟩⟩)
    · exact .inr (.inr ⟨t,r,g,.inr ⟨x,d,l,y,b,h _ u,h _ v⟩⟩)
  · rintro (⟨j,g,v⟩|⟨k,t,g,u,v⟩|⟨t,r,g,(⟨b,v⟩|⟨x,d,l,y,b,u,v⟩)⟩)
    · obtain ⟨S,p,h⟩ := executeSet Z hc v
      exact ⟨S,.inl ⟨j,g,p⟩,h⟩
    · let f := fact c (c.atom (reader c t c.nil)) c.nil c.nil a z
      obtain ⟨S,h⟩ := two Z f f
      refine ⟨S,.inr (.inl ⟨k,t,g,u,(h _).mpr (.inl rfl)⟩),?_⟩
      intro w hw
      obtain rfl := ((h w).mp hw).elim id id
      exact v
    · let f := fact c t r c.nil c.nil z
      obtain ⟨S,h⟩ := two Z f f
      refine ⟨S,.inr (.inr ⟨t,r,g,.inl ⟨b,(h _).mpr (.inl rfl)⟩⟩),?_⟩
      intro w hw
      obtain rfl := ((h w).mp hw).elim id id
      exact v
    · obtain ⟨S,h⟩ := two Z (fact c x d c.nil c.nil y)
        (fact c (c.atom (reader c t (c.p r y))) c.nil c.nil l z)
      refine ⟨S,.inr (.inr ⟨t,r,g,.inr ⟨x,d,l,y,b,(h _).mpr (.inl rfl),
        (h _).mpr (.inr rfl)⟩⟩),?_⟩
      intro w hw
      rcases (h w).mp hw with rfl|rfl
      · exact u
      exact v

local notation "H₀" => dispatch c E U one o e
local notation "V₀" => interpret c E H₀
local notation "G₀" => Generated E (Rule c E H₀)

private theorem atomAct (i r a z : M) :
    V₀ (c.atom i) r c.nil a z ↔ Action c E U one o e G₀ i a z := by
  rw [atomLaw Z hc (dispatchD Z hc U one o e),and_iff_right rfl,fires Z hc]

private theorem stableAction {S b : M}
    (ih : ∀ j, E j S → StableAt c E H₀ j)
    (q : H₀ i a z S) (h : Change c V₀ E a b) :
    Action c E U one o e G₀ i b z := by
  rcases q with ⟨j,g,v⟩|⟨k,t,g,u,v⟩|⟨t,r,g,(⟨rfl,v⟩|⟨x,d,l,y,rfl,u,v⟩)⟩
  · exact .inl ⟨j,g,executeChange Z hc h (executeMono (fun j w => (ih j w).1) v)⟩
  · exact .inr (.inl ⟨k,t,g,u,(ih _ v).2 _ _ _ _ _ rfl _ h⟩)
  · exact .inr (.inr ⟨t,r,g,.inl ⟨(nilChange Z hc h).symm,(ih _ v).1⟩⟩)
  · obtain ⟨x',d',l',b',m,w⟩ := changeCons Z hc h
    exact .inr (.inr ⟨t,r,g,.inr ⟨x',d',l',y,b',m _ _ _ (ih _ u).1,
      (ih _ v).2 _ _ _ _ _ rfl _ w⟩⟩)

private theorem machine : Machine c V₀ := by
  have d : HeadD E H₀ := dispatchD Z hc U one o e
  have fixed := generate E Z _ (ruleD Z hc d)
  have st : ∀ j, G₀ j → StableAt c E H₀ j := by
    refine fixed.2.2 _ (stableD Z hc d) ?_
    rintro j S f ih
    have g := (fixed.2.1 j).mpr ⟨S,f,fun y h => (ih y h).1⟩
    refine ⟨g,?_⟩
    rintro x r b a z rfl a' h
    obtain ⟨x',r',b',a₀,z',eq,q⟩ := f
    simp only [fact,pairEq Z hc] at eq
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
    by_cases k : a = c.nil
    · subst a
      obtain rfl := nilChange Z hc h
      exact g
    rcases q with ⟨_,_,_,_,u⟩|⟨_,_,_,_,_,_,u,_⟩|⟨i,rfl,rfl,u⟩|⟨f,y,rfl,rfl,u⟩|⟨_,_,_,_,u,_⟩
    · exact (k u).elim
    · exact (k u).elim
    · exact (atomAct Z hc _ _ _ _).mpr (stableAction Z hc ih u h)
    · exact (joinLaw Z hc d _ _ _ _ _ _).mpr ⟨rfl,
        (ih _ u).2 _ _ _ _ _ rfl _ (prepend Z hc h (fun _ _ _ v => v))⟩
    · exact (k u).elim
  apply (buildEngine E Z c hc _ d).2.2
  rintro i a b z h ⟨S,q,p⟩
  exact (fires Z hc _ _ _).mpr (stableAction Z hc (fun j w => st j (p j w)) q h)

private theorem disjoint (j k : Nat) (a : M) (h : k ≠ 0) : c.n j ≠ c.p (c.n k) a := by
  cases j with
  | zero => exact (((TCodes.coding E Z).2 c hc).2.1 _ _).symm
  | succ j =>
    intro eq
    exact h (numInj Z hc ((pairEq Z hc _ _ _ _).mp eq).1.symm)

private theorem prim (j : Fin 36) (r a z : M) :
    V₀ (c.atom (c.n j.val)) r c.nil a z ↔
      Execute c E G₀ (table c E U one o j.val) a z := by
  rw [atomAct Z hc]
  constructor
  · rintro (⟨k,h,p⟩|⟨k,t,h,_⟩|⟨t,s,h,_⟩)
    · obtain rfl : j = k := Fin.ext (numInj Z hc h)
      exact p
    · exact (disjoint Z hc _ 1 _ (by decide) h).elim
    exact (disjoint Z hc _ 2 _ (by decide) h).elim
  exact fun p => .inl ⟨j,rfl,p⟩

private theorem readAgree {Q Q' : M → Prop} {w : M}
    (agree : ∀ x r a y y', Q (fact c x r c.nil a y) → Q' (fact c x r c.nil a y') → y = y')
    (p : ReadStep c Q t r a z) (q : ReadStep c Q' t r a w) : z = w := by
  have dis := ((TCodes.coding E Z).2 c hc).2.1
  rcases p with ⟨rfl,p⟩|⟨x,d,l,y,rfl,u,v⟩ <;>
    rcases q with ⟨h,q⟩|⟨x',d',l',y',h,u',v'⟩
  · exact agree _ _ _ _ _ p q
  · exact (dis _ _ h.symm).elim
  · exact (dis _ _ h).elim
  · simp only [pairEq Z hc] at h
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩
    obtain rfl := agree _ _ _ _ _ u u'
    exact agree _ _ _ _ _ v v'

private theorem actionAgree {Q Q' : M → Prop} {w : M}
    (agree : ∀ x r b a y y', Q (fact c x r b a y) → Q' (fact c x r b a y') → y = y')
    (p : Action c E U one o e Q i a z) (q : Action c E U one o e Q' i a w) : z = w := by
  have cross (k t r : M) : c.p (c.n 1) k ≠ reader c t r := fun h =>
    absurd (numInj Z hc ((pairEq Z hc _ _ _ _).mp h).1) (by decide)
  rcases p with ⟨j,rfl,p⟩|⟨k,t,rfl,l,u⟩|⟨t,r,rfl,v⟩ <;>
    rcases q with ⟨j',h,q⟩|⟨k',t',h,l',u'⟩|⟨t',r',h,v'⟩
  · obtain rfl : j = j' := Fin.ext (numInj Z hc h)
    exact executeAgree Z hc (fun _ _ _ _ _ => agree _ _ _ _ _ _) p q
  · exact (disjoint Z hc _ 1 _ (by decide) h).elim
  · exact (disjoint Z hc _ 2 _ (by decide) h).elim
  · exact (disjoint Z hc _ 1 _ (by decide) h.symm).elim
  · obtain rfl := ((pairEq Z hc _ _ _ _).mp h).2
    obtain rfl := locatedUnique Z hc l l'
    exact agree _ _ _ _ _ _ u u'
  · exact (cross _ _ _ h).elim
  · exact (disjoint Z hc _ 2 _ (by decide) h.symm).elim
  · exact (cross _ _ _ h.symm).elim
  · obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp ((pairEq Z hc _ _ _ _).mp h).2
    exact readAgree Z hc (fun _ _ _ _ _ => agree _ _ _ _ _ _) v v'

private theorem functional : Functional V₀ := by
  have d : HeadD E H₀ := dispatchD Z hc U one o e
  have m : Machine c V₀ := machine Z hc
  have read : Readable E V₀ := (buildEngine E Z c hc _ d).1
  have ind : ∀ j, G₀ j → Determinate c V₀ j := by
    refine (generate E Z _ (ruleD Z hc d)).2.2 _ (detD Z hc read) ?_
    rintro j S ⟨x,r,b,a,z,rfl,h⟩ ih x' r' b' a' z' g w v
    simp only [fact,pairEq Z hc] at g
    rcases g with ⟨rfl,rfl,rfl,rfl,rfl⟩
    rcases h with ⟨t,rfl,rfl,rfl,rfl⟩|⟨i,t,y,rfl,rfl,rfl,rfl,u⟩|
      ⟨i,rfl,rfl,p⟩|⟨f,y,rfl,rfl,u⟩|⟨f,y,l,rfl,rfl,rfl,u⟩
    · exact (m.newest _ _ _).mp v
    · exact ih _ u _ _ _ _ _ rfl _ ((m.older _ _ _ _).mp v)
    · exact actionAgree Z hc (Q := fun x => E x S) (Q' := G₀)
        (fun _ _ _ _ _ _ u q => ih _ u _ _ _ _ _ rfl _ q) p ((atomAct Z hc _ _ _ _).mp v)
    · exact ih _ u _ _ _ _ _ rfl _ ((m.join _ _ _ _ _ _).mp v).2
    · obtain ⟨_,y',l',g',v'⟩ := (m.scope _ _ _ _ _).mp v
      obtain ⟨rfl,rfl⟩ := (pairEq Z hc _ _ _ _).mp g'
      exact ih _ u _ _ _ _ _ rfl _ v'
  exact fun _ _ _ _ _ _ p q => ind _ p _ _ _ _ _ rfl _ q

private theorem laws : Semantics c E U one o H₀ := by
  have m : Machine c V₀ := machine Z hc
  have read : Readable E V₀ := (buildEngine E Z c hc _ (dispatchD Z hc U one o e)).1
  have k := prim (U := U) (one := one) (o := o) (e := e) Z hc
  refine ⟨m,read,functional Z hc,k,?_,?_,?_⟩
  · intro s x y r d h p
    exact ((transport E Z c hc V₀ m read).2.1 _ h).2 _ _ _ rfl _ _ p
  · intro d z
    refine (k 26 d c.nil z).trans ?_
    change Execute c E _ (table c E U one o 26) _ _ ↔ _
    simp [table,constResult,Execute,UniqueAt]
    exact Eq.symm
  · intro d x z
    unfold At
    refine (m.join _ _ _ _ _ _).trans ?_
    rw [and_iff_right rfl]
    refine (k 27 d _ z).trans ?_
    change Execute c E _ (table c E U one o 27) _ _ ↔ _
    simp only [table,Execute,UniqueAt,pairEq Z hc]
    constructor
    · rintro ⟨x,r,l,y,⟨⟨rfl,rfl⟩,rfl⟩,v,_,⟨u,rfl⟩,_⟩
      exact ⟨u,v⟩
    · rintro ⟨u,v⟩
      exact ⟨x,d,c.nil,z,⟨⟨rfl,rfl⟩,rfl⟩,v,rfl,⟨u,rfl⟩,fun _ h => h.2⟩

/-- The argument spine of the call can be followed by any pending closures.
The reader starts at the point already computed for this part of the list. -/
private def Pending (c : Alphabet M) (E : M → M → Prop) (R : Eval M)
    (i t δ z j : M) :=
  ∀ xs u, j = c.call i xs u → ∀ ρ a, ListValue c R E δ xs ρ →
    R (c.atom (reader c t ρ)) c.nil c.nil a z → R u δ c.nil a z

variable {R : Eval M}

private theorem pendingD (read : Readable E R) (i t δ z : M) :
    D E (fun s : Unit → M => Pending c E R i t δ z (s ())) := by
  unfold Pending
  simp only [call,atom,reader,tag,seq,List.foldr_cons,List.foldr_nil]
  apply D.all
  apply D.all
  apply D.imp
  · simpleD Z hc
  apply D.all
  apply D.all
  apply D.imp
  · apply tripleD (P := ListValue c R E) (foldD Z hc (pairByD Z hc read) c.nil) <;>
      first | apply varD | apply constD
  apply D.imp <;> apply evalD read <;> simpleD Z hc

private theorem otherPending (i t δ z : M) (n : Nat) (l : List M) (h : n ≠ 12) :
    Pending c E R i t δ z (c.tag n l) := by
  simp [Pending,call,tagEq Z hc,h]

private theorem pending (δ z : M) (loc : Located c E e i t) :
    ∀ j, c.Accepted E j → Pending c E V₀ i t δ z j := by
  have m : Machine c V₀ := machine Z hc
  have read : Readable E V₀ := (buildEngine E Z c hc _ (dispatchD Z hc U one o e)).1
  refine (TCodes.verification E Z c hc).2.2.2 _ (pendingD Z hc read i t δ z) ?_
  intro j ps h ih
  cases h with
  | callNil k =>
    intro xs u g ρ a v w
    simp [call,tagEq Z hc,seq,pairEq Z hc] at g
    obtain ⟨rfl,rfl,rfl⟩ := g
    obtain rfl := (foldNil Z hc (pairByD Z hc read) c.nil δ ρ).mp v
    exact (atomAct Z hc _ _ _ _).mpr (.inr (.inl ⟨_,t,rfl,loc,w⟩))
  | callCons k x l f =>
    intro xs u g ρ a v w
    simp [call,tagEq Z hc,seq,pairEq Z hc] at g
    obtain ⟨rfl,rfl,rfl⟩ := g
    obtain ⟨r,p,y,q,rfl⟩ := (foldCons Z hc (pairByD Z hc read) c.nil δ x l ρ).mp v
    refine (m.join _ _ _ _ _ _).mpr ⟨rfl,ih _ (.head _) l f rfl r _ p ?_⟩
    exact (atomAct Z hc _ _ _ _).mpr (.inr (.inr ⟨t,r,rfl,.inr ⟨x,δ,a,y,rfl,q,w⟩⟩))
  | _ => exact otherPending Z hc _ _ _ _ _ _ (by decide)

private theorem callLaw : Calls c E e V₀ := by
  intro e' l d t a r i xs u δ ρ z suffix app sz callProof values body
  have loc : Located c E e i t :=
    ⟨d,a,r,tailTrans Z hc _ _ _ suffix (tailAppend Z hc _ _ _ app),lengthOf Z hc sz⟩
  apply pending (U := U) (one := one) (o := o) Z hc δ z loc _ callProof xs u rfl ρ c.nil values
  exact (atomAct Z hc _ _ _ _).mpr (.inr (.inr ⟨t,ρ,rfl,.inl ⟨rfl,body⟩⟩))

omit Z hc in
theorem evaluator : Expected.evaluator.{v} := by
  intro M _ E Z c hc U one o e _
  exact ⟨dispatch c E U one o e,dispatchD Z hc U one o e,laws Z hc,callLaw Z hc⟩

end PC2D1.FND04.TCalls
