import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.GraphTags
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax
namespace PC2D1.FND05.GraphTags
open EffectiveSyntax
universe u
variable {M V : Type u}
set_option maxHeartbeats 800000

private theorem snoc {α : Type u} (l : List α) (x : α) (P : ℕ → α → Prop) :
    (∀ i y, (l ++ [x])[i]? = some y → P i y) ↔
    P l.length x ∧ ∀ i y, l[i]? = some y → P i y := by
  constructor
  · intro h
    refine ⟨h _ _ (by simp), fun i y e => h i y ?_⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]
    exact e
  · rintro ⟨h,g⟩ i y e
    by_cases hi : i < l.length
    · rw [List.getElem?_append_left hi] at e
      exact g i y e
    · have := (List.getElem?_eq_some_iff.mp e).choose
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      obtain rfl : i = l.length := by omega
      simp at e
      exact e ▸ h

private theorem slot_sem (E : V → V → Prop) (a : Name → V) (r) (xs : List ℕ) :
    (slots r xs).holds E a ↔ E (a (.t r)) (a .tuple) ∧
      ∀ i y, (xs.map (fun x => a (.src x))).reverse[i]? = some y →
        ∃ z, E (a .tuple) z ∧ E (a (.b r i)) z ∧ E z y := by
  induction xs with
  | nil => simp [slots, GraphF.holds]
  | cons x xs ih =>
    simp only [slots, GraphF.holds, ih, List.map_cons, List.reverse_cons, snoc]
    simp [Function.update, and_left_comm, and_comm]

private theorem atom_sem (E : V → V → Prop) (a : Name → V) (r xs) :
    (translate (.atom r xs)).holds E a ↔
      readTuple E a r (xs.map fun x => a (.src x)) := by
  simp [translate, GraphF.holds, slot_sem, Function.update, readTuple]

theorem transfer : transferSpec.{u} := by
  intro M V R E a j ρ s l p
  induction p generalizing l a ρ with
  | atom r xs =>
    rintro ⟨e,h⟩ ha hd hr
    rw [atom_sem, RelF.holds, hr _ _ (by simpa using e), List.map_map]
    rw [List.map_congr_left (fun x hx => ha x (h x hx) : ∀ x ∈ xs, a (.src x) = (j ∘ ρ) x)]
    rfl
  | neg p ih =>
    intro hp ha hd hr
    exact not_congr (ih _ _ _ hp ha hd hr)
  | conj p q ih iq =>
    rintro ⟨hp,hq⟩ ha hd hr
    exact and_congr (ih _ _ _ hp ha hd hr) (iq _ _ _ hq ha hd hr)
  | ex x p ih =>
    intro hp ha hd hr
    simp only [translate, GraphF.holds, RelF.holds, Function.update_self]
    have step (m : M) :
        (translate p).holds E (Function.update a (.src x) (j m)) ↔
          p.holds R (Function.update ρ x m) := by
      apply ih _ _ (x::l) hp
      · intro y hy
        by_cases e : y = x
        · subst y; simp
        · simp [Function.update, e, ha y (by simpa [e] using hy)]
      · simpa [Function.update] using hd
      · simpa [readTuple, Function.update] using hr
    constructor
    · rintro ⟨v,h,hp'⟩
      simp [Function.update] at h
      obtain ⟨m,rfl⟩ := (hd v).mp h
      exact ⟨m,(step m).mp hp'⟩
    · rintro ⟨m,h⟩
      exact ⟨j m, by simpa [Function.update] using (hd _).mpr ⟨m,rfl⟩, (step m).mpr h⟩

inductive Vertex (M : Type u) where
  | elem (x : M)
  | mark (n : Name)
  | record (r : ℕ) (xs : List M)
  | place (r : ℕ) (xs : List M) (i : ℕ)

open Vertex
inductive Edge (s : List ℕ) (R : Relations M) : Vertex M → Vertex M → Prop where
  | dom (x) : Edge s R (.mark .d) (.elem x)
  | tag {r xs} (h : s[r]? = some (List.length xs)) (t : R r xs) :
      Edge s R (.mark (.t r)) (.record r xs)
  | out {r xs i} (t : R r xs) (h : i < xs.length) : Edge s R (.record r xs) (.place r xs i)
  | pos {r xs i} (t : R r xs) (h : i < xs.length) : Edge s R (.mark (.b r i)) (.place r xs i)
  | val {r xs i x} (t : R r xs) (h : (List.reverse xs)[i]? = some x) :
      Edge s R (.place r xs i) (.elem x)

theorem expansion : expansionSpec.{u} := by
  intro M R s
  refine ⟨Vertex M, Edge s R, mark, elem, (fun _ _ => elem.inj), (fun _ _ => mark.inj), by simp, ?_, ?_⟩
  · intro v
    constructor
    · intro h
      cases h with | dom x => exact ⟨x,rfl⟩
    · rintro ⟨m,rfl⟩
      exact .dom m
  intro r ys hy
  unfold readTuple
  rw [← List.map_reverse]
  constructor
  · intro h
    refine ⟨record r ys,.tag hy h,?_⟩
    intro i y e
    rw [List.getElem?_map] at e
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp e
    have hi : i < ys.length := by simpa using (List.getElem?_eq_some_iff.mp hx).choose
    exact ⟨place r ys i,.out h hi,.pos h hi,.val h hx⟩
  · rintro ⟨v,hv,h⟩
    cases hv with
    | @tag _ xs hx t =>
      have eq : ys.reverse = xs.reverse := by
        apply List.ext_getElem?
        intro i
        cases e : ys.reverse[i]? with
        | none =>
          have len := Option.some.inj (hy.symm.trans hx)
          rw [List.getElem?_eq_none_iff] at e
          symm
          apply List.getElem?_eq_none_iff.mpr
          simpa [len] using e
        | some x =>
          obtain ⟨z,hz,hb,he⟩ := h i (elem x) (by rw [List.getElem?_map,e]; rfl)
          cases hz
          cases hb
          cases he with | val _ hx' => exact hx'.symm
      have : ys = xs := by simpa using congrArg List.reverse eq
      exact this.symm ▸ t

private theorem bind (E : V → V → Prop) (p : GraphF) (l : List Name) (a : Name → V) :
    (l.foldr GraphF.ex p).holds E a ↔
      ∃ b, p.holds E b ∧ ∀ x, x ∉ l → b x = a x := by
  induction l generalizing a with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, not_false_eq_true, forall_const]
    exact ⟨fun h => ⟨a,h,fun _ => rfl⟩, fun ⟨b,h,e⟩ => funext e ▸ h⟩
  | cons x l ih =>
    simp only [List.foldr_cons, GraphF.holds, ih]
    constructor
    · rintro ⟨v,b,h,g⟩
      refine ⟨b,h,fun y hy => ?_⟩
      simp at hy
      rw [g y hy.2,Function.update_of_ne hy.1]
    · rintro ⟨b,h,g⟩
      refine ⟨b x,b,h,fun y hy => ?_⟩
      by_cases e : y = x
      · simp [e]
      · rw [Function.update_of_ne e, g y (by simp [hy,e])]

theorem sat : satSpec.{u} := by
  intro s p hp
  unfold sentence
  constructor
  · rintro ⟨M,⟨m⟩,R,ρ,h⟩
    obtain ⟨V,E,a,j,_,_,_,hd,hr⟩ := expansion M R s
    refine ⟨V,⟨j m⟩,E,a,(bind ..).mpr ⟨a,?_,fun _ _ => rfl⟩⟩
    refine ⟨⟨j m,?_⟩,(transfer R E a j ρ s [] p hp (by simp) hd hr).mpr h⟩
    simpa [GraphF.holds, Function.update] using (hd _).mpr ⟨m,rfl⟩
  · rintro ⟨V,_,E,a,h⟩
    obtain ⟨b,⟨⟨v,hv⟩,ht⟩,_⟩ := (bind ..).mp h
    let D := {x : V // E (b .d) x}
    let d : D := ⟨v, by simpa [GraphF.holds, Function.update] using hv⟩
    let R : Relations D := fun r xs => readTuple E b r (xs.map Subtype.val)
    refine ⟨D,⟨d⟩,R,fun _ => d,(transfer R E b Subtype.val (fun _ => d) s [] p hp
      (by simp) ?_ (by intros; rfl)).mp ht⟩
    exact fun x => ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,fun ⟨y,e⟩ => e ▸ y.property⟩

private theorem closed_slots {r xs} {l : List Name}
    (ht : Name.t r ∈ l) (hu : Name.tuple ∈ l)
    (hb : ∀ i < List.length xs, Name.b r i ∈ l)
    (ha : ∀ x ∈ xs, Name.src x ∈ l) : (slots r xs).closedIn l := by
  induction xs with
  | nil => exact ⟨ht,hu⟩
  | cons x xs ih =>
    have hx := ha x (by simp)
    have hi := hb xs.length (by simp)
    have tail := ih (fun i h => hb i (by simp; omega)) (fun y h => ha y (by simp [h]))
    simp [slots,GraphF.closedIn,hu,hx,hi,tail]

private theorem closed_translate (s : List ℕ) (p : RelF) (l : List ℕ) (k : List Name)
    (hp : p.valid s l) (hm : ∀ n ∈ markers s, n ∈ k)
    (ha : ∀ x ∈ l, Name.src x ∈ k) : (translate p).closedIn k := by
  induction p generalizing l k with
  | atom r xs =>
    obtain ⟨e,h⟩ := hp
    have hr := List.mem_range.mpr (List.getElem?_eq_some_iff.mp e).choose
    apply closed_slots
    · exact List.mem_cons_of_mem _ (hm _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)))
    · simp
    · intro i hi
      exact List.mem_cons_of_mem _ (hm _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨r,hr,by simp [e,hi]⟩)))
    · exact fun x hx => List.mem_cons_of_mem _ (ha x (h x hx))
  | neg p ih => exact ih l k hp hm ha
  | conj p q ih iq => exact ⟨ih l k hp.1 hm ha,iq l k hp.2 hm ha⟩
  | ex x p ih =>
    refine ⟨⟨List.mem_cons_of_mem _ (hm .d (by simp [markers])),by simp⟩,
      ih (x::l) (.src x::k) hp (fun n h => List.mem_cons_of_mem _ (hm n h)) ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · simp
    · exact List.mem_cons_of_mem _ (ha y h)

private theorem closed_bind (l k : List Name) (p : GraphF)
    (h : ∀ t : List Name, (∀ n ∈ l, n ∈ t) → (∀ n ∈ k, n ∈ t) → p.closedIn t) :
    (l.foldr GraphF.ex p).closedIn k := by
  induction l generalizing k with
  | nil => exact h k (by simp) (by simp)
  | cons x xs ih =>
    apply ih (x::k)
    intro t hx hk
    exact h t (by simpa using And.intro (hk x (by simp)) hx)
      (fun n hn => hk n (by simp [hn]))

theorem closed : closedSpec := by
  intro s p hp
  apply closed_bind
  intro t hm _
  exact ⟨⟨List.mem_cons_of_mem _ (hm .d (by simp [markers])),by simp⟩,
    closed_translate s p [] t hp hm (by simp)⟩

private theorem name_inj : Function.Injective Name.code := by
  intro a b
  cases a <;> cases b <;> simp [Name.code,Nat.pair_eq_pair]

private theorem rel_inj : Function.Injective RelF.code := by
  intro p
  induction p <;> intro q <;> cases q <;> simp [RelF.code,pack_inj.eq_iff] <;> grind

private theorem graph_inj : Function.Injective GraphF.code := by
  intro p
  induction p <;> intro q <;> cases q <;> simp [GraphF.code,name_inj.eq_iff] <;> grind

private def slotStep (r x : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  (v.1+1, node 7 (node 8 Name.slot.code
    (node 7 (node 6 Name.tuple.code Name.slot.code)
      (node 7 (node 6 (Name.b r v.1).code Name.slot.code)
        (node 6 Name.slot.code (Name.src x).code)))) v.2)

private def slotCode (r : ℕ) (xs : List ℕ) :=
  xs.foldr (slotStep r) (0,node 6 (Name.t r).code Name.tuple.code)

private theorem slot_correct (r xs) :
    slotCode r xs = (xs.length,(slots r xs).code) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change slotStep r x (slotCode r xs) = _
    rw [ih]
    rfl

private theorem mkNode {A : Type} [Primcodable A] (k : ℕ) {a b : A → ℕ}
    (ha : Primrec a) (hb : Primrec b) : Primrec (fun x => node k (a x) (b x)) :=
  node_pr.comp ((Primrec.const k).pair (ha.pair hb))

private theorem slot_pr : Primrec₂ slotCode := by
  unfold Primrec₂ slotCode
  apply Primrec.list_foldr (h := fun p q => slotStep p.1 q.1 q.2) .snd
  · exact (Primrec.const 0).pair (mkNode 6 (Primrec₂.natPair.comp (.const 2) .fst) (.const _))
  · let T := (ℕ × List ℕ) × ℕ × ℕ × ℕ
    have r : Primrec (fun p : T => p.1.1) := Primrec.fst.comp .fst
    have x : Primrec (fun p : T => p.2.1) := Primrec.fst.comp .snd
    have i : Primrec (fun p : T => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
    have c : Primrec (fun p : T => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
    have b := Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp r i)
    have a := Primrec₂.natPair.comp (Primrec.const 0) x
    exact ((Primrec.succ.comp i).pair (mkNode 7 (mkNode 8 (.const Name.slot.code)
      (mkNode 7 (.const (node 6 Name.tuple.code Name.slot.code))
        (mkNode 7 (mkNode 6 b (.const Name.slot.code))
          (mkNode 6 (.const Name.slot.code) a)))) c)).to₂

private abbrev State := List ℕ × ℕ

private def step (p : Input State) : State :=
  let k := p.1
  let x := p.2.1
  let l := p.2.2.2.1
  let r := p.2.2.2.2
  (x :: r.1,
   bif k == 6 then node 8 Name.tuple.code (slotCode x r.1).2 else
   bif k == 8 then node 8 (Name.src x).code (node 7 (node 6 Name.d.code (Name.src x).code) r.2) else
   bif k == 4 then node 4 0 r.2 else node 7 l.2 r.2)

private def walk := fold (([],0) : State) step

private theorem walk_pack (xs : List ℕ) : (walk (pack xs)).1 = xs := by
  induction xs with
  | nil => simp [walk,pack]
  | cons x xs ih =>
    change (walk (node 0 x (pack xs))).1 = _
    unfold walk at *
    simp only [fold_node,step,ih]

private theorem walk_correct (p : RelF) : (walk p.code).2 = (translate p).code := by
  have aux := walk_pack
  unfold walk at *
  induction p <;> simp [RelF.code,step,translate,GraphF.code,aux,slot_correct, *]

private theorem step_pr : Primrec step := by
  have k : Primrec (fun p : Input State => p.1) := .fst
  have x : Primrec (fun p : Input State => p.2.1) := Primrec.fst.comp .snd
  have lr : Primrec (fun p : Input State => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  have l := Primrec.snd.comp (Primrec.fst.comp lr)
  have r := Primrec.snd.comp (Primrec.snd.comp lr)
  have xs := Primrec.fst.comp (Primrec.snd.comp lr)
  have test := fun i : ℕ => Primrec.beq.comp k (Primrec.const i)
  have a := Primrec₂.natPair.comp (Primrec.const 0) x
  exact (Primrec.list_cons.comp x xs).pair (Primrec.cond (test 6)
    (mkNode 8 (.const Name.tuple.code) (Primrec.snd.comp (slot_pr.comp x xs)))
    (Primrec.cond (test 8) (mkNode 8 a (mkNode 7 (mkNode 6 (.const Name.d.code) a) r))
      (Primrec.cond (test 4) (mkNode 4 (.const 0) r) (mkNode 7 l r))))

private def wrap (l : List Name) (n : ℕ) :=
  l.foldr (fun x c => node 8 x.code c) n

private theorem wrap_pr (l : List Name) : Primrec (wrap l) := by
  induction l with
  | nil => exact Primrec.id
  | cons x xs ih => exact mkNode 8 (.const x.code) ih

private theorem wrap_code (l : List Name) (q : GraphF) :
    wrap l q.code = (l.foldr GraphF.ex q).code := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change node 8 x.code (wrap xs q.code) = node 8 x.code (xs.foldr GraphF.ex q).code
    rw [ih]

theorem effective : effectiveSpec := by
  refine ⟨rel_inj,graph_inj,fun s => ?_⟩
  let d := GraphF.ex .tuple (.edge .d .tuple)
  have h : Computable walk :=
    (fold_comp ([],0) (g := fun _ : ℕ => step)
      (step_pr.to_comp.comp Computable.snd).to₂).comp (Computable.const 0) Computable.id
  refine ⟨fun c => wrap (markers s) (node 7 d.code (walk c).2),
    (wrap_pr _).to_comp.comp (node_pr.to_comp.comp ((Computable.const 7).pair
      ((Computable.const d.code).pair (Computable.snd.comp h)))), fun p => ?_⟩
  simp only [walk_correct]
  exact wrap_code _ (.conj d (translate p))

end PC2D1.FND05.GraphTags
