import Mathlib.Tactic.FinCases
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PAInst
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PARecCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SyntaxCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.PAInst
open Arithmetic HilbertSyntax PABase PACollect PARecordExist Graph PARecCodes FiniteRecords Function SyntaxCodes
noncomputable section
open Classical
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local simp] ez es ev eqn impn alln exn conjn len ltn negn
variable {n m : Nat} {N : Model}

theorem joinEq (x y : N) : join x y = pk x y := by simp [join]
@[simp] theorem jl (x y : N) : fst (join x y) = x := by rw [joinEq,fstPk]
@[simp] theorem jr (x y : N) : snd (join x y) = y := by rw [joinEq,sndPk]
@[simp] theorem litStd (k : Nat) : lit (M := std) k = k := by
  induction k with
  | zero => rfl
  | succ k ih => change Nat.succ (lit (M := std) k) = _; rw [ih]
theorem litInj : Function.Injective (lit (M := N)) := by
  intro i
  induction i with
  | zero =>
    rintro (_|j) e
    · rfl
    · exact (nz (lit (M := N) j) e.symm).elim
  | succ i ih =>
    rintro (_|j) e
    · exact (nz (lit (M := N) i) e).elim
    · exact congrArg Nat.succ (ih (inj (M := N) e))

local instance : Primcodable std.carrier := inferInstanceAs (Primcodable Nat)
open private tuplePR from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR
/-- Uniform positive graph in PA models, primitive recursive on the standard model. -/
structure Good (f : Fn n) : Prop where
  build : BuildsFn f
  pr : Primrec (f std : (Fin n → Nat) → Nat)

namespace Good
variable {f g h k : Fn n}
theorem proj (i : Fin n) : Good (fun _ x => x i : Fn n) :=
  ⟨fun x y => ⟨_,.bounded (.equal y (x i)),fun _ _ => Iff.rfl⟩,
    Primrec.fin_app.comp .id (.const i)⟩
theorem const (i : Nat) : Good (fun _ _ => lit i : Fn n) := by
  constructor
  · intro x y
    refine ⟨_,.bounded (.equal y (numeral i)),?_⟩
    intro M ρ
    have eq : (numeral i : T).realize ρ = lit i := by
      induction i with
      | zero => simp [numeral,lit,Z]
      | succ i ih => rw [numeral,es,ih]; rfl
    rw [eqn,eq]
  · exact .const _

theorem comp {u : Fn m} (hu : Good u) {a : Fin m → Fn n} (ha : ∀ i, Good (a i)) :
    Good (fun M x => u M (fun i => a i M x) : Fn n) := by
  refine ⟨?_,hu.pr.comp (tuplePR fun i => (ha i).pr)⟩
  intro x y
  have b : Rep fun M ρ => ∃ w : Fin m → M,
      (∀ i, w i = a i M (vals x ρ)) ∧ y.realize ρ = u M w := by
    refine bindVec (supp x ∪ y.varFinset) ?_ ?_
    · intro M ρ i hi v' w
      simp only [Finset.mem_union,not_or] at hi
      rw [valsFresh _ _ hi.1,termFresh _ _ hi.2]
    intro t
    exact (repAll (P := fun i M ρ => (t i).realize ρ = a i M (vals x ρ))
      fun i => (ha i).build x (t i)).and (hu.build t y)
  exact b.iff fun M ρ => by simp [← funext_iff]

theorem binary (u : BinaryFn)
    (hr : Rep fun M ρ => ρ 0 = u M (ρ 1) (ρ 2)) (hp : Primrec₂ (u std : Nat → Nat → Nat)) :
    Good (fun M x => u M (x 0) (x 1) : Fn 2) := by
  refine ⟨?_,hp.comp (proj (0 : Fin 2)).pr (proj (1 : Fin 2)).pr⟩
  intro x z
  let r := x 0
  let y := x 1
  change Rep fun M ρ => z.realize ρ = u M (r.realize ρ) (y.realize ρ)
  refine wire (P := fun M ρ w => w = u M (r.realize ρ) (y.realize ρ))
    (r.varFinset ∪ y.varFinset ∪ {0,1,2}) z ?_ ?_
  · intro M ρ i hi w
    simp only [Finset.mem_union,not_or] at hi
    rw [termFresh _ _ hi.1.1,termFresh _ _ hi.1.2]
  intro i hi
  refine wire (P := fun M ρ w => ρ i = u M w (y.realize ρ))
    (y.varFinset ∪ {i,0,1,2}) r ?_ ?_
  · intro M ρ j hj w
    simp only [Finset.mem_union,Finset.mem_insert,not_or] at hj
    rw [termFresh _ _ hj.1,update_of_ne (Ne.symm hj.2.1)]
  intro j hj
  refine wire (P := fun M ρ w => ρ i = u M (ρ j) w)
    {i,j,0,1,2} y ?_ ?_
  · intro M ρ k hk w
    simp only [Finset.mem_insert,not_or] at hk
    rw [update_of_ne (Ne.symm hk.1),update_of_ne (Ne.symm hk.2.1)]
  intro k hk
  obtain ⟨a,ha,e⟩ := hr
  refine ⟨_,.ex 0 (.ex 1 (.ex 2 (.conj (.bounded (.equal (v 0) (v i)))
    (.conj (.bounded (.equal (v 1) (v j))) (.conj (.bounded (.equal (v 2) (v k))) ha))))),?_⟩
  intro M ρ
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj hk
  simp [e M,update,hi.2.1,hi.2.2.1,hi.2.2.2,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2,
    hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2]


theorem bin (u : BinaryFn) (hu : Good (fun M x => u M (x 0) (x 1) : Fn 2))
    (hf : Good f) (hg : Good g) : Good (fun M x => u M (f M x) (g M x) : Fn n) :=
  comp hu (a := ![f,g]) (by intro i; fin_cases i <;> simp [hf,hg])

theorem pairG (hf : Good f) (hg : Good g) :
    Good (fun M x => join (f M x) (g M x) : Fn n) := by
  refine bin (fun _ => join) (binary _ ?_ ?_) hf hg
  · exact ⟨_,.bounded (.equal (v 0) (pair (v 1) (v 2))),fun M ρ => by simp [joinEq]⟩
  · exact Pack.packPR.of_eq (fun x y => ((joinEq (N := std) x y).trans (Update.packStd x y)).symm)



theorem left (hf : Good f) : Good (fun M x => fst (f M x) : Fn n) := by
  refine bin (fun M a _ => fst (N := M) a) (binary (fun M a _ => fst (N := M) a) ?_ ?_) hf hf
  · exact ⟨_,fieldsPos (.bounded (.equal (v 0) (v 3))),fun M ρ => by simp [fieldsSat,fill]⟩
  · exact (Pack.decodePR.1.comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))).to₂.of_eq
      fun a _ => (decodeStd a).1.symm
theorem right (hf : Good f) : Good (fun M x => snd (f M x) : Fn n) := by
  refine bin (fun M a _ => snd (N := M) a) (binary (fun M a _ => snd (N := M) a) ?_ ?_) hf hf
  · exact ⟨_,fieldsPos (.bounded (.equal (v 0) (v 4))),fun M ρ => by simp [fieldsSat,fill]⟩
  · exact (Pack.decodePR.2.comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))).to₂.of_eq
      fun a _ => (decodeStd a).2.symm
theorem read (hf : Good f) (hg : Good g) :
    Good (fun M x => PARecCodes.get (f M x) (g M x) : Fn n) := by
  refine bin (fun M => PARecCodes.get (N := M)) (binary _ ?_ ?_) hf hg
  · have pos : Positive getF := .bounded (both
      (.imp (.cmp true _ _) (rdDelta _ _ _ _ (by decide))) (.imp (.cmp false _ _) (.equal _ _)))
    exact ⟨_,fieldsPos pos,fun M ρ => by simp [fieldsSat,getSat,fill,PARecCodes.get,recordOp]⟩
  · exact Records.operationsPR.2.2.2.2.1.of_eq fun a b => (getStd a b).symm

theorem cond (hf : Good f) (hg : Good g) (hh : Good h) (hk : Good k) :
    Good (fun M x => if f M x = g M x then h M x else k M x : Fn n) := by
  have b : Good (fun _ x => if x 0 = x 1 then x 2 else x 3 : Fn 4) := by
    constructor
    · intro x y
      refine ⟨_,.bounded (both (.imp (.equal (x 0) (x 1)) (.equal y (x 2)))
        (.imp (.neg (.equal (x 0) (x 1))) (.equal y (x 3)))),?_⟩
      intro M ρ
      simp [vals]
      by_cases e : (x 0).realize ρ = (x 1).realize ρ <;> simp [e]
    · exact Primrec.ite (Primrec.eq.comp (proj (0 : Fin 4)).pr (proj (1 : Fin 4)).pr)
        (proj (2 : Fin 4)).pr (proj (3 : Fin 4)).pr
  exact comp b (a := ![f,g,h,k]) (by intro i; fin_cases i <;> simp [hf,hg,hh,hk])

def asUpdate {u : Fn (n+2)} (hu : Good u) : PARecCodes.Update n :=
  ⟨u,hu.build,u std,hu.pr,fun _ => rfl⟩

theorem tableG {u : Fn (n+2)} (hu : Good u) : Good hu.asUpdate.result := by
  obtain ⟨t,ht,dt⟩ := hu.asUpdate.resultGraph
  refine ⟨?_,ht.1.of_eq fun x => (hu.asUpdate.histStd _ _).symm⟩
  intro x y
  have e (M : Model) (ρ : Nat → M) :
      vals (Fin.init x) ρ = Fin.init (vals x ρ) := rfl
  exact (hu.asUpdate.buildsHist (Fin.init x) (x (Fin.last n)) y).iff fun M ρ => by
    rw [e]; rfl

end Good




theorem getHistory (u : PARecCodes.Update n) (x : Fin n → N) {i j : N} (hi : R i j) :
    PARecCodes.get (u.hist x j) i = u.fn N (Fin.snoc (Fin.snoc x i) (u.hist x i)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,L⟩ := listGraphs
  obtain ⟨t,_,h⟩ := u.resultGraph
  exact u.entry h L.size L.access x i j hi

def previous (j : N) := meaning N (.prec (.zero (n := 0)) (.proj 0)) (Fin.snoc Fin.elim0 j)
theorem prevNext (j : N) : previous (next j) = j := by
  symm
  apply (relMeaning N _ _ _).mp
  apply (Graph.step _ _ _).mpr
  obtain ⟨u,h⟩ := (Graph.unique (N := N) (.prec (.zero (n := 0)) (.proj 0))
    (Fin.snoc Fin.elim0 j)).exists
  exact ⟨u,h,by rw [Graph.Rel]; rfl⟩

theorem prevGood {f : Fn n} (hf : Good f) : Good (fun M x => previous (f M x) : Fn n) := by
  let s := PRScheme.prec (.zero (n := 0)) (.proj 0)
  have hs : Good (fun M => meaning M s : Fn 1) :=
    ⟨fun x y => (builds s x y).iff fun M _ => relMeaning M s _ _,
      (PRScheme.evalPR s).of_eq fun x => (relMeaning std s _ _).mp (standardRel s x)⟩
  apply Good.comp hs (a := fun i M x => Fin.snoc (α := fun _ => M.carrier) Fin.elim0 (f M x) i)
  intro i
  rw [Subsingleton.elim i (Fin.last 0)]
  simpa only [Fin.snoc_last] using hf

def digitStep : Fn 2 := fun _ x =>
  if x 0 = lit 0 then node 1 [] else node 2 [PARecCodes.get (x 1) (previous (x 0))]
theorem digitBuild : Good digitStep := by
  unfold digitStep node
  simp only [List.foldr_cons,List.foldr_nil]
  exact .cond (.proj _) (.const _) (.pairG (.const _) (.const _))
    (.pairG (.const _) (.pairG (.read (.proj _) (prevGood (.proj _))) (.const _)))

def digits (j : N) := digitStep N ![j,digitBuild.asUpdate.hist Fin.elim0 j]
theorem digitsGood {f : Fn n} (hf : Good f) : Good (fun M x => digits (f M x) : Fn n) := by
  have g : Good (fun M x => digitBuild.asUpdate.hist (N := M) Fin.elim0 (f M x) : Fn n) := by
    have h := Good.comp digitBuild.tableG (a := fun _ => f) (fun _ => hf)
    have e (M : Model) (x : Fin 1 → M) : Fin.init x = (Fin.elim0 : Fin 0 → M) := Subsingleton.elim _ _
    simpa only [PARecCodes.Update.result,e] using h
  exact Good.comp digitBuild (a := ![f,fun M x => digitBuild.asUpdate.hist (N := M)
    Fin.elim0 (f M x)]) (by intro i; fin_cases i <;> simp [hf,g])

theorem digitsZero : digits (N := N) (lit 0) = node 1 [] := by simp [digits,digitStep]
theorem digitsSucc (j : N) : digits (next j) = node 2 [digits j] := by
  have ne : next j ≠ lit 0 := nz j
  unfold digits
  conv => lhs; unfold digitStep
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,ite_eq_right ne,prevNext]
  rw [getHistory _ _ (show R j (next j) from reflD _)]
  change node 2 [digitStep N _] = _
  congr 2



/-- Separate history tables for sort checking, free occurrence and replacement. -/
inductive Mode | sort | test | replace

def children (k : Nat) (p : N) : List N :=
  List.ofFn fun i : Fin k => fst (snd^[i.val] p)
theorem recover (xs : List N) : children xs.length (xs.foldr join (lit 0)) = xs := by
  induction xs with
  | nil => simp [children]
  | cons x xs ih =>
    rw [List.length_cons, List.foldr_cons,children,List.ofFn_succ]
    simp only [Fin.val_zero,iterate_zero_apply,jl,Fin.val_succ,iterate_succ_apply,jr]
    exact congrArg (List.cons x) ih

def combine (b : Mode) (d : Rule) (ys : List N) : N :=
  match b with
  | .sort => ys.foldr (fun y z => if y = lit d.src then z else lit 0) (lit d.dst)
  | .test => ys.foldr (fun y z => if y = lit 1 then lit 1 else z) (lit 0)
  | .replace => node d.tag ys

/-- Reconstruct the entire payload to reject wrong arities and invalid pair codes. -/
def chooseRule (b : Mode) (c : N) (lookup : N → N) : List Rule → N
  | [] => lit 0
  | d :: ds =>
    let xs := children d.arity (snd c)
    if c = node d.tag xs then combine b d (xs.map lookup) else chooseRule b c lookup ds

def leaf (b : Mode) (i r j : N) : N :=
  match b with
  | .sort => lit 1
  | .test => if i = j then lit 1 else lit 0
  | .replace => if i = j then r else varCode j

def quant (b : Mode) (i j a y : N) : N :=
  match b with
  | .sort => if y = lit 2 then lit 2 else lit 0
  | .test => if i = j then lit 0 else y
  | .replace => if i = j then node 8 [j,a] else node 8 [j,y]

def compute (P : List Nat) (b : Mode) (i r c : N) (lookup : N → N) :=
  let j := fst (snd c)
  let a := fst (snd (snd c))
  if c = varCode (snd c) then leaf b i r (snd c)
  else if c = node 8 [j,a] then quant b i j a (lookup a)
  else chooseRule b c lookup (rules P)

def updateFn (P : List Nat) (b : Mode) : Fn 4 := fun _ x =>
  compute P b (x 0) (x 1) (x 2) (PARecCodes.get (x 3))

theorem childGood {p : Fn n} (h : Good p) (k : Nat) :
    Good (fun M x => fst (snd^[k] (p M x)) : Fn n) := by
  apply Good.left
  induction k with
  | zero => exact h
  | succ k ih => simp only [iterate_succ_apply']; exact ih.right

theorem foldGood {f : Fin m → Fn n} (h : ∀ i, Good (f i)) (b : Mode) (d : Rule) :
    Good (fun M x => combine b d (List.ofFn fun i => f i M x) : Fn n) ∧
    Good (fun M x => (List.ofFn fun i => f i M x).foldr join (lit 0) : Fn n) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero,List.foldr_nil]
    constructor
    · cases b <;> simp only [combine,node,List.foldr_nil]
      · exact .const _
      · exact .const _
      · exact .pairG (.const _) (.const _)
    · exact .const _
  | succ m ih =>
    obtain ⟨u,w⟩ := ih (f := fun i => f i.succ) (fun i => h i.succ)
    simp only [List.ofFn_succ,List.foldr_cons]
    refine ⟨?_,(h 0).pairG w⟩
    cases b <;> simp only [combine,node,List.foldr_cons] at u ⊢
    · exact .cond (h 0) (.const _) u (.const _)
    · exact .cond (h 0) (.const _) (.const _) u
    · exact .pairG (.const _) ((h 0).pairG w)

theorem chooseGood {c t : Fn n} (hc : Good c) (ht : Good t) (b : Mode) (ds : List Rule) :
    Good (fun M x => chooseRule b (c M x) (PARecCodes.get (t M x)) ds : Fn n) := by
  induction ds with
  | nil => simp only [chooseRule]; exact .const _
  | cons d ds ih =>
    simp only [chooseRule,children,List.map_ofFn]
    let f : Fin d.arity → Fn n := fun i M x => fst (snd^[i.val] (snd (c M x)))
    have h (i) : Good (f i) := childGood hc.right _
    exact hc.cond ((Good.const d.tag).pairG (foldGood h b d).2)
      (foldGood (f := fun i M x => PARecCodes.get (t M x) (f i M x))
        (fun i => ht.read (h i)) b d).1 ih

theorem updateGood (P : List Nat) (b : Mode) : Good (updateFn P b) := by
  unfold updateFn compute varCode node
  simp only [List.foldr_cons,List.foldr_nil]
  refine Good.cond (.proj _) (.pairG (.const _) (.right (.proj _))) ?_
    (.cond (.proj _) (.pairG (.const _) (.pairG (.left (.right (.proj _)))
      (.pairG (.left (.right (.right (.proj _)))) (.const _)))) ?_
        (chooseGood (.proj _) (.proj _) b _))
  · cases b <;> simp only [leaf,varCode]
    · exact .const _
    · exact .cond (.proj _) (.right (.proj _)) (.const _) (.const _)
    · exact .cond (.proj _) (.right (.proj _)) (.proj _) (.pairG (.const _) (.right (.proj _)))
  · cases b <;> simp only [quant,node,List.foldr_cons,List.foldr_nil]
    all_goals repeat' first | apply Good.cond | apply Good.pairG | apply Good.read | apply Good.left | apply Good.right | apply Good.const | apply Good.proj


variable (P : List Nat)
def evalTree (b : Mode) (i r c : N) := compute P b i r c
  (PARecCodes.get ((updateGood P b).asUpdate.hist ![i,r] c))

theorem calcGood (b : Mode) {i r c : Fn n} (hi : Good i) (hr : Good r) (hc : Good c) :
    Good (fun M x => evalTree P b (i M x) (r M x) (c M x) : Fn n) := by
  let t : Fn n := fun M x => (updateGood P b).asUpdate.hist ![i M x,r M x] (c M x)
  have ht : Good t := by
    have h := Good.comp (updateGood P b).tableG (a := ![i,r,c])
      (by intro j; fin_cases j <;> simp [hi,hr,hc])
    have e (M : Model) (x : Fin n → M) :
        Fin.init (α := fun _ => M.carrier) (fun j => ![i,r,c] j M x) = ![i M x,r M x] := by
      funext j; fin_cases j <;> rfl
    simpa only [PARecCodes.Update.result,e,show Fin.last 2 = (2 : Fin 3) from rfl,Matrix.cons_val, t] using h
  exact Good.comp (updateGood P b) (a := ![i,r,c,t])
    (by intro j; fin_cases j <;> simp [hi,hr,hc,ht])

theorem calcEntry (b : Mode) (i r c a : N) (ha : R a c) :
    PARecCodes.get ((updateGood P b).asUpdate.hist ![i,r] c) a = evalTree P b i r a := by
  rw [getHistory _ _ ha]
  rfl

theorem smaller (t : Nat) (xs : List N) (x : N) (h : x ∈ xs) : R x (node t xs) := by
  have k : R x (xs.foldr join (lit 0)) := by
    induction xs with
    | nil => simp at h
    | cons a xs ih =>
      rw [List.foldr_cons,joinEq]
      rcases List.mem_cons.mp h with rfl|h
      · exact (pairBounds _ _).1
      · exact shift (ih h) (weakR (pairBounds _ _).2)
  rw [node,joinEq]
  exact shift k (weakR (pairBounds _ _).2)

@[simp] theorem tag (t : Nat) (xs : List N) : fst (node t xs) = lit t := by simp [node]
theorem diff {t u : Nat} {xs ys : List N} (h : t ≠ u) : node t xs ≠ node u ys := by
  intro e
  apply h
  apply litInj (N := N)
  simpa using congrArg (fst (N := N)) e

theorem ruleFacts (d : Rule) (h : d ∈ rules P) :
    d.tag ≠ 0 ∧ d.tag ≠ 8 ∧ (d.src = 1 ∨ d.src = 2) ∧ (d.dst = 1 ∨ d.dst = 2) := by
  simp [rules] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨i,rfl⟩ <;> simp; omega

theorem tagUnique {d e : Rule} (h : d ∈ rules P) (k : e ∈ rules P) (he : d.tag = e.tag) : d = e := by
  simp [rules] at h k
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨i,rfl⟩ <;>
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,rfl⟩ <;> try (simp at he ⊢; try omega)
  have eq : i = j := Fin.ext he
  simp [eq]

theorem chosen (b : Mode) (l : N → N) {d : Rule} (xs : List N) (hx : xs.length = d.arity)
    (ds : List Rule) (sub : ds ⊆ rules P) (h : d ∈ ds) :
    chooseRule b (node d.tag xs) l ds = combine b d (xs.map l) := by
  induction ds with
  | nil => simp at h
  | cons e es ih =>
    rw [chooseRule]
    by_cases he : d.tag = e.tag
    · obtain rfl := tagUnique P (sub h) (sub (by simp)) he
      have er : children d.arity (snd (node d.tag xs)) = xs := by
        rw [← hx,node,jr,recover]
      simp only [er,ite_true]
    · rw [ite_eq_right (diff he)]
      exact ih (fun _ ha => sub (List.mem_cons_of_mem _ ha))
        ((List.mem_cons.mp h).resolve_left (fun eq => he (eq ▸ rfl)))

theorem calcVar (b : Mode) (i r j : N) : evalTree P b i r (varCode j) = leaf b i r j := by
  simp [evalTree,compute,varCode]

theorem calcAll (b : Mode) (i r j a : N) :
    evalTree P b i r (node 8 [j,a]) = quant b i j a (evalTree P b i r a) := by
  have h : node 8 [j,a] ≠ varCode (snd (node 8 [j,a])) := by
    intro e; have k := congrArg (fst (N := N)) e
    simp only [tag,varCode,jl] at k
    exact absurd (litInj k) (by decide)
  unfold evalTree
  rw [compute,ite_eq_right h]
  have e := calcEntry P b i r (node 8 [j,a]) a (smaller _ _ _ (by simp))
  unfold evalTree at e
  simp only [node,List.foldr_cons,jr,jl,ite_true] at e ⊢
  rw [e]

theorem calcNode (b : Mode) (i r : N) {d : Rule} (hd : d ∈ rules P)
    (xs : List N) (hx : xs.length = d.arity) :
    evalTree P b i r (node d.tag xs) = combine b d (xs.map (evalTree P b i r)) := by
  have h : node d.tag xs ≠ varCode (snd (node d.tag xs)) := by
    intro e; have k := congrArg (fst (N := N)) e
    simp only [tag,varCode,jl] at k
    exact (ruleFacts P d hd).1 (litInj k)
  conv => lhs; unfold evalTree; rw [compute,ite_eq_right h,ite_eq_right (diff (ruleFacts P d hd).2.1)]
  rw [chosen P _ _ xs hx _ (by exact fun _ a => a) hd]
  exact congrArg _ (List.map_congr_left fun x h => calcEntry P b i r _ x (smaller _ _ x h))




def sortOf (c : N) := evalTree P .sort (lit 0) (lit 0) c
def Hit (i c : N) := evalTree P .test i (lit 0) c = lit 1
def raw (i r c : N) := evalTree P .replace i r c

@[simp] theorem litEq {k j : Nat} : lit (M := N) k = lit j ↔ k = j := litInj.eq_iff

@[simp] theorem sortVar (j : N) : sortOf P (varCode j) = lit 1 := calcVar P .sort _ _ _
@[simp] theorem hitVar (i j : N) : Hit P i (varCode j) ↔ i = j := by
  simp [Hit,calcVar,leaf]
theorem rawVar (i r j : N) : raw P i r (varCode j) = if i = j then r else varCode j :=
  calcVar P .replace _ _ _
theorem sortAll (j a : N) : sortOf P (node 8 [j,a]) =
    if sortOf P a = lit 2 then lit 2 else lit 0 := calcAll P .sort _ _ _ _
@[simp] theorem hitAll (i j a : N) : Hit P i (node 8 [j,a]) ↔ i ≠ j ∧ Hit P i a := by
  simp only [Hit,calcAll,quant]
  by_cases h : i = j <;> simp [h]
theorem rawAll (i r j a : N) : raw P i r (node 8 [j,a]) =
    if i = j then node 8 [j,a] else node 8 [j,raw P i r a] := calcAll P .replace _ _ _ _

section
variable {P} {d : Rule} (hd : d ∈ rules P) {xs : List N} (hx : xs.length = d.arity)
include hd hx
theorem sortNode : sortOf P (node d.tag xs) =
    if ∀ x ∈ xs, sortOf P x = lit d.src then lit d.dst else lit 0 := by
  unfold sortOf
  rw [calcNode P _ _ _ hd xs hx,combine]
  clear hx
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.foldr_cons,ih]
    by_cases h : sortOf P x = lit d.src <;> unfold sortOf at h <;> simp [h]

theorem hitNode (i : N) : Hit P i (node d.tag xs) ↔ ∃ x ∈ xs, Hit P i x := by
  unfold Hit
  rw [calcNode P _ _ _ hd xs hx,combine]
  clear hx
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.foldr_cons]
    by_cases h : Hit P i x <;> unfold Hit at h <;> simp [h,ih]

theorem rawNode (i r : N) : raw P i r (node d.tag xs) =
    node d.tag (xs.map (raw P i r)) := calcNode P .replace i r hd xs hx
end

theorem shapeCases {c : N} (valid : sortOf P c ≠ lit 0) {B : N → Prop}
    (vcase : ∀ j, B (varCode j))
    (qcase : ∀ j a, sortOf P a = lit 2 → B (node 8 [j,a]))
    (ncase : ∀ d ∈ rules P, ∀ xs : List N, xs.length = d.arity →
      (∀ x ∈ xs, sortOf P x = lit d.src) → B (node d.tag xs)) : B c := by
  by_cases h : c = varCode (snd c)
  · rw [h]; exact vcase _
  let j := fst (snd c)
  let a := fst (snd (snd c))
  by_cases e : c = node 8 [j,a]
  · rw [e] at valid ⊢
    apply qcase
    by_contra k
    exact valid ((sortAll P _ _).trans (ite_eq_right k))
  have ex (ds : List Rule) (l : N → N) (hne : chooseRule .sort c l ds ≠ lit 0) :
      ∃ d ∈ ds, ∃ xs : List N, xs.length = d.arity ∧ c = node d.tag xs := by
    induction ds with
    | nil => exact (hne rfl).elim
    | cons d ds ih =>
      rw [chooseRule] at hne
      split at hne
      · rename_i hh; exact ⟨d,by simp,_,by simp [children],hh⟩
      obtain ⟨d',k,t⟩ := ih hne
      exact ⟨d',List.mem_cons_of_mem _ k,t⟩
  have hh := valid
  rw [sortOf,evalTree,compute,ite_eq_right h,ite_eq_right e] at hh
  obtain ⟨d,hd,xs,hx,he⟩ := ex _ _ hh
  rw [he] at valid ⊢
  apply ncase d hd xs hx
  by_contra k
  exact valid ((sortNode hd hx).trans (ite_eq_right k))


abbrev Test (n : Nat) := (M : Model) → (Fin n → M) → Prop
def Defined (p : Test n) := ∃ a : F, ∀ (M : Model) (ρ : Nat → M),
  sat ρ a ↔ p M (fun i => ρ i.val)

namespace Defined
variable {p q : Test n}
theorem eq {f g : Fn n} (hf : Good f) (hg : Good g) :
    Defined (fun M x => f M x = g M x : Test n) := by
  obtain ⟨a,_,e⟩ := (hf.cond hg (.const 0) (.const 1)).build (fun i => v i.val) zero
  refine ⟨a,fun M ρ => ?_⟩
  simp only [e,ez]
  change lit (M := M) 0 = (if f M (fun i => ρ i.val) = g M (fun i => ρ i.val) then lit 0 else lit 1) ↔ _
  by_cases h : f M (fun i => ρ i.val) = g M (fun i => ρ i.val) <;> simp [h]
theorem neg (hp : Defined p) : Defined (fun M x => ¬p M x : Test n) := by
  obtain ⟨a,h⟩ := hp
  exact ⟨a.neg,fun M ρ => by rw [negn,h]⟩
theorem imp (hp : Defined p) (hq : Defined q) :
    Defined (fun M x => p M x → q M x : Test n) := by
  obtain ⟨a,h⟩ := hp
  obtain ⟨b,k⟩ := hq
  exact ⟨a.imp b,fun M ρ => by rw [impn,h,k]⟩
theorem and (hp : Defined p) (hq : Defined q) :
    Defined (fun M x => p M x ∧ q M x : Test n) := by
  obtain ⟨a,h⟩ := hp
  obtain ⟨b,k⟩ := hq
  exact ⟨a.conj b,fun M ρ => by rw [conjn,h,k]⟩
theorem iff (hp : Defined p) (hq : Defined q) :
    Defined (fun M x => p M x ↔ q M x : Test n) := by
  obtain ⟨a,h⟩ := (hp.imp hq).and (hq.imp hp)
  exact ⟨a,fun M ρ => (h M ρ).trans iff_iff_implies_and_implies.symm⟩

theorem strong (hp : Defined p) (ρ : Nat → N) (B : N → Prop)
    (e : ∀ m, p N (fun i => update ρ 0 m i.val) ↔ B m)
    (step : ∀ c, (∀ a, R a c → B a) → B c) : ∀ c, B c := by
  obtain ⟨a,h⟩ := hp.neg
  obtain ⟨y,hy⟩ := fresh (insert 0 a.fv)
  simp at hy
  intro c
  by_contra k
  obtain ⟨m,hm,l⟩ := minimumWitness a 0 y hy.2 (Ne.symm hy.1) ρ (fun c => ¬ B c)
    (fun m => (h N _).trans (not_congr (e m))) c k
  exact hm (step m fun t ht => not_not.mp (l t ht))

theorem kind {c : Fn n} (hc : Good c) :
    Good (fun M x => sortOf P (c M x) : Fn n) :=
  calcGood P .sort (.const 0) (.const 0) hc
theorem hit {i c : Fn n} (hi : Good i) (hc : Good c) :
    Defined (fun M x => Hit P (i M x) (c M x) : Test n) :=
  eq (calcGood P .test hi (.const 0) hc) (.const 1)
theorem sub {i r c : Fn n} (hi : Good i) (hr : Good r) (hc : Good c) :
    Good (fun M x => raw P (i M x) (r M x) (c M x) : Fn n) :=
  calcGood P .replace hi hr hc
end Defined

def ClosedCode (r : N) := sortOf P r = lit 1 ∧ ∀ i, ¬Hit P i r
theorem nonzero {k : Nat} (hk : k = 1 ∨ k = 2) {c : N} (h : sortOf P c = lit k) :
    sortOf P c ≠ lit 0 := by rcases hk with rfl|rfl <;> simp [h]
theorem childNZ {d : Rule} (hd : d ∈ rules P) {a : N} (h : sortOf P a = lit d.src) :
    sortOf P a ≠ lit 0 := nonzero P (ruleFacts P d hd).2.2.1 h

/-- Least counterexample induction for a definable property of well-formed codes. -/
theorem treeInd (B : N → Prop) {p : Test n} (hp : Defined p) (ρ : Nat → N)
    (e : ∀ m, p N (fun i => update ρ 0 m i.val) ↔ (sortOf P m ≠ lit 0 → B m))
    (vcase : ∀ j, B (varCode j))
    (qcase : ∀ j a, sortOf P a = lit 2 → B a → B (node 8 [j,a]))
    (ncase : ∀ d ∈ rules P, ∀ xs : List N, xs.length = d.arity →
      (∀ x ∈ xs, sortOf P x = lit d.src) → (∀ x ∈ xs, B x) → B (node d.tag xs)) :
    ∀ c, sortOf P c ≠ lit 0 → B c := by
  apply hp.strong ρ _ e
  intro c ih h
  revert ih
  refine shapeCases P (B := fun c => (∀ a, R a c → sortOf P a ≠ lit 0 → B a) → B c)
    h (fun j _ => vcase j) ?_ ?_
  · exact fun j a ha k => qcase j a ha (k a (smaller _ _ _ (by simp)) (nonzero P (.inr rfl) ha))
  exact fun d hd xs hx hs k => ncase d hd xs hx hs fun x h' =>
    k x (smaller _ _ _ h') (childNZ P hd (hs x h'))

theorem absent (i r : N) : ∀ c : N, sortOf P c ≠ lit 0 → ¬Hit P i c → raw P i r c = c := by
  have hp : Defined (fun M x => sortOf P (x 0) ≠ lit 0 →
      ¬Hit P (x 1) (x 0) → raw P (x 1) (x 2) (x 0) = x 0 : Test 3) :=
    .imp (.neg (.eq (Defined.kind P (.proj _)) (.const _)))
      (.imp (.neg (.hit P (.proj _) (.proj _))) (.eq (Defined.sub P (.proj _) (.proj _) (.proj _)) (.proj _)))
  refine treeInd P (fun c => ¬Hit P i c → raw P i r c = c) hp
    (fun j => if j = 1 then i else r) (by intro m; rfl) ?_ ?_ ?_
  · intro j h; rw [rawVar,ite_eq_right (mt (hitVar P _ _).mpr h)]
  · intro j a _ ih h
    rw [rawAll]
    split
    · rfl
    · rename_i k
      rw [ih (fun u => h ((hitAll P _ _ _).mpr ⟨k,u⟩))]
  intro d hd xs hx _ ih h
  rw [rawNode hd hx]
  congr 1
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  exact fun x h' => ih x h' fun k => h ((hitNode hd hx i).mpr ⟨_,h',k⟩)



theorem preserve (i j r : N) (hr : ClosedCode P r) :
    ∀ c : N, sortOf P c ≠ lit 0 →
    sortOf P (raw P i r c) = sortOf P c ∧ (Hit P j (raw P i r c) ↔ j ≠ i ∧ Hit P j c) := by
  have hp : Defined (fun M x => sortOf P (x 0) ≠ lit 0 →
      sortOf P (raw P (x 1) (x 2) (x 0)) = sortOf P (x 0) ∧
      (Hit P (x 3) (raw P (x 1) (x 2) (x 0)) ↔ x 3 ≠ x 1 ∧ Hit P (x 3) (x 0)) : Test 4) := by
    exact .imp (.neg (.eq (Defined.kind P (.proj _)) (.const _)))
      (.and (.eq (Defined.kind P (Defined.sub P (.proj _) (.proj _) (.proj _))) (Defined.kind P (.proj _)))
        (.iff (.hit P (.proj _) (Defined.sub P (.proj _) (.proj _) (.proj _)))
          (.and (.neg (.eq (.proj _) (.proj _))) (.hit P (.proj _) (.proj _)))))
  refine treeInd P (fun c => sortOf P (raw P i r c) = sortOf P c ∧
    (Hit P j (raw P i r c) ↔ j ≠ i ∧ Hit P j c)) hp
    (fun k => if k = 1 then i else if k = 2 then r else j) (by intro m; rfl) ?_ ?_ ?_
  · intro k
    rw [rawVar]
    by_cases e : i = k
    · subst k; simp [hr.1,hr.2 j]
    simp [e]; grind
  · intro k a _ ih
    rw [rawAll]
    by_cases e : i = k
    · subst k; simp
    simp [e,sortAll,ih.1,ih.2,and_left_comm]
  intro d hd xs hx hs ih
  have hm : (xs.map (raw P i r)).length = d.arity := by simpa using hx
  have h' : ∀ x ∈ xs.map (raw P i r), sortOf P x = lit d.src := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact (ih y hy).1.trans (hs y hy)
  rw [rawNode hd hx,sortNode hd hm,sortNode hd hx,ite_eq_left hs,ite_eq_left h',
    hitNode hd hm,hitNode hd hx]
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ne,k⟩ := (ih y hy).2.mp h
    exact ⟨ne,y,hy,k⟩
  · rintro ⟨ne,x,hx,h⟩
    exact ⟨_,List.mem_map_of_mem hx,(ih x hx).2.mpr ⟨ne,h⟩⟩

theorem commute (i j r s : N) (ne : i ≠ j) (hr : ClosedCode P r) (hs : ClosedCode P s) :
    ∀ c : N, sortOf P c ≠ lit 0 →
    raw P j s (raw P i r c) = raw P i r (raw P j s c) := by
  have hp : Defined (fun M x => sortOf P (x 0) ≠ lit 0 →
      raw P (x 3) (x 4) (raw P (x 1) (x 2) (x 0)) =
      raw P (x 1) (x 2) (raw P (x 3) (x 4) (x 0)) : Test 5) := by
    exact .imp (.neg (.eq (Defined.kind P (.proj _)) (.const _)))
      (.eq (Defined.sub P (.proj _) (.proj _) (Defined.sub P (.proj _) (.proj _) (.proj _)))
           (Defined.sub P (.proj _) (.proj _) (Defined.sub P (.proj _) (.proj _) (.proj _))))
  refine treeInd P (fun c => raw P j s (raw P i r c) = raw P i r (raw P j s c)) hp
    (fun k => if k = 1 then i else if k = 2 then r else if k = 3 then j else s)
    (by intro m; rfl) ?_ ?_ ?_
  · intro k
    have a := absent P j s r (nonzero P (.inl rfl) hr.1) (hr.2 j)
    have b := absent P i r s (nonzero P (.inl rfl) hs.1) (hs.2 i)
    by_cases e : i = k
    · subst k; simp [rawVar,Ne.symm ne,a]
    by_cases f : j = k
    · subst k; simp [rawVar,ne,b]
    simp [rawVar,e,f]
  · intro k a _ ih
    by_cases e : i = k <;> by_cases f : j = k <;> simp [rawAll,e,f,ih]
  intro d hd xs hx _ ih
  rw [rawNode hd hx,rawNode hd hx,rawNode hd (show (xs.map (raw P i r)).length = d.arity by simpa using hx),
    rawNode hd (show (xs.map (raw P j s)).length = d.arity by simpa using hx),List.map_map,List.map_map]
  exact congrArg _ (List.map_congr_left ih)

theorem digitClosed (j : N) : ∀ k : N, sortOf P (digits k) = lit 1 ∧ ¬Hit P j (digits k) := by
  have hp : Defined (fun M x => sortOf P (digits (x 0)) = lit 1 ∧ ¬Hit P (x 1) (digits (x 0)) : Test 2) :=
    .and (.eq (Defined.kind P (digitsGood (.proj _))) (.const _))
      (.neg (.hit P (.proj _) (digitsGood (.proj _))))
  obtain ⟨a,ha⟩ := hp
  refine ind a 0 (fun _ => j) _ (fun k => ha N _) ?_ ?_
  · have h : (⟨1,0,1,1⟩ : Rule) ∈ rules P := by simp [rules]
    change sortOf P (digits (lit 0 : N)) = lit 1 ∧ ¬Hit P j (digits (lit 0))
    rw [digitsZero,sortNode h (xs := []) rfl,hitNode h (xs := []) rfl]
    simp
  · intro k ih
    have h : (⟨2,1,1,1⟩ : Rule) ∈ rules P := by simp [rules]
    change sortOf P (digits (next k)) = lit 1 ∧ ¬Hit P j (digits (next k))
    rw [digitsSucc,sortNode h (xs := [digits k]) rfl,hitNode h (xs := [digits k]) rfl]
    simp [ih.1,ih.2]


/-- Return zero on malformed trees. The replacement argument is used on its
intended domain of closed term codes, for which binders need no renaming. -/
def guarded (i r c : N) := if sortOf P c = lit 0 then lit 0 else raw P i r c
def occursAt (i c : N) := sortOf P c ≠ lit 0 ∧ Hit P i c
def operations (N : Model) : Ops N := ⟨sortOf P,occursAt P,guarded P,digits⟩

theorem guardEq {c : N} (hc : sortOf P c ≠ lit 0) (i r : N) :
    guarded P i r c = raw P i r c := ite_eq_right hc
theorem occursEq {c : N} (hc : sortOf P c ≠ lit 0) (i : N) :
    occursAt P i c ↔ Hit P i c := and_iff_right hc
theorem closedEq (r : N) : (operations P N).closed r ↔ ClosedCode P r := by
  change (sortOf P r = lit 1 ∧ ∀ i, ¬occursAt P i r) ↔ _
  unfold ClosedCode
  exact and_congr_right fun h => forall_congr' fun i => not_congr (occursEq P (nonzero P (.inl rfl) h) i)
theorem wfNZ (c : N) (h : (operations P N).kind c = lit 1 ∨ (operations P N).kind c = lit 2) :
    sortOf P c ≠ lit 0 := h.elim (nonzero P (.inl rfl)) (nonzero P (.inr rfl))

theorem modelLaws (N : Model) : Laws P (operations P N) := by
  constructor
  · intro i r j
    simp [operations,occursAt,guarded,rawVar]
  · intro d hd xs hx hs i r
    change ∀ x ∈ xs, sortOf P x = lit d.src at hs
    have e := (sortNode hd hx).trans (ite_eq_left hs)
    have nz' := nonzero P (ruleFacts P d hd).2.2.2 e
    refine ⟨e,?_,?_⟩
    · simp only [operations,occursEq P nz' i,hitNode hd hx]
      exact exists_congr fun x => and_congr_right fun h => (occursEq P (childNZ P hd (hs x h)) i).symm
    simp only [operations,guardEq P nz',rawNode hd hx]
    exact congrArg _ (List.map_congr_left fun x h => (guardEq P (childNZ P hd (hs x h)) i r).symm)
  · intro j a ha i r
    change sortOf P a = lit 2 at ha
    simp [operations,guarded,occursAt,sortAll,ha,rawAll]
  · exact digitsZero
  · exact digitsSucc
  · intro k
    exact (closedEq P _).mpr ⟨(digitClosed P k k).1,fun j => (digitClosed P j k).2⟩
  · intro i r c hr hc
    have nz' := wfNZ P c hc
    have h := fun j => preserve P i j r ((closedEq P _).mp hr) c nz'
    simp only [operations,guardEq P nz',occursAt,(h i).1,nz',ne_eq,not_false_eq_true,true_and]
    exact fun j => (h j).2
  · intro i j r s c ne hr hs hc
    have nz' := wfNZ P c hc
    have u := (closedEq P _).mp hr
    have w := (closedEq P _).mp hs
    have a : sortOf P (raw P i r c) ≠ lit 0 := (preserve P i i r u c nz').1 ▸ nz'
    have b : sortOf P (raw P j s c) ≠ lit 0 := (preserve P j j s w c nz').1 ▸ nz'
    simp only [operations,guardEq P nz',guardEq P a,guardEq P b]
    exact commute P i j r s ne u w c nz'
  · intro a xs i k
    simp [Ops.instances,List.foldl_append,Ops.U,operations,digitsSucc]


local instance : (lang []).Structure Nat := standard
@[simp] theorem litNat (i : Nat) : lit (M := naturals) i = i := litStd i
section NatCodes

def K : Nat → Nat := sortOf (N := naturals) P
def H : Nat → Nat → Prop := Hit (N := naturals) P
def W : Nat → Nat → Nat → Nat := raw (N := naturals) P
def nd (t : Nat) (xs : List Nat) := Pack.pack t (Pack.payload xs)

theorem joinStd (x y : Nat) : join (M := naturals) x y = Pack.pack x y :=
  (joinEq (N := naturals) x y).trans (Update.packStd x y)
theorem nodeStd (t : Nat) (xs : List Nat) : node (M := naturals) t xs = nd t xs := by
  unfold node nd Pack.payload
  rw [joinStd,litNat,litNat,show join (M := naturals) = Pack.pack by funext a b; exact joinStd a b]
theorem varStd (j : Nat) : varCode (M := naturals) j = Pack.pack 0 j := by
  rw [varCode,joinStd,litNat]

section
variable {P} {d : Rule} (hd : d ∈ rules P) {xs : List Nat} (hx : xs.length = d.arity)
include hd hx
theorem kn (e : ∀ x ∈ xs, K P x = d.src) : K P (nd d.tag xs) = d.dst := by
  unfold K at *
  rw [← nodeStd,sortNode hd hx,litNat,litNat,ite_eq_left e]
theorem hn (j : Nat) : H P j (nd d.tag xs) ↔ ∃ x ∈ xs, H P j x := by
  unfold H; rw [← nodeStd,hitNode (N := naturals) hd hx]
theorem wn (i r : Nat) : W P i r (nd d.tag xs) = nd d.tag (xs.map (W P i r)) := by
  unfold W; rw [← nodeStd,← nodeStd,rawNode (N := naturals) hd hx]
end

theorem digitStd (k : Nat) : digits (N := naturals) k = term (numeral (P := P) k) := by
  induction k with
  | zero =>
    have h := digitsZero (N := naturals)
    rw [litNat,nodeStd] at h
    exact h
  | succ k ih =>
    have h := digitsSucc (N := naturals) k
    rw [nodeStd,ih] at h
    exact h

theorem termStd (i : Nat) (r t : Tm P) : K P (term t) = 1 ∧
    (H P i (term t) ↔ i ∈ t.varFinset) ∧ W P i (term r) (term t) =
      term (t.subst (FOL.single i r)) := by
  induction t with
  | var j =>
    rw [term,← varStd]
    unfold K H W
    rw [sortVar,hitVar,rawVar,litNat,varStd]
    by_cases h : j = i
    · subst j; simp [FOL.single]
    simp [FOL.single,h,Ne.symm h,term]
  | @func n f ts ih =>
    let d : Rule := ⟨opTag f,n,1,1⟩
    have hd : d ∈ rules P := by cases f <;> simp [rules,d,opTag]
    let xs := List.ofFn fun j => term (ts j)
    have hx : xs.length = d.arity := by simp [xs,d]
    change K P (nd d.tag xs) = 1 ∧ (H P i (nd d.tag xs) ↔ _) ∧ W P i (term r) (nd d.tag xs) = _
    refine ⟨kn hd hx ?_,?_,?_⟩
    · simp [xs,List.mem_ofFn,d,fun j => (ih j).1]
    · rw [hn hd hx]
      simp [xs,List.mem_ofFn,fun j => (ih j).2.1]
    · rw [wn hd hx]
      simp [nd,xs,d,List.map_ofFn,Function.comp_def,fun j => (ih j).2.2,term]

theorem formStd (i : Nat) (r : Tm P) (a : Fm P) : K P (form a) = 2 ∧
    (H P i (form a) ↔ i ∈ a.fv) ∧ W P i (term r) (form a) = form (SyntaxCodes.replace i r a) := by
  have t := termStd P i r
  induction a with
  | @atom n f ts =>
    let d : Rule := ⟨9+f.val.val,n,1,2⟩
    have hd : d ∈ rules P := by
      apply List.mem_append_right
      apply List.mem_ofFn.mpr
      exact ⟨f.val,by simp [d]; exact f.property⟩
    let xs := List.ofFn fun j => term (ts j)
    have hx : xs.length = d.arity := by simp [xs,d]
    change K P (nd d.tag xs) = 2 ∧ (H P i (nd d.tag xs) ↔ _) ∧ W P i (term r) (nd d.tag xs) = _
    refine ⟨kn hd hx ?_,?_,?_⟩
    · simp [xs,List.mem_ofFn,d,fun j => (t (ts j)).1]
    · rw [hn hd hx]
      simp [xs,List.mem_ofFn,fun j => (t (ts j)).2.1,Formula.fv,Formula.toFOL,FOL.Formula.fv]
    · rw [wn hd hx]
      simp [nd,xs,d,List.map_ofFn,Function.comp_def,fun j => (t (ts j)).2.2,form,SyntaxCodes.replace]
  | equal a b =>
    have h : (⟨5,2,1,2⟩ : Rule) ∈ rules P := by simp [rules]
    have x : [term a,term b].length = 2 := rfl
    change K P (nd 5 [term a,term b]) = 2 ∧ (H P i (nd 5 [term a,term b]) ↔ _) ∧
      W P i (term r) (nd 5 [term a,term b]) = _
    refine ⟨kn h x (by simp [(t a).1,(t b).1]),?_,?_⟩
    · rw [hn h x]; simp [(t a).2.1,(t b).2.1,Formula.fv,Formula.toFOL,FOL.Formula.fv]
    · rw [wn h x]; simp [nd,(t a).2.2,(t b).2.2,form,SyntaxCodes.replace]
  | neg a ih =>
    have h : (⟨6,1,2,2⟩ : Rule) ∈ rules P := by simp [rules]
    have x : [form a].length = 1 := rfl
    change K P (nd 6 [form a]) = 2 ∧ (H P i (nd 6 [form a]) ↔ _) ∧ W P i (term r) (nd 6 [form a]) = _
    refine ⟨kn h x (by simp [ih.1]),?_,?_⟩
    · rw [hn h x]; simp [ih.2.1,Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv]
    · rw [wn h x]; simp [nd,ih.2.2,form,SyntaxCodes.replace]
  | imp a b ih jh =>
    have h : (⟨7,2,2,2⟩ : Rule) ∈ rules P := by simp [rules]
    have x : [form a,form b].length = 2 := rfl
    change K P (nd 7 [form a,form b]) = 2 ∧ (H P i (nd 7 [form a,form b]) ↔ _) ∧
      W P i (term r) (nd 7 [form a,form b]) = _
    refine ⟨kn h x (by simp [ih.1,jh.1]),?_,?_⟩
    · rw [hn h x]; simp [ih.2.1,jh.2.1,Formula.fv,Formula.toFOL,FOL.Formula.fv]
    · rw [wn h x]; simp [nd,ih.2.2,jh.2.2,form,SyntaxCodes.replace]
  | all j a ih =>
    have e : form (.all j a) = node (M := naturals) 8 [j,form a] := (nodeStd _ _).symm
    rw [e]
    unfold K H W at *
    rw [sortAll,hitAll,rawAll,litNat,litNat,nodeStd,nodeStd]
    by_cases h : i = j <;> simp [h,ih.1,ih.2.1,ih.2.2,nd,Formula.fv,Formula.toFOL,
      FOL.Formula.fv,SyntaxCodes.replace,form,eq_comm]


def HasSort (s c : Nat) := (s = 1 ∧ ∃ t : Tm P, term t = c) ∨ (s = 2 ∧ ∃ a : Fm P, form a = c)

theorem reconstruct (d : Rule) (hd : d ∈ rules P) (xs : List Nat)
    (hx : xs.length = d.arity) (hs : ∀ x ∈ xs, HasSort P d.src x) :
    HasSort P d.dst (nd d.tag xs) := by
  have tm (h : d.src = 1) : ∃ ts : Fin d.arity → Tm P, (List.ofFn fun i => term (ts i)) = xs := by
    have ht (i : Fin d.arity) : ∃ t : Tm P, term t = xs[i.val]'(by omega) := by
      simpa [HasSort,h] using hs _ (List.getElem_mem (l := xs) (n := i.val) (by omega))
    choose ts he using ht
    refine ⟨ts,List.ext_getElem (by simp [hx]) ?_⟩
    intro i hi hj
    rw [List.getElem_ofFn,he]
  have fm (h : d.src = 2) : ∃ ts : Fin d.arity → Fm P, (List.ofFn fun i => form (ts i)) = xs := by
    have ht (i : Fin d.arity) : ∃ t : Fm P, form t = xs[i.val]'(by omega) := by
      simpa [HasSort,h] using hs _ (List.getElem_mem (l := xs) (n := i.val) (by omega))
    choose ts he using ht
    refine ⟨ts,List.ext_getElem (by simp [hx]) ?_⟩
    intro i hi hj
    rw [List.getElem_ofFn,he]
  simp [rules] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,rfl⟩
  · obtain ⟨ts,rfl⟩ := tm rfl
    exact .inl ⟨rfl,.func Op.zero ts,rfl⟩
  · obtain ⟨ts,rfl⟩ := tm rfl
    exact .inl ⟨rfl,.func Op.succ ts,rfl⟩
  · obtain ⟨ts,rfl⟩ := tm rfl
    exact .inl ⟨rfl,.func Op.add ts,rfl⟩
  · obtain ⟨ts,rfl⟩ := tm rfl
    exact .inl ⟨rfl,.func Op.mul ts,rfl⟩
  · obtain ⟨ts,rfl⟩ := tm rfl
    exact .inr ⟨rfl,.equal (ts 0) (ts 1),rfl⟩
  · obtain ⟨ts,rfl⟩ := fm rfl
    exact .inr ⟨rfl,.neg (ts 0),rfl⟩
  · obtain ⟨ts,rfl⟩ := fm rfl
    exact .inr ⟨rfl,.imp (ts 0) (ts 1),rfl⟩
  · obtain ⟨ts,rfl⟩ := tm rfl
    exact .inr ⟨rfl,.atom (n := P.get j) ⟨j,rfl⟩ ts,rfl⟩


/-- Reflection of successful sort checks into the external syntax. -/
theorem reverseKind : ∀ c : Nat, K P c ≠ 0 → HasSort P (K P c) c := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro h
    have hn : sortOf P (N := naturals) c ≠ lit 0 := h
    revert ih
    apply shapeCases P (N := naturals) (B := fun c =>
      (∀ x : Nat, x < c → K P x ≠ 0 → HasSort P (K P x) x) → HasSort P (K P c) c) hn
    · intro j _
      unfold K
      rw [sortVar,litNat,varStd]
      exact .inl ⟨rfl,.var j,rfl⟩
    · intro j a ha ih
      have e := ih a ((strictStd _ _).mp (smaller (N := naturals) 8 [j,a] a (by simp)))
        (nonzero P (.inr rfl) ha)
      have ka : K P a = 2 := ha
      rw [ka] at e
      obtain ⟨u,hu⟩ : ∃ u : Fm P, form u = a := by simpa [HasSort] using e
      unfold K
      rw [sortAll,ite_eq_left ha,litNat,nodeStd,← hu]
      exact .inr ⟨rfl,.all j u,rfl⟩
    intro d hd xs hx hs ih
    unfold K
    rw [sortNode hd hx,ite_eq_left hs,litNat,nodeStd]
    apply reconstruct P d hd xs hx
    intro x h
    have e := ih x ((strictStd _ _).mp (smaller (N := naturals) d.tag xs x h)) (childNZ P hd (hs x h))
    rwa [show K P x = d.src from (hs x h).trans (litNat _)] at e


theorem stdCases (c : Nat) {B : Nat → Prop}
    (t : ∀ t : Tm P, B (term t)) (f : ∀ a : Fm P, B (form a))
    (bad : ∀ k, K P k = 0 → ¬validT P k → ¬validF P k → B k) : B c := by
  by_cases h : K P c = 0
  · apply bad c h
    · intro ht
      obtain ⟨u,rfl⟩ := ((recognition P).2.2 c).1.mp ht
      rw [(termStd P 0 zero u).1] at h
      contradiction
    intro hf
    obtain ⟨u,rfl⟩ := ((recognition P).2.2 c).2.1.mp hf
    rw [(formStd P 0 zero u).1] at h
    contradiction
  rcases reverseKind P c h with ⟨_,u,rfl⟩|⟨_,a,rfl⟩
  · exact t u
  · exact f a

theorem kindStandard (c : Nat) :
    K P c = if validT P c then 1 else if validF P c then 2 else 0 := by
  refine stdCases P c (B := fun k => K P k = if validT P k then 1 else if validF P k then 2 else 0) (fun t => ?_) (fun a => ?_) ?_
  · simp [(termStd P 0 zero t).1,validT,parseT]
  · have h : ¬validT P (form a) := disjoint _ _
    simp [(formStd P 0 zero a).1,h,validF,parseF]
  intro k h ht hf
  simp [h,ht,hf]

theorem freeStandard (i c : Nat) : occursAt P (N := naturals) i c ↔ free P i c := by
  change (K P c ≠ 0 ∧ H P i c) ↔ _
  refine stdCases P c (B := fun k => (K P k ≠ 0 ∧ H P i k) ↔ free P i k) (fun t => ?_) (fun a => ?_) ?_
  · simp [(termStd P i zero t).1,(termStd P i zero t).2.1,(term_queries t i).2]
  · simp [(formStd P i zero a).1,(formStd P i zero a).2.1,(form_queries a i).2]
  intro k h ht hf
  simp [h,(reject k ht hf i 0).2.2.2.1]

theorem subStandard (i r c : Nat) (hr : closed P r) :
    guarded P (N := naturals) i r c = SyntaxCodes.subst P (i,r) c := by
  have eq : r = term (parse P r).1 := hr.1.symm
  let u := (parse P r).1
  have hu : u.varFinset = ∅ := hr.2
  rw [eq]
  have e : guarded P (N := naturals) i (term u) c = (if K P c = 0 then 0 else W P i (term u) c) := by
    by_cases h : K P c = 0
    · rw [ite_eq_left h]; exact ite_eq_left (show sortOf P (N := naturals) c = lit 0 from h)
    rw [ite_eq_right h]; exact guardEq P (N := naturals) (c := c) h _ _
  rw [e]
  refine stdCases P c (B := fun k => (if K P k = 0 then 0 else W P i (term u) k) = SyntaxCodes.subst P (i,term u) k) (fun t => ?_) (fun a => ?_) ?_
  · simp [(termStd P i u t).1,(termStd P i u t).2.2,(agreement P i u hu).1 t]
  · simp [(formStd P i u a).1,(formStd P i u a).2.2,(agreement P i u hu).2 a]
  intro k h ht hf
  simp [h,(reject k ht hf i (term u)).2.2.2.2.1]
end NatCodes


theorem Good.graphAs {u : Fn n} (hu : Good u) (f : (Fin n → Nat) → Nat)
    (e : ∀ x, u std x = f x) : ∃ a, Coded a f ∧ Describes a u :=
  coded hu.build (hu.pr.of_eq e) e

def flag (i c : N) := if occursAt P i c then lit (M := N) 1 else lit 0

theorem flagGood : Good (fun _ x => flag P (x 0) (x 1) : Fn 2) := by
  have e : (fun _ x => flag P (x 0) (x 1) : Fn 2) =
      fun M x => if sortOf P (x 1) = lit 0 then lit 0 else
        if evalTree P .test (x 0) (lit 0) (x 1) = lit 1 then lit 1 else lit 0 := by
    funext M x
    by_cases h : sortOf P (x 1) = lit 0 <;> simp [flag,occursAt,h,Hit]
  rw [e]
  exact .cond (Defined.kind P (.proj _)) (.const _) (.const _)
    (.cond (calcGood P .test (.proj _) (.const _) (.proj _)) (.const _) (.const _) (.const _))

theorem guardedGood : Good (fun _ x => guarded P (x 0) (x 1) (x 2) : Fn 3) :=
  .cond (Defined.kind P (.proj _)) (.const _) (.const _)
    (Defined.sub P (.proj _) (.proj _) (.proj _))

theorem flagStandard (i c : Nat) :
    flag P (N := naturals) i c = if free P i c then 1 else 0 := by
  unfold flag
  by_cases h : free P i c
  · rw [ite_eq_left ((freeStandard P i c).mpr h),ite_eq_left h]; rfl
  rw [ite_eq_right (mt (freeStandard P i c).mp h),ite_eq_right h]; rfl

theorem graphsExist :
    ∃ g, Standard P g ∧ ∀ M : Model, Represents g (operations P M) := by
  obtain ⟨a,ca,ha⟩ := (Defined.kind P (Good.proj (0 : Fin 1))).graphAs
    (fun x => if validT P (x 0) then 1 else if validF P (x 0) then 2 else 0)
    (fun x => kindStandard P (x 0))
  obtain ⟨b,cb,hb⟩ := (flagGood P).graphAs
    (fun x => if free P (x 0) (x 1) then 1 else 0) (fun x => flagStandard P _ _)
  obtain ⟨d,cd,hd⟩ := (digitsGood (Good.proj (0 : Fin 1))).graphAs
    (fun x => term (numeral (P := P) (x 0))) (fun x => digitStd P _)
  let f := fun x : Fin 3 → Nat => guarded P (N := naturals) (x 0) (x 1) (x 2)
  obtain ⟨c,cc,hc⟩ := (guardedGood P).graphAs f (fun _ => rfl)
  refine ⟨⟨a,b,c,d⟩,⟨ca,cb,cd,f,cc,fun x => subStandard P _ _ _⟩,?_⟩
  intro M
  exact ⟨ha M,hb M,hc M,hd M⟩


namespace Graphs
variable {P} {g : Graphs} {o : Ops N} (h : Represents g o)

theorem literal (ρ : Nat → N) (k : Nat) : (numeral k : T).realize ρ = lit k := by
  induction k with
  | zero => simp [numeral,lit,Z]
  | succ k ih => rw [numeral,es,ih]; rfl

theorem pairReal (ρ : Nat → N) (x y : T) :
    (pair x y).realize ρ = join (x.realize ρ) (y.realize ρ) := by rw [pairSat,joinEq]

theorem ctorReal (ρ : Nat → N) (k : Nat) (xs : List T) :
    (constructorCode k xs).realize ρ = node k (xs.map (fun t => t.realize ρ)) := by
  rw [constructorCode,pairReal,literal,node]
  congr 1
  induction xs with
  | nil => simp [lit,Z]
  | cons x xs ih => simp only [List.foldr_cons,List.map_cons,pairReal,ih]

include h in
theorem kindSat (ρ : Nat → N) (s : Nat) (c : T) :
    sat ρ (g.isSort s c) ↔ o.kind (c.realize ρ) = lit s := by
  rw [isSort,at1,subSat]
  exact (h.1 _).trans (by change (numeral s : T).realize ρ = o.kind (c.realize ρ) ↔ _
                          rw [literal,eq_comm])

include h in
theorem numSat (ρ : Nat → N) (x y : T) :
    sat ρ (at1 g.num x y) ↔ y.realize ρ = o.num (x.realize ρ) := by
  rw [at1,subSat]
  exact h.2.2.2 _

include h in
theorem hasSat (ρ : Nat → N) (i c : T) :
    sat ρ (g.has i c) ↔ o.occursFree (i.realize ρ) (c.realize ρ) := by
  rw [has,at2,subSat]
  refine (h.2.1 _).trans ?_
  change (numeral 1 : T).realize ρ =
    (if o.occursFree (i.realize ρ) (c.realize ρ) then lit 1 else lit 0) ↔ _
  rw [literal]
  by_cases e : o.occursFree (i.realize ρ) (c.realize ρ) <;> simp [e]

include h in
theorem putSat (ρ : Nat → N) (i r c y : T) :
    sat ρ (g.put i r c y) ↔ y.realize ρ = o.sub (i.realize ρ) (r.realize ρ) (c.realize ρ) := by
  rw [put,useAt,subSat]
  exact h.2.2.1 _

include h in
theorem closedSat (ρ : Nat → N) (c : T) :
    sat ρ (g.isClosed c) ↔ o.closed (c.realize ρ) := by
  have hf : c.varFinset.sup id + 1 ∉ c.varFinset := by
    intro he
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) he)
  simp only [isClosed,conjn,kindSat h,alln,negn,hasSat h,ev,update_self,termFresh _ _ hf,Ops.closed]

theorem internal (sem : ∀ M : Model, Represents g (operations P M)) : Internal P g := by
  constructor
  · intro i j r
    apply validOf
    intro M ρ
    simp only [conjn,impn,eqn,negn,putSat (sem M),pairReal,ez]
    have e := ((modelLaws P M).variableEq (i.realize ρ) (r.realize ρ) (j.realize ρ)).2.2
    unfold varCode at e
    change (operations P M).sub _ _ (join Z (j.realize ρ)) = _ at e
    rw [e]
    constructor
    · intro k; rw [ite_eq_left k]
    intro k; rw [ite_eq_right k]; rfl
  · intro d hd xs hx i r
    apply validOf
    intro M ρ
    rw [impn,finiteSat,putSat (sem M),ctorReal,ctorReal]
    simp only [List.forall_mem_map,conjn,kindSat (sem M),putSat (sem M),List.map_map]
    intro h
    let a := fun p : T × T => p.1.realize ρ
    let b := fun p : T × T => p.2.realize ρ
    have hs : ∀ x ∈ xs.map a, (operations P M).kind x = lit d.src := by
      intro x e
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
      exact (h p hp).1
    have e := ((modelLaws P M).branch d hd (xs.map a) (by simpa using hx) hs
      (i.realize ρ) (r.realize ρ)).2.2
    change node d.tag (xs.map b) = (operations P M).sub _ _ (node d.tag (xs.map a))
    rw [e,List.map_map]
    exact congrArg _ (List.map_congr_left fun p hp => (h p hp).2)
  · intro i j r a y
    apply validOf
    intro M ρ
    simp only [impn,conjn,negn,eqn,putSat (sem M),kindSat (sem M),ctorReal,List.map_cons,List.map_nil]
    intro ha
    rw [((modelLaws P M).binder _ _ ha _ _).2.2]
    exact ⟨fun e => (ite_eq_left e).symm,fun e k => by rw [ite_eq_right e,k]⟩
  · apply validOf
    intro M ρ
    rw [numSat (sem M),ez,ctorReal,List.map_nil]
    exact (modelLaws P M).base.symm
  · intro k r
    apply validOf
    intro M ρ
    simp only [impn,numSat (sem M),es,ctorReal,List.map_cons,List.map_nil]
    intro e
    rw [e]
    exact ((modelLaws P M).step _).symm
  · intro k r
    apply validOf
    intro M ρ
    rw [impn,numSat (sem M),closedSat (sem M)]
    intro e; rw [e]; exact (modelLaws P M).numerals _
  · intro s hs i j r c y
    apply validOf
    intro M ρ
    simp only [impn,conjn,equivSat,kindSat (sem M),putSat (sem M),closedSat (sem M),
      hasSat (sem M),negn,eqn]
    intro hr hc hy
    rw [hy]
    have hw : (operations P M).kind (c.realize ρ) = lit 1 ∨
        (operations P M).kind (c.realize ρ) = lit 2 := by rcases hs with rfl|rfl <;> simp [hc]
    obtain ⟨u,w⟩ := (modelLaws P M).preservation (i.realize ρ) _ _ hr hw
    exact ⟨u.trans hc,w _⟩
  · intro t ht i j r s c x y z
    apply validOf
    intro M ρ
    simp only [impn,negn,eqn,equivSat,kindSat (sem M),putSat (sem M),closedSat (sem M)]
    intro ne hr hs hc hx hy
    have hw : (operations P M).kind (c.realize ρ) = lit 1 ∨
        (operations P M).kind (c.realize ρ) = lit 2 := by rcases ht with rfl|rfl <;> simp [hc]
    rw [hx,hy,(modelLaws P M).commute _ _ _ _ _ ne hr hs hw]
  · intro i c k r s y
    apply validOf
    intro M ρ
    simp only [impn,equivSat,numSat (sem M),putSat (sem M),ctorReal,List.map_cons,List.map_nil,es]
    intro hr hs
    have e : s.realize ρ = node 2 [r.realize ρ] := by
      rw [hr,hs]; exact (modelLaws P M).step _
    rw [e]
end Graphs

theorem verification : expected := by
  intro P
  obtain ⟨g,hg,sem⟩ := graphsExist P
  refine ⟨g,hg,Graphs.internal sem,?_,?_⟩
  · intro M st ne pa
    let N : Model := ⟨M,st,ne,⟨pa⟩⟩
    exact ⟨operations P N,sem N,modelLaws P N⟩
  intro b h
  exact validOf b fun M => h M M.pa.out (operations P M) (sem M) (modelLaws P M)

end
end PC2D1.FND04.PAInst
