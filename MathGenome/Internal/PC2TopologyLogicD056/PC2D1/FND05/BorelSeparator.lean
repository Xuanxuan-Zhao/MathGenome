import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BorelSeparator
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BorelSyntax
import Mathlib.Order.FixedPoints

namespace PC2D1.FND05.BorelSeparator
open SequenceTrees Lightface BorelSyntax C05_01 Oracle OracleBlocks StringCodes
open FND04.PairData FND04.Pair
noncomputable section
set_option maxHeartbeats 1200000

abbrev W := List (ℕ × ℕ)
abbrev St := ℕ × W × W
abbrev Tr := Trees 0 1

def row (p : ℕ × ℕ) : Numbers 2 := Fin.cons p.1 (fun _ : Fin 1 => p.2)

def ok (T : Tr) (u : W) := u = [] ∨ u.map row ∈ (T Fin.elim0).val

theorem back {T : Tr} {u : W} {i} (h : ok T (u ++ [i])) : ok T u := by
  rcases h with h|h
  · simp at h
  rw [List.map_append] at h
  exact Or.inr ((T Fin.elim0).property ⟨_,rfl⟩ h)

/-- Modes 0,1,2 are union, test, dead. Mode a+3 waits for the
second witness digit after reading the input digit a. -/
def step (p : St) (i : ℕ) : St :=
  if p.1 = 0 then (sndT i + 3, p.2.1 ++ [(fstT i,sndT i)], p.2.2)
  else if p.1 < 3 then (2,p.2)
  else if i = 0 then (1,p.2)
  else (0,p.2.1,p.2.2 ++ [(i-1,p.1-3)])

def parse (s : List ℕ) : St := s.foldl step (0,[],[])
@[simp] theorem next (s : List ℕ) i : parse (s ++ [i]) = step (parse s) i := by
  simp [parse]
def good (T S : Tr) (p : St) := p.1 ≠ 2 ∧ ok T p.2.1 ∧ ok S p.2.2

variable {T S : Tr} {s : List ℕ} {u v : W}
theorem parent {p : St} {i} (h : good T S (step p i)) : good T S p := by
  unfold step at h
  split at h
  · exact ⟨by omega,back h.2.1,h.2.2⟩
  split at h
  · exact (h.1 rfl).elim
  split at h
  · exact ⟨by omega,h.2⟩
  · exact ⟨by omega,h.2.1,back h.2.2⟩

def tree (T S : Tr) : SequenceTrees.Tree ℕ :=
  ⟨{s | good T S (parse s)}, by
    rintro s _ ⟨t,rfl⟩
    change good T S (parse (s ++ t)) → good T S (parse s)
    induction t using List.reverseRecOn with
    | nil => simp
    | append_singleton t i ih =>
      rw [← List.append_assoc,next]
      exact fun h => ih (parent h)⟩

def lab (p : St) : Label :=
  if p.1 = 0 then .union else if p.1 = 1 then .test (p.2.1.map Prod.snd) else .inter

def syntaxTree (T S : Tr) : SyntaxTree := ⟨tree T S,fun s => lab (parse s)⟩

theorem op (s : List ℕ) (i : ℕ) (h : s ++ [i] ∈ (tree T S).val) :
    operation (lab (parse s)) := by
  change good T S (parse _) at h
  rw [next] at h
  unfold lab
  split
  · trivial
  split
  · rename_i e
    exact (h.1 (by simp [step,e])).elim
  · trivial



def seg (w x : Baire) (n : ℕ) : W := SequenceTrees.initial (fun i => (w i,x i)) n

theorem initSucc {α : Type} (f : ℕ → α) (n : ℕ) :
    SequenceTrees.initial f (n+1) = SequenceTrees.initial f n ++ [f n] := by
  rw [SequenceTrees.initial,List.ofFn_succ',List.concat_eq_append]
  rfl

@[simp] theorem segSucc (w x : Baire) (n : ℕ) :
    seg w x (n+1) = seg w x n ++ [(w n,x n)] := initSucc _ _

theorem projIff {x : Baire} : x ∈ proj T ↔ ∃ w, ∀ n, ok T (seg w x n) := by
  have eq (w : Baire) (n) : (seg w x n).map row =
      SequenceTrees.initial (rows (Fin.cons w (fun _ : Fin 1 => x))) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [segSucc,List.map_append,ih,initSucc]
      congr 2
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
      funext i
      cases i using Fin.cases <;> simp [row,rows]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w,fun n => Or.inr (eq w n ▸ h n)⟩
  rintro ⟨w,h⟩
  refine ⟨w,fun n => ?_⟩
  have a := h (n+1)
  rw [segSucc] at a
  rcases a with a|a
  · simp at a
  rw [List.map_append,eq] at a
  exact (T Fin.elim0).property ⟨_,rfl⟩ a

theorem wf (dis : Disjoint (proj T) (proj S)) : WellFoundedTree (tree T S) := by
  rintro ⟨f,h⟩
  let x := fun n => sndT (f (2*n))
  let w := fun n => fstT (f (2*n))
  let y := fun n => f (2*n+1) - 1
  have e (n) : parse (SequenceTrees.initial f (2*n)) = (0,seg w x n,seg y x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,initSucc,initSucc,next,next,ih,segSucc,segSucc]
      have hn : f (2*n+1) ≠ 0 := by
        intro hz
        have b := h (2*n+2+1)
        change good T S (parse _) at b
        rw [initSucc,initSucc,initSucc,next,next,next,ih,hz] at b
        exact b.1 (by simp [step])
      simp [step,hn,w,x,y]
  have b (n) := h (2*n)
  have both (n) : ok T (seg w x n) ∧ ok S (seg y x n) := by
    have a := b n
    change good T S (parse _) at a
    rw [e] at a
    exact a.2
  exact Set.disjoint_left.mp dis (projIff.mpr ⟨w,fun n => (both n).1⟩)
    (projIff.mpr ⟨y,fun n => (both n).2⟩)

theorem rootInd {D : SequenceTrees.Tree ℕ} (h : WellFoundedTree D)
    (hr : [] ∈ D.val) (P : List ℕ → Prop)
    (stepP : ∀ s ∈ D.val, (∀ i, s ++ [i] ∈ D.val → P (s ++ [i])) → P s) : P [] := by
  classical
  by_contra h0
  have ex (s : List ℕ) : ∃ i : ℕ, s ∈ D.val → ¬P s →
      s ++ [i] ∈ D.val ∧ ¬P (s ++ [i]) := by
    by_cases b : s ∈ D.val ∧ ¬P s
    · have a := mt (stepP s b.1) b.2
      push Not at a
      obtain ⟨i,hi⟩ := a
      exact ⟨i,fun _ _ => hi⟩
    exact ⟨0,fun a c => False.elim (b ⟨a,c⟩)⟩
  choose g hg using ex
  let a : ℕ → List ℕ := Nat.rec [] (fun _ s => s ++ [g s])
  let f := fun n => g (a n)
  have e (n) : SequenceTrees.initial f n = a n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [initSucc,ih]
  have aux (n) : a n ∈ D.val ∧ ¬P (a n) := by
    induction n with
    | zero => exact ⟨hr,h0⟩
    | succ n ih => exact hg _ ih.1 ih.2
  exact h ⟨f,fun n => by rw [e]; exact (aux n).1⟩


theorem assignment (D : SyntaxTree) (x : Baire) : ∃ A, Assignment D x A := by
  let F : Set (List ℕ) →o Set (List ℕ) :=
    ⟨fun A => {s | s ∈ D.tree.val ∧ rule D.tree x A s (D.label s)},by
      intro A B h s hs
      refine ⟨hs.1,?_⟩
      have a := hs.2
      change rule D.tree x B s (D.label s)
      cases e : D.label s <;> rw [e] at a
      · obtain ⟨i,hi,hj⟩ := a
        exact ⟨i,hi,h hj⟩
      · exact fun i hi => h (a i hi)
      all_goals exact a⟩
  have h (s) : s ∈ F.lfp ↔ s ∈ D.tree.val ∧ rule D.tree x F.lfp s (D.label s) :=
    Set.ext_iff.mp F.map_lfp.symm s
  exact ⟨F.lfp,fun s hs => ((h s).mp hs).1,fun s hs => (h s).trans (and_iff_right hs)⟩


theorem twoInd (h : WellFoundedTree (tree T S)) (P : List ℕ → Prop)
    (p : ∀ s ∈ (tree T S).val,
      (∀ i j, s ++ [i] ++ [j] ∈ (tree T S).val → P (s ++ [i] ++ [j])) → P s) :
    P [] := by
  have hr : [] ∈ (tree T S).val := ⟨by decide,Or.inl rfl,Or.inl rfl⟩
  refine (rootInd h hr (fun s => P s ∧ ∀ i, s ++ [i] ∈ (tree T S).val → P (s ++ [i])) ?_).1
  intro s hs ih
  exact ⟨p s hs fun i j hj => (ih i ((tree T S).property ⟨_,rfl⟩ hj)).2 j hj,
    fun i hi => (ih i hi).1⟩

variable {x : Baire} {A : Set (List ℕ)}

theorem unroll (ha : Assignment (syntaxTree T S) x A)
    (hs : s ∈ (tree T S).val) (e : parse s = (0,u,v)) :
    s ∈ A ↔ ∃ i : ℕ, ok T (u ++ [(fstT i,sndT i)]) ∧
      x ∈ cylinder (u.map Prod.snd ++ [sndT i]) ∧
      ∀ j : ℕ, ok S (v ++ [(j,sndT i)]) → s ++ [i] ++ [j+1] ∈ A := by
  have a (t) (ht : t ∈ (tree T S).val) :
      t ∈ A ↔ rule (tree T S) x A t (lab (parse t)) := ha.2 t ht
  rw [a s hs,e]
  change good T S (parse s) at hs
  rw [e] at hs
  change (∃ i : ℕ, s ++ [i] ∈ (tree T S).val ∧ s ++ [i] ∈ A) ↔ _
  apply exists_congr
  intro i
  have b : parse (s ++ [i]) = (sndT i+3,u ++ [(fstT i,sndT i)],v) := by
    rw [next,e]; rfl
  have bi : s ++ [i] ∈ (tree T S).val ↔ ok T (u ++ [(fstT i,sndT i)]) := by
    change good T S (parse _) ↔ _
    rw [b]
    exact ⟨fun h => h.2.1,fun h => ⟨by simp,h,hs.2.2⟩⟩
  rw [bi]
  apply and_congr_right
  intro hi
  rw [a _ (bi.mpr hi),b]
  change (∀ j : ℕ, s ++ [i] ++ [j] ∈ (tree T S).val → s ++ [i] ++ [j] ∈ A) ↔ _
  have hz : s ++ [i] ++ [0] ∈ (tree T S).val := by
    change good T S (parse _)
    rw [next,b]
    exact ⟨by simp [step],by simpa [step] using hi,by simpa [step] using (show ok S v from hs.2.2)⟩
  have az := a _ hz
  rw [next,b] at az
  simp [step,lab,rule,-List.append_assoc] at az
  have bj (j : ℕ) : s ++ [i] ++ [j+1] ∈ (tree T S).val ↔ ok S (v ++ [(j,sndT i)]) := by
    change good T S (parse _) ↔ _
    rw [next,b]
    simp [step,good,hi]
  exact ⟨fun h => ⟨az.mp (h 0 hz),fun j hj => h _ ((bj j).mpr hj)⟩,
    fun h j => by
      cases j with
      | zero => exact fun _ => az.mpr h.1
      | succ j => exact fun hj => h.2 j ((bj j).mp hj)⟩

theorem advance (e : parse s = (0,u,v)) (i j : ℕ) :
    parse (s ++ [i] ++ [j+1]) =
      (0,u ++ [(fstT i,sndT i)],v ++ [(j,sndT i)]) := by
  rw [next,next,e]
  simp [step]

theorem first (h : WellFoundedTree (tree T S)) (ha : Assignment (syntaxTree T S) x A)
    (hx : x ∈ proj T) : [] ∈ A := by
  obtain ⟨w,hw⟩ := projIff.mp hx
  have a : ∀ n v, parse [] = (0,seg w x n,v) → [] ∈ A := by
    apply twoInd h (fun s => ∀ n v, parse s = (0,seg w x n,v) → s ∈ A)
    intro s hs ih n v e
    apply (unroll ha hs e).mpr
    refine ⟨pairT (w n) (x n),?_⟩
    rw [Machine.left,Machine.right]
    refine ⟨by rw [← segSucc]; exact hw _,?_,?_⟩
    · have m : (seg w x n).map Prod.snd = SequenceTrees.initial x n := by
        simp [seg,SequenceTrees.initial,List.map_ofFn,Function.comp_def]
      rw [m,← initSucc]
      change SequenceTrees.initial x (SequenceTrees.initial x (n+1)).length = _
      rw [show (SequenceTrees.initial x (n+1)).length = n+1 by simp only [SequenceTrees.initial,List.length_ofFn]]
    intro j hj
    have r := advance e (pairT (w n) (x n)) j
    rw [Machine.left,Machine.right,← segSucc] at r
    apply ih _ _ _ (n+1) _ r
    change good T S (parse _)
    rw [r]
    exact ⟨by simp,hw _,hj⟩
  exact a 0 [] rfl

theorem second (h : WellFoundedTree (tree T S)) (ha : Assignment (syntaxTree T S) x A)
    (hx : x ∈ proj S) : [] ∉ A := by
  obtain ⟨w,hw⟩ := projIff.mp hx
  have a : ∀ n (u : W), u.length = n → parse [] = (0,u,seg w x n) → [] ∉ A := by
    apply twoInd h (fun s => ∀ n (u : W), u.length = n → parse s = (0,u,seg w x n) → s ∉ A)
    intro s hs ih n u hu e b
    obtain ⟨i,hi,c,d⟩ := (unroll ha hs e).mp b
    change SequenceTrees.initial x (u.map Prod.snd ++ [sndT i]).length = _ at c
    rw [List.length_append,List.length_map,hu,List.length_singleton,initSucc] at c
    have eq : x n = sndT i := by simpa using congrArg List.getLast? c
    have r := advance e i (w n)
    have hv : seg w x n ++ [(w n,sndT i)] = seg w x (n+1) := by rw [segSucc,eq]
    rw [hv] at r
    apply ih i (w n + 1) _ (n+1) _ (by simp [hu]) r
    · exact d _ (by rw [hv]; exact hw _)
    · change good T S (parse _)
      rw [r]
      exact ⟨by simp,hi,hw _⟩
  exact a 0 [] rfl rfl

theorem stepPR : Primrec₂ step := by
  have m : Primrec (fun p : St × ℕ => p.1.1) := Primrec.fst.comp .fst
  have v : Primrec (fun p : St × ℕ => p.1.2) := Primrec.snd.comp .fst
  have l := Primrec.fst.comp v
  have r := Primrec.snd.comp v
  have i : Primrec (fun p : St × ℕ => p.2) := .snd
  have a := sndT_pr.comp i
  exact (Primrec.ite (Primrec.eq.comp m (.const 0))
    ((Primrec.nat_add.comp a (.const 3)).pair
      ((Primrec.list_concat.comp l ((fstT_pr.comp i).pair a)).pair r))
    (Primrec.ite (Primrec.nat_lt.comp m (.const 3)) ((Primrec.const 2).pair v)
      (Primrec.ite (Primrec.eq.comp i (.const 0)) ((Primrec.const 1).pair v)
        ((Primrec.const 0).pair (l.pair (Primrec.list_concat.comp r
          ((Primrec.nat_sub.comp i (.const 1)).pair (Primrec.nat_sub.comp m (.const 3))))))))).to₂

theorem parsePR : Primrec parse :=
  Primrec.list_foldl (h := fun _ (q : St × ℕ) => step q.1 q.2) .id (.const (0,[],[]))
    (stepPR.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

def query (u : W) := code (flatten (u.map row))

theorem queryPR : Primrec query := by
  have p : Primrec (fun a : ℕ × ℕ => [a.1,a.2]) :=
    Primrec.list_cons.comp .fst (Primrec.list_cons.comp .snd (.const []))
  apply (code_pr.comp (Primrec.list_flatten.comp
    (Primrec.list_map (g := fun (_ : W) (a : ℕ × ℕ) => [a.1,a.2]) .id (p.comp .snd).to₂))).of_eq
  intro u
  unfold query flatten
  rw [List.map_map]
  rfl

theorem labelPR : Primrec (fun q => encode false (lab (parse (decode q)))) := by
  have p := parsePR.comp decode_pr
  have m := Primrec.fst.comp p
  have l := Primrec.fst.comp (Primrec.snd.comp p)
  have digits := Primrec.list_map (g := fun (_ : ℕ) (a : ℕ × ℕ) => a.2)
    l (Primrec.snd.comp Primrec.snd).to₂
  apply (Primrec.ite (Primrec.eq.comp m (.const 0)) (.const 0)
    (Primrec.ite (Primrec.eq.comp m (.const 1))
      (Primrec.nat_add.comp (.const 4) (Primrec.nat_mul.comp (.const 2) (code_pr.comp digits)))
      (.const 1))).of_eq
  intro q
  unfold lab
  split_ifs <;> rfl

theorem charEq (B : Set ℕ) (q : ℕ) : characteristic B q = truth (q ∈ B) := by
  unfold truth characteristic
  congr 1

theorem checkTree {α : Type} {E : Env α} {e q : α → ℕ} {B : α → Tr}
    (he : C E e) (hq : C E q) (hB : ∀ a, computes (e a) (E.X a) (characteristic (nodeSet (B a))))
    {f : ℕ → W} (hf : Primrec f) :
    C E (fun a => truth (ok (B a) (f (q a)))) := by
  have r := he.run (hq.map (queryPR.comp hf)) (fun a => hB a (query (f (q a))))
  apply ((hq.map (Primrec.list_length.comp hf)).pick (C.const _ 1) r).eq
  intro a
  have e' : query (f (q a)) ∈ nodeSet (B a) ↔
      (f (q a)).map row ∈ (B a Fin.elim0).val :=
    nodeIff (T := B a) Fin.elim0 ((f (q a)).map row)
  rw [charEq,truthEq e']
  by_cases b : f (q a) = []
  · simp [ok,b,truth,characteristic,bit]
  · simp [ok,b]

structure Input where
  z : Base
  T : Tr
  S : Tr
  e : ℕ
  d : ℕ
  ht : computes e (oracle z) (characteristic (nodeSet T))
  hs : computes d (oracle z) (characteristic (nodeSet S))
  q : ℕ

theorem compileTree :
    ∃ k : ℕ → ℕ → ℕ, Primrec₂ k ∧ ∀ (z : Base) (T S : Tr) e d,
      computes e (oracle z) (characteristic (nodeSet T)) →
      computes d (oracle z) (characteristic (nodeSet S)) →
      computes (k e d) (oracle z) (characteristic (code '' (tree T S).val)) := by
  let E : Env Input := ⟨fun a => oracle a.z,fun a => pairT (pairT a.e a.d) a.q⟩
  have he : C E Input.e := (C.input E).left.left.eq fun a => by simp [E]
  have hd : C E Input.d := (C.input E).left.right.eq fun a => by simp [E]
  have hq : C E Input.q := (C.input E).right.eq fun a => by simp [E]
  have p := parsePR.comp decode_pr
  have l := checkTree (B := Input.T) he hq Input.ht (Primrec.fst.comp (Primrec.snd.comp p))
  have r := checkTree (B := Input.S) hd hq Input.hs (Primrec.snd.comp (Primrec.snd.comp p))
  have m := (hq.map (truthPR (Primrec.eq.comp (Primrec.fst.comp p) (.const 2)))).not
  have test : C E (fun a => truth (good a.T a.S (parse (decode a.q)))) :=
    m.and (l.and r)
  obtain ⟨_,hp,h⟩ := test
  obtain ⟨k,hk,hk'⟩ := hp.uniform.parameters
  refine ⟨fun e d => k (pairT e d),(hk.comp pairT_pr).to₂,?_⟩
  intro z T S e d ht hs q
  have t := h ⟨z,T,S,e,d,ht,hs,q⟩
  simp only [E] at t
  rw [hk',t,charEq]
  apply Part.eq_some_iff.mp
  congr 1
  symm
  apply truthEq
  constructor
  · rintro ⟨s,h,rfl⟩
    rw [decode_code]
    exact h
  exact fun h => ⟨decode q,h,code_decode q⟩

theorem separate : Expected.separate := by
  obtain ⟨k,hk,h⟩ := compileTree
  obtain ⟨l,hl⟩ := (Generated.pr _ labelPR).uniform
  refine ⟨k,fun _ _ => l,hk,(Primrec.const l).to₂,?_⟩
  intro z T S e d ht hs
  have a := h z T S e d ht hs
  have b : computes l (oracle z) (fun q => encode false (lab (parse (decode q)))) :=
    fun q => Part.eq_some_iff.mp (hl _ q)
  refine ⟨syntaxTree T S,a,b,?_⟩
  intro dis
  have hw := wf dis
  have valid : Valid z (syntaxTree T S) := by
    refine ⟨⟨by decide,Or.inl rfl,Or.inl rfl⟩,hw,⟨_,a⟩,⟨false,l,?_⟩,op⟩
    intro s _
    simpa only [decode_code,syntaxTree] using b (code s)
  refine ⟨valid,?_,Set.disjoint_left.mpr ?_⟩
  · intro x hx
    obtain ⟨A,ha⟩ := assignment (syntaxTree T S) x
    exact ⟨A,ha,first hw ha hx⟩
  · rintro x ⟨A,ha,h0⟩ hx
    exact second hw ha hx h0

end
end PC2D1.FND05.BorelSeparator
