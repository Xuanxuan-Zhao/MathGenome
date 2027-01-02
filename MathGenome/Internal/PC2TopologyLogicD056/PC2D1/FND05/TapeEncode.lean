import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.TapeEncode
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.FieldShifts
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.TapeEncode
open Tape Symbol FieldShifts Label
open Register (Program Instr Registers)
open private tick chain fwd rev from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.FieldShifts

abbrev Impl.compile := TapeEncode.compile

variable (p : Program)
private def atQ (q : Label) (d : Cells) : Config (compile p) := ⟨work p q,d⟩

private theorem one (q : Label) (d : Cells) (h : q ∈ labels p) :
    step (compile p) (atQ p q d) =
      some ⟨(row p q d.head).next, writeMove d (row p q d.head).write (row p q d.head).move⟩ := by
  simp only [atQ, work, dite_eq_left (List.idxOf_lt_length_of_mem h), step, compile, List.getElem_idxOf]

private theorem scanRun (x : Nat) (l : List Symbol) :
    run (compile p) (atQ p scan (fwd l (strokes x))) (x+1) =
      atQ p (fill (extra p)) ⟨strokes x ++ l,blank,[]⟩ := by
  induction x generalizing l with
  | zero =>
    rw [tick (one p scan _ (by simp [labels]))]
    rfl
  | succ x ih =>
    rw [tick (one p scan _ (by simp [labels]))]
    change run _ (atQ p scan (fwd (stroke :: l) (strokes x))) _ = _
    rw [ih, strokes, strokes, List.replicate_succ', List.append_assoc]
    rfl

private theorem fillRun (n : Nat) (l : List Symbol) (h : n ≤ extra p) :
    run (compile p) (atQ p (fill n) ⟨l,blank,[]⟩) (n+1) =
      atQ p home (rev (List.replicate n separator ++ l) [rightMarker]) := by
  rw [tick (one p (fill n) _ (by simp [labels, Nat.lt_succ_of_le h]))]
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    change run _ (atQ p (fill n) ⟨separator :: l,blank,[]⟩) (n+1) = _
    rw [tick (one p (fill n) _ (by simp [labels, show n < extra p + 1 by omega]))]
    simpa [List.replicate_succ'] using ih (separator :: l) (by omega)

private theorem backRun (s l : List Symbol) (h : leftMarker ∉ l) :
    run (compile p) (atQ p home (rev (l ++ [leftMarker]) s)) (l.length+1) =
      ⟨jump p 0, ⟨[],leftMarker,l.reverse ++ s⟩⟩ := by
  induction l generalizing s with
  | nil =>
    rw [tick (one p home _ (by simp [labels]))]
    rfl
  | cons a l ih =>
    simp at h
    rw [List.length_cons, tick (one p home _ (by simp [labels]))]
    simp only [rev, List.cons_append, List.headD_cons, List.tail_cons, row, show a ≠ leftMarker from Ne.symm h.1,
      writeMove]
    simpa [rev,atQ] using ih (a :: s) h.2

private theorem zeros (x n i : Nat) :
    afterFields ((List.range' (i+1) n).map (Finsupp.single 0 x : Registers)) =
      List.replicate n separator := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.replicate_succ, ← ih (i+1)]
    simp [afterFields,strokes]

theorem initCorrect : InitCorrect := by
  intro p x
  let l := List.replicate (extra p) separator ++ strokes x
  refine ⟨(x+1 + (extra p+1 + (l.length+1)))+1+1, ?_⟩
  refine (tick (one p boot (input x) (by simp [labels])) _).trans ?_
  refine (tick (one p mark (writeMove (input x) (input x).head .left) (by simp [labels])) _).trans ?_
  have h := scanRun p x [leftMarker]
  have e : run (compile p) (atQ p scan (fwd [leftMarker] (strokes x)))
      (x+1 + (extra p+1 + (l.length+1))) = boundary p (Register.initial x) 0 := by
    rw [chain h, chain (fillRun p (extra p) _ le_rfl), ← List.append_assoc,
      backRun p [rightMarker] l (by simp [l,strokes])]
    simp [boundary,Register.initial,Register.start,record,marked,body,before,l,
      zeros x (extra p) 0,strokes]
  cases x <;> exact e

private theorem bound {o : Instr} (h : o ∈ p) : reg o ≤ extra p := by
  unfold extra
  induction p with
  | nil => contradiction
  | cons a p ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact Nat.le_add_left _ _ |>.trans' (ih h)

private def render : List Nat → List Symbol
  | [] => []
  | x :: xs => strokes x ++ afterFields xs

private theorem renderSplit (xs : List Nat) (x : Nat) (ys : List Nat) :
    render (xs ++ x :: ys) = body xs x ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h : afterFields (xs ++ x :: ys) = separator :: render (xs ++ x :: ys) := by
      cases xs <;> rfl
    rw [List.cons_append, render, h, ih]
    simp [body,before]

private theorem splitRecord (v : Registers) (r : Nat) (hr : r ≤ extra p) :
    ∃ xs ys, List.length xs = r ∧
      (∀ b, record p v b = marked xs (v r) ys 0 b) ∧
      ∀ a b, record p (v.update r a) b = marked xs a ys 0 b := by
  let L := List.range' 0 r
  let R := List.range' (r+1) (extra p-r)
  have e : List.range' 0 (extra p+1) = L ++ r :: R := by
    have h := List.range'_append (s:=0) (step:=1) (m:=r) (n:=extra p-r+1)
    rw [show r+(extra p-r+1) = extra p+1 by omega, Nat.one_mul, Nat.zero_add,
      List.range'_succ (s:=r)] at h
    exact h.symm
  have eq (w : Registers) (b : Nat) : record p w b =
      marked (L.map w) (w r) (R.map w) 0 b := by
    have h := congrArg (fun t => render (t.map w)) e
    simp only [List.range'_succ, List.map_cons, List.map_append, renderSplit] at h
    unfold record marked
    rw [← h]
    rfl
  refine ⟨L.map v,R.map v,by simp [L],eq v,?_⟩
  intro a b
  have same (s : List Nat) (hn : r ∉ s) : s.map (v.update r a) = s.map v := by
    apply List.map_congr_left
    intro j hj
    rw [Finsupp.update_apply,ite_eq_right (show j ≠ r by rintro rfl; contradiction)]
  rw [eq, same L (by simp [L,List.mem_range']), same R (by simp [R,List.mem_range']; omega), Finsupp.update_apply, ite_eq_left rfl]

private theorem stopped {m : Machine} {c : Config m} (h : step m c = none) (t : Nat) :
    run m c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, h]; rfl

private abbrev field (o : Instr) := routine (reg o) (up o)

private def embed (o : Instr) (c : Config (field o)) : Config (compile p) :=
  ⟨liftState p o c.state,c.cells⟩

private theorem subRun (o : Instr) (ho : o ∈ p) (c : Config (field o))
    (t : Nat) (z : Fin 2) (d : Cells) (h : run (field o) c t = ⟨.halt z,d⟩) :
    ∃ s, run (compile p) (embed p o c) s = ⟨jump p (target o z),d⟩ := by
  induction t generalizing c with
  | zero =>
    rw [run] at h
    subst c
    exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨q,u⟩ := c
    cases q with
    | halt i =>
      rw [stopped (by rfl)] at h
      exact ⟨0,congrArg (embed p o) h⟩
    | work i =>
      let a := (field o).table i u.head
      let c' : Config (field o) := ⟨a.next,writeMove u a.write a.move⟩
      rw [tick (d:=c') (by rfl)] at h
      obtain ⟨s, hs⟩ := ih c' h
      refine ⟨s+1,(tick (d:=embed p o c') ?_ s).trans hs⟩
      have hi : i.val < 16 + reg o := i.isLt
      have hm : sub o i.val ∈ labels p := by
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨o,ho,by simp [hi]⟩
      refine (one p _ u hm).trans ?_
      simp only [row,hi,↓reduceDIte]
      rfl

private theorem execute (o : Instr) (ho : o ∈ p) (hn : o ≠ .halt) (v : Registers) (b : Nat) :
    let x := v (reg o)
    let z : Fin 2 := if up o then 0 else if x = 0 then 1 else 0
    let v' := v.update (reg o) (if up o then x+1 else x-1)
    ∃ t b', 0 < t ∧ run (compile p) (atQ p (fetch (some o)) (record p v b)) t =
      ⟨jump p (target o z),record p v' b'⟩ := by
  dsimp only
  obtain ⟨xs,ys,hr,hv,hu⟩ := splitRecord p v _ (bound p ho)
  have h := FieldShifts.correct xs (v (reg o)) ys (up o) 0 b
  dsimp only at h
  rw [hr] at h
  obtain ⟨t,b',_,_,ht⟩ := h
  obtain ⟨s,hs⟩ := subRun p o ho _ t _ _ ht
  refine ⟨s+1,b',by omega,?_⟩
  rw [hu,hv]
  have hm : fetch (some o) ∈ labels p := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨o,ho,by simp⟩
  rw [tick (one p _ _ hm)]
  cases o <;> first | contradiction | exact hs

theorem stepCorrect : StepCorrect := by
  rintro p ⟨i,v,tag⟩ b
  have loop := one p (fetch none) (record p v b) (by simp [labels])
  cases tag with
  | halted => exact ⟨1,b,by decide,rfl⟩
  | looping => exact ⟨1,b,by decide,tick loop 0⟩
  | running =>
    simp only [Register.step,boundary,jump]
    cases h : p[i]? with
    | none => exact ⟨1,b,by decide,tick loop 0⟩
    | some o =>
      have ho := List.mem_of_getElem? h
      cases o with
      | halt =>
        have hm : fetch (some .halt) ∈ labels p := by
          apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨.halt,ho,by simp⟩
        exact ⟨1,b,by decide,tick (one p _ (record p v b) hm) 0⟩
      | inc r j => exact execute p _ ho (by simp) v b
      | dec r j k =>
        have e := execute p _ ho (by simp) v b
        by_cases hz : v r = 0
        · have hu : v.update r 0 = v := by
            simpa [hz] using Finsupp.update_self v r
          simpa [hz,up,reg,target,hu,Register.start,jump,atQ] using e
        · simpa [hz,up,reg,target,Register.start,jump,atQ] using e

private theorem simulate (x n : Nat) :
    ∃ t b, n ≤ t ∧ run (compile p) (initial (compile p) x) t =
      boundary p (Register.run p (Register.initial x) n) b := by
  induction n with
  | zero =>
    obtain ⟨t,h⟩ := initCorrect p x
    exact ⟨t,0,Nat.zero_le _,h⟩
  | succ n ih =>
    obtain ⟨t,b,ht,h⟩ := ih
    obtain ⟨s,b',hs,e⟩ := stepCorrect p (Register.run p (Register.initial x) n) b
    exact ⟨t+s,b',by omega,(chain h s).trans e⟩

private theorem isHalt (c : Register.Config) (b : Nat) :
    step (compile p) (boundary p c b) = none ↔ c.tag = .halted := by
  obtain ⟨i,v,t⟩ := c
  cases t <;> simp [boundary,step,jump,work]

private theorem readField (x : Nat) (ys : List Nat) (b : Nat) :
    ((strokes x ++ afterFields ys ++ rightMarker :: List.replicate b blank).takeWhile
      (· == stroke)).length = x := by
  induction x with
  | zero => cases ys <;> rfl
  | succ x ih =>
    rw [strokes,List.replicate_succ,List.cons_append,List.cons_append]
    exact congrArg Nat.succ ih

private theorem readOut (c : Register.Config) (b : Nat) (h : c.tag = .halted) :
    output (boundary p c b).cells = c.regs 0 := by
  have e := readField (c.regs 0) ((List.range' 1 (extra p)).map c.regs) b
  simp only [boundary,h,output,record,marked,writeMove,body,before,List.flatMap_nil,
    List.nil_append]
  generalize strokes (c.regs 0) ++ afterFields _ = s at *
  cases s <;> exact e

private theorem stable {m : Machine} {c : Config m} {n t : Nat}
    (hn : haltsAt m c n) (ht : n ≤ t) : run m c t = run m c n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact (chain (c:=c) (s:=n) rfl k).trans (stopped hn k)

private theorem domainEq (x : Nat) :
    (eval (compile p) x).Dom ↔ (Register.eval p x).Dom := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨t,b,ht,e⟩ := simulate p x n
    refine ⟨n,(isHalt p _ b).mp ?_⟩
    rw [← e,stable hn ht]
    exact hn
  · rintro ⟨n,hn⟩
    obtain ⟨t,b,_,e⟩ := simulate p x n
    refine ⟨t,?_⟩
    unfold haltsAt
    rw [e]
    exact (isHalt p _ b).mpr hn

theorem correct : Correct := by
  classical
  intro p x
  apply Part.ext' (domainEq p x)
  intro ht hr
  change ∃ n, haltsAt (compile p) (initial (compile p) x) n at ht
  change ∃ n, Register.haltsAt p (Register.initial x) n at hr
  change output (run (compile p) (initial (compile p) x) (Nat.find ht)).cells =
    (Register.run p (Register.initial x) (Nat.find hr)).regs 0
  obtain ⟨t,b,_,e⟩ := simulate p x (Nat.find hr)
  have h : haltsAt (compile p) (initial (compile p) x) t := by
    unfold haltsAt
    rw [e]
    exact (isHalt p _ b).mpr (Nat.find_spec hr)
  rw [← stable (Nat.find_spec ht) (Nat.find_min' ht h),e]
  exact readOut p _ b (Nat.find_spec hr)

theorem divergence : Divergence := by
  intro p x
  exact not_congr (domainEq p x)


section Numerical
open PC2D1.FND04 PairData
private def instrEquiv : Instr ≃ Option ((ℕ × ℕ) ⊕ ℕ × ℕ × ℕ) where
  toFun
    | .halt => none
    | .inc r i => some (.inl (r,i))
    | .dec r i j => some (.inr (r,i,j))
  invFun
    | none => .halt
    | some (.inl (r,i)) => .inc r i
    | some (.inr (r,i,j)) => .dec r i j
  left_inv o := by cases o <;> rfl
  right_inv x := by rcases x with _ | (x | x) <;> rfl

local instance : Primcodable Instr := .ofEquiv _ instrEquiv

private def labelEquiv : Label ≃
    Option (Option (Option (Option (ℕ ⊕ Option Instr ⊕ Instr × ℕ)))) where
  toFun
    | boot => none
    | mark => some none
    | scan => some (some none)
    | home => some (some (some none))
    | fill n => some (some (some (some (.inl n))))
    | fetch o => some (some (some (some (.inr (.inl o)))))
    | sub o j => some (some (some (some (.inr (.inr (o,j))))))
  invFun
    | none => boot
    | some none => mark
    | some (some none) => scan
    | some (some (some none)) => home
    | some (some (some (some (.inl n)))) => fill n
    | some (some (some (some (.inr (.inl o))))) => fetch o
    | some (some (some (some (.inr (.inr (o,j)))))) => sub o j
  left_inv q := by cases q <;> rfl
  right_inv x := by rcases x with _ | (_ | (_ | (_ | (x | (x | x))))) <;> rfl

local instance : Primcodable Label := .ofEquiv _ labelEquiv

private theorem fillPR : Primrec fill :=
  (Primrec.of_equiv_iff labelEquiv).mp <|
    Primrec.option_some.comp <| Primrec.option_some.comp <| Primrec.option_some.comp <| Primrec.option_some.comp .sumInl
private theorem fetchPR : Primrec fetch :=
  (Primrec.of_equiv_iff labelEquiv).mp <|
    Primrec.option_some.comp <| Primrec.option_some.comp <| Primrec.option_some.comp <| Primrec.option_some.comp <|
      Primrec.sumInr.comp .sumInl
private theorem subPR : Primrec₂ sub :=
  (Primrec.of_equiv_iff labelEquiv (f := fun x : Instr × ℕ => sub x.1 x.2)).mp <|
    Primrec.option_some.comp <| Primrec.option_some.comp <| Primrec.option_some.comp <| Primrec.option_some.comp <|
      Primrec.sumInr.comp .sumInr

private theorem instrPR {B : Type} [Primcodable B] (f : Instr → B)
    (i : Primrec fun x : ℕ × ℕ => f (.inc x.1 x.2))
    (d : Primrec fun x : ℕ × ℕ × ℕ => f (.dec x.1 x.2.1 x.2.2)) : Primrec f := by
  have h : Primrec (fun x : (ℕ × ℕ) ⊕ ℕ × ℕ × ℕ =>
      Sum.casesOn (motive := fun _ => B) x (fun y => f (.inc y.1 y.2)) (fun y => f (.dec y.1 y.2.1 y.2.2))) :=
    .sumCasesOn .id (i.comp .snd).to₂ (d.comp .snd).to₂
  have e : Primrec instrEquiv := Primrec.of_equiv
  exact (Primrec.option_casesOn e (.const (f .halt)) (h.comp .snd).to₂).of_eq
    fun o => by cases o <;> rfl

private theorem regPR : Primrec reg := instrPR reg .fst .fst
private theorem upPR : Primrec up := instrPR up (.const true) (.const false)
private theorem targetPR (z : Fin 2) : Primrec fun o => target o z := by
  apply instrPR
  · exact .snd
  · by_cases hz : z = 0
    · simp only [target,hz,↓reduceIte]; exact Primrec.fst.comp .snd
    · simp only [target,hz,↓reduceIte]; exact Primrec.snd.comp .snd

private theorem decodePR : Primrec Register.decodeInstr := by
  apply (Primrec.of_equiv_iff instrEquiv).mp
  have u := Primrec.nat_div.comp (Primrec.nat_sub.comp .id (.const 2)) (.const 2)
  have v := Pair.sndT_pr.comp u
  have w := Primrec.nat_div.comp .id (.const 2)
  have inc : Primrec fun n => instrEquiv (.inc (fstT (n/2)) (sndT (n/2))) :=
    Primrec.option_some.comp <| Primrec.sumInl.comp <| .pair (Pair.fstT_pr.comp w) (Pair.sndT_pr.comp w)
  have dec : Primrec fun n => instrEquiv (.dec (fstT ((n-2)/2))
      (fstT (sndT ((n-2)/2))) (sndT (sndT ((n-2)/2)))) :=
    Primrec.option_some.comp <| Primrec.sumInr.comp <| .pair (Pair.fstT_pr.comp u)
      (.pair (Pair.fstT_pr.comp v) (Pair.sndT_pr.comp v))
  apply (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const (instrEquiv .halt))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 1)) inc dec)).of_eq
  intro n
  unfold Register.decodeInstr
  simp only [id_eq]
  split_ifs <;> rfl

private theorem extraPR : Primrec extra := by
  unfold extra
  simp_rw [List.sum_eq_foldr]
  exact Primrec.list_foldr (Primrec.list_map .id (regPR.comp .snd).to₂) (.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

private theorem labelsPR : Primrec labels := by
  have chunk : Primrec fun o => fetch (some o) :: (List.range (16 + reg o)).map (sub o) :=
    Primrec.list_cons.comp (fetchPR.comp .option_some)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp (.const 16) regPR)) subPR)
  exact Primrec.list_append.comp (Primrec.list_append.comp (.const _)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp extraPR))
      (fillPR.comp .snd).to₂)) (Primrec.list_flatMap .id (chunk.comp .snd).to₂)

private def addr (p : Program) (q : Label) := stateCode (work p q)
private theorem addrPR : Primrec₂ addr := by
  have i : Primrec fun x : Program × Label => (labels x.1).idxOf x.2 :=
    Primrec.list_idxOf.comp .snd (labelsPR.comp .fst)
  apply Primrec.to₂ (f := fun x : Program × Label => addr x.1 x.2)
  apply (Primrec.ite (Primrec.nat_lt.comp i (Primrec.list_length.comp (labelsPR.comp .fst)))
    i (.const 0)).of_eq
  intro x
  unfold addr work
  split <;> simp_all only [stateCode,↓reduceIte]

private def dest (p : Program) (i : ℕ) := stateCode (jump p i)
private theorem destPR : Primrec₂ dest :=
  (addrPR.comp .fst (fetchPR.comp (Primrec.list_getElem?.comp .fst .snd))).to₂

private theorem optPR {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    (f : A → Option B → C) (n : Primrec fun a => f a none)
    (s : Primrec₂ fun a b => f a (some b)) : Primrec₂ f := by
  apply Primrec.to₂ (f := fun x : A × Option B => f x.1 x.2)
  apply (Primrec.option_casesOn (Primrec.snd (α := A) (β := Option B)) (n.comp .fst)
    (s.comp (Primrec.fst.comp .fst) .snd).to₂).of_eq
  rintro ⟨a,_ | b⟩ <;> rfl

private theorem sumPR {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    [Primcodable D] (f : A → B ⊕ C → D) (l : Primrec₂ fun a b => f a (.inl b))
    (r : Primrec₂ fun a c => f a (.inr c)) : Primrec₂ f := by
  apply Primrec.to₂ (f := fun x : A × (B ⊕ C) => f x.1 x.2)
  apply (Primrec.sumCasesOn (Primrec.snd (α := A) (β := B ⊕ C))
    (l.comp (Primrec.fst.comp .fst) .snd).to₂ (r.comp (Primrec.fst.comp .fst) .snd).to₂).of_eq
  rintro ⟨a,b | c⟩ <;> rfl

private def pack (w : Symbol) (m : Motion) (d : ℕ) :=
  15 * d + 5 * motionCode m + symbolCode w

private theorem packPR (w : Symbol) (m : Motion) : Primrec (pack w m) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 15) .id)
    (.const _)) (.const _)

private def fieldCode (a : Symbol) (p : Program) (o : Instr) (j : ℕ) :=
  let go := fun i => addr p (sub o i)
  let c := symbolCode a
  if j < 16 + reg o then
    if j = 0 then pack a .right (go (reg o + 15))
    else if j = 1 then
      if a = leftMarker then pack a .stay (dest p (target o 0)) else pack a .left (go 1)
    else if j = 2 then
      if a = leftMarker then pack a .stay (dest p (target o 1)) else pack a .left (go 2)
    else if j = 3 then pack a .left (go (5+c))
    else if j = 4 then pack a .right (go 3)
    else if j < 10 then
      if j = 5 then pack blank .left (go 1)
      else pack (symbolOf (j-5)) .right (go 4)
    else if j < 15 then
      if a = blank then pack (symbolOf (j-10)) .left (go 1)
      else pack (symbolOf (j-10)) .right (go (10+c))
    else if j = 15 then
      if up o then pack stroke .right (go (10+c))
      else if a = stroke then pack a .right (go 3) else pack a .left (go 2)
    else if a = separator then pack a .right (go (j-1)) else pack a .right (go j)
  else pack a .stay (addr p (fetch none))

set_option maxHeartbeats 1000000 in
private theorem fieldCode_eq (a : Symbol) (o : Instr) (j : ℕ) :
    fieldCode a p o j = actionCode (row p (sub o j) a) := by
  simp only [fieldCode,row]
  by_cases hj : j < 16 + reg o <;> simp only [hj, ↓reduceIte, ↓reduceDIte]
  · simp only [routine]
    rcases j with _ | (_ | (_ | (_ | (_ | j))))
    · rfl
    · by_cases h : a = leftMarker <;> simp only [h,↓reduceIte] <;> rfl
    · by_cases h : a = leftMarker <;> simp only [h,↓reduceIte] <;> rfl
    · rfl
    · rfl
    · simp only [Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte]
      split_ifs <;> rfl
  · rfl

private theorem symPR : Primrec fun n => symbolCode (symbolOf n) := by
  apply (Primrec.nat_min.comp .id (.const 4)).of_eq
  rintro (_ | (_ | (_ | (_ | n)))) <;> simp [symbolOf,symbolCode]

private theorem varPackPR {X : Type} [Primcodable X] (m : Motion) {w d : X → ℕ}
    (hw : Primrec w) (hd : Primrec d) : Primrec fun x => pack (symbolOf (w x)) m (d x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 15) hd)
    (.const _)) (symPR.comp hw)

private theorem fieldPR (a : Symbol) :
    Primrec₂ fun p (x : Instr × ℕ) => fieldCode a p x.1 x.2 := by
  let X := Program × Instr × ℕ
  have hp : Primrec (fun x : X => x.1) := .fst
  have ho : Primrec (fun x : X => x.2.1) := Primrec.fst.comp .snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp .snd
  have go {f : X → ℕ} (h : Primrec f) := addrPR.comp hp (subPR.comp ho h)
  have g (i : ℕ) := go (.const i)
  have ex (z : Fin 2) := destPR.comp hp ((targetPR z).comp ho)
  apply Primrec.to₂ (f := fun x : X => fieldCode a x.1 x.2.1 x.2.2)
  unfold fieldCode
  dsimp only
  refine Primrec.ite (Primrec.nat_lt.comp hj (Primrec.nat_add.comp (.const 16) (regPR.comp ho)))
    ?_ ((packPR a .stay).comp (addrPR.comp hp (.const (fetch none))))
  refine Primrec.ite (Primrec.eq.comp hj (.const 0))
    ((packPR a .right).comp (go (Primrec.nat_add.comp (regPR.comp ho) (.const 15)))) ?_
  refine Primrec.ite (Primrec.eq.comp hj (.const 1)) ?_ ?_
  · by_cases h : a = leftMarker <;> simp only [h,↓reduceIte]
    · exact (packPR _ .stay).comp (ex 0)
    · exact (packPR _ .left).comp (g 1)
  refine Primrec.ite (Primrec.eq.comp hj (.const 2)) ?_ ?_
  · by_cases h : a = leftMarker <;> simp only [h,↓reduceIte]
    · exact (packPR _ .stay).comp (ex 1)
    · exact (packPR _ .left).comp (g 2)
  refine Primrec.ite (Primrec.eq.comp hj (.const 3))
    ((packPR _ .left).comp (g (5+symbolCode a))) ?_
  refine Primrec.ite (Primrec.eq.comp hj (.const 4)) ((packPR _ .right).comp (g 3)) ?_
  refine Primrec.ite (Primrec.nat_lt.comp hj (.const 10)) ?_ ?_
  · exact Primrec.ite (Primrec.eq.comp hj (.const 5)) ((packPR _ .left).comp (g 1))
      (varPackPR .right (Primrec.nat_sub.comp hj (.const 5)) (g 4))
  refine Primrec.ite (Primrec.nat_lt.comp hj (.const 15)) ?_ ?_
  · by_cases h : a = blank <;> simp only [h,↓reduceIte]
    · exact varPackPR .left (Primrec.nat_sub.comp hj (.const 10)) (g 1)
    · exact varPackPR .right (Primrec.nat_sub.comp hj (.const 10)) (g (10+symbolCode a))
  refine Primrec.ite (Primrec.eq.comp hj (.const 15)) ?_ ?_
  · refine Primrec.ite (Primrec.eq.comp (upPR.comp ho) (.const true))
      ((packPR _ .right).comp (g (10+symbolCode a))) ?_
    by_cases h : a = stroke <;> simp only [h,↓reduceIte]
    · exact (packPR _ .right).comp (g 3)
    · exact (packPR _ .left).comp (g 2)
  · by_cases h : a = separator <;> simp only [h,↓reduceIte]
    · exact (packPR _ .right).comp (go (Primrec.nat_sub.comp hj (.const 1)))
    · exact (packPR _ .right).comp (go hj)

private theorem labelPR (f : Program → Label → ℕ)
    (b : Primrec fun p => f p boot) (m : Primrec fun p => f p mark)
    (s : Primrec fun p => f p scan) (h : Primrec fun p => f p home)
    (fi : Primrec₂ fun p i => f p (fill i))
    (fe : Primrec₂ fun p i => f p (fetch i))
    (su : Primrec₂ fun p (x : Instr × ℕ) => f p (sub x.1 x.2)) : Primrec₂ f := by
  have e : Primrec labelEquiv := Primrec.of_equiv
  have u : Primrec₂ fun p l => f p (labelEquiv.symm l) := by
    apply optPR _ b
    apply optPR _ m
    apply optPR _ s
    apply optPR _ h
    apply sumPR _ fi
    exact sumPR _ fe su
  exact (u.comp₂ Primrec₂.left (e.comp₂ Primrec₂.right)).of_eq
    fun p q => by rw [Equiv.symm_apply_apply]

private theorem rowPR (a : Symbol) : Primrec₂ fun p q => actionCode (row p q a) := by
  apply labelPR
  · exact (packPR a .left).comp (addrPR.comp .id (.const mark))
  · exact (packPR leftMarker .right).comp (addrPR.comp .id (.const scan))
  · by_cases h : a = stroke <;> simp only [row,h,↓reduceIte]
    · exact (packPR stroke .right).comp (addrPR.comp .id (.const scan))
    · exact (packPR a .stay).comp (addrPR.comp .id (fillPR.comp extraPR))
  · by_cases h : a = leftMarker <;> simp only [row,h,↓reduceIte]
    · exact (packPR leftMarker .stay).comp (destPR.comp .id (.const 0))
    · exact (packPR a .left).comp (addrPR.comp .id (.const home))
  · have z := (packPR rightMarker .left).comp (addrPR.comp .id (.const home))
    have s := (packPR separator .right).comp₂ (addrPR.comp₂ Primrec₂.left
      (fillPR.comp₂ Primrec₂.right))
    apply (Primrec.nat_casesOn' z s).of_eq
    intro p i
    cases i <;> rfl
  · apply optPR
    · exact (packPR a .stay).comp (addrPR.comp .id (.const (fetch none)))
    · apply Primrec.to₂ (f := fun x : Program × Instr => actionCode (row x.1 (fetch (some x.2)) a))
      apply (Primrec.ite (Primrec.eq.comp .snd (.const Instr.halt))
        ((packPR a .right).comp (Primrec.list_length.comp (labelsPR.comp .fst)))
        ((packPR a .stay).comp (addrPR.comp .fst (subPR.comp .snd (.const 0))))).of_eq
      rintro ⟨p,_ | _ | _⟩ <;> rfl
  · exact (fieldPR a).of_eq fun p x => fieldCode_eq p a x.1 x.2

private def entries (p : Program) (q : Label) :=
  [blank,stroke,leftMarker,separator,rightMarker].map fun a => actionCode (row p q a)

private theorem entriesPR : Primrec₂ entries := by
  have cons {f : Program → Label → ℕ} {g : Program → Label → List ℕ}
      (hf : Primrec₂ f) (hg : Primrec₂ g) :=
    Primrec.list_cons.comp₂ hf hg
  exact cons (rowPR blank) (cons (rowPR stroke) (cons (rowPR leftMarker)
    (cons (rowPR separator) (cons (rowPR rightMarker) (.const [])))))

private theorem encodePR : Primrec fun p => Tape.encode (compile p) := by
  apply (StringCodes.code_pr.comp (Primrec.list_cons.comp (Primrec.list_length.comp labelsPR)
    (Primrec.list_cons.comp (.const 1) (Primrec.list_cons.comp (addrPR.comp .id (.const boot))
      (Primrec.list_flatMap labelsPR entriesPR))))).of_eq
  intro p
  have h := List.flatMap_map (labels p).get (entries p) (List.finRange (labels p).length)
  rw [List.map_get_finRange] at h
  rw [h]
  rfl

/-- The translation on the paper's numerical codes is primitive recursive,
including the decoding of arbitrary tagged register indices. -/
theorem effective : Effective :=
  encodePR.comp (Primrec.list_map (StringCodes.decode_pr.comp Pair.fstT_pr)
    (decodePR.comp .snd).to₂)

end Numerical
end PC2D1.FND05.TapeEncode
