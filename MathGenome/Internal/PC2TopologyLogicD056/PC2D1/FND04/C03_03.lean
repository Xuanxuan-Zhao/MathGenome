import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProofRep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PAInst
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.C03_03
open Arithmetic HilbertSyntax SyntaxCodes PABase PACollect PARecordExist Graph PARecCodes
  FiniteRecords PAInst Function Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {N : Model} {n : Nat}
local instance : Primcodable std.carrier := inferInstanceAs (Primcodable Nat)
local instance : (lang []).Structure Nat := standard

theorem outside : external :=
  ⟨roundtrip,recognition,SyntaxCodes.operations,agreement,ArithCodes.comparison,
   ArithCodes.substitution,ArithCodes.bound,ProofCheck.components,ProofCheck.checking,
   ProofCheck.decoration,ProofCheck.linearization,ProofCheck.realization,
   ProofCheck.enumeration,Machine.enumerateInputs⟩

def Effective (p : Test n) := ∀ ⦃f g : Fn n⦄, Good f → Good g →
  Good (fun M x => if p M x then f M x else g M x : Fn n)

namespace Effective
variable {p q : Test n}
theorem eq {f g : Fn n} (a : Good f) (b : Good g) :
    Effective (fun M x => f M x = g M x : Test n) :=
  fun _ _ c d => .cond a b c d

theorem and (a : Effective p) (b : Effective q) :
    Effective (fun M x => p M x ∧ q M x : Test n) := by
  intro f g hf hg
  convert a (b hf hg) hg using 1
  funext M x
  by_cases e : p M x <;> simp [e]

theorem or (a : Effective p) (b : Effective q) :
    Effective (fun M x => p M x ∨ q M x : Test n) := by
  intro f g hf hg
  convert a hf (b hf hg) using 1
  funext M x
  by_cases e : p M x <;> simp [e]
end Effective

def runAt {u : Fn 2} (h : Good u) (k : N) :=
  u N ![k,h.asUpdate.hist Fin.elim0 k]

theorem runGood {u : Fn 2} (h : Good u) {f : Fn n} (hf : Good f) :
    Good (fun M x => runAt h (f M x) : Fn n) := by
  have g : Good (fun M x => h.asUpdate.hist (N := M) Fin.elim0 (f M x) : Fn n) := by
    have t := Good.comp h.tableG (a := fun _ => f) (fun _ => hf)
    have e (M : Model) (x : Fin 1 → M) : Fin.init x = (Fin.elim0 : Fin 0 → M) := Subsingleton.elim _ _
    simpa only [PARecCodes.Update.result,e] using t
  convert Good.comp h (a := ![f,fun M x => h.asUpdate.hist (N := M)
    Fin.elim0 (f M x)]) (by intro i; fin_cases i <;> simp [hf,g]) using 1
  funext M x
  unfold runAt
  apply congrArg (u M)
  funext i
  fin_cases i <;> rfl

theorem entryAt {u : Fn 2} (h : Good u) {i k : N} (lt : R i k) :
    PARecCodes.get (h.asUpdate.hist Fin.elim0 k) i = runAt h i := by
  rw [getHistory _ _ lt]
  apply congrArg (u N)
  funext j
  fin_cases j <;> rfl

def numeralRow : Fn 2 := fun _ x =>
  let t := fst (snd (x 0))
  if x 0 = node 1 [] then lit 1 else
  if x 0 = node 2 [t] then PARecCodes.get (x 1) t else lit 0

theorem numeralGood : Good numeralRow := by
  unfold numeralRow node
  simp only [List.foldr_cons,List.foldr_nil]
  exact .cond (.proj _) (.pairG (.const _) (.const _)) (.const _)
    (.cond (.proj _) (.pairG (.const _) (.pairG (.left (.right (.proj _))) (.const _)))
      (.read (.proj _) (.left (.right (.proj _)))) (.const _))

theorem numeralOK : ∀ k : N, runAt numeralGood (digits k) = lit 1 := by
  obtain ⟨a,ha⟩ := Defined.eq (runGood numeralGood (digitsGood (Good.proj (0 : Fin 1)))) (Good.const 1)
  refine ind a 0 (fun _ => Z) _ (fun k => ha N _) ?_ ?_
  · change runAt numeralGood (digits (lit 0 : N)) = _
    rw [digitsZero]
    simp [runAt,numeralRow]
  intro k ih
  change runAt numeralGood (digits (next k)) = _
  rw [digitsSucc]
  have ne : node 2 [digits k] ≠ node 1 [] := diff (by decide)
  have e : fst (snd (node 2 [digits k])) = digits k := by simp [node]
  simp only [runAt,numeralRow,Matrix.cons_val_zero,Matrix.cons_val_one,e,ite_eq_right ne,
    ↓reduceIte]
  rw [entryAt numeralGood (PAInst.smaller 2 [digits k] _ (by simp))]
  exact ih

theorem schemeGood (s : PRScheme n) : Good (fun M => meaning M s : Fn n) :=
  ⟨fun x y => (builds s x y).iff fun M _ => relMeaning M s _ _,
   (PRScheme.evalPR s).of_eq fun x => (relMeaning std s _ _).mp (standardRel s x)⟩

open ProofCheck in
theorem leafScheme (P : List Nat) (s : Presentation) :
    ∃ l : PRScheme 2, ∀ x, l.eval x = 1 ↔ LeafAt P s (x 0) (x 1) := by
  have test : PrimrecPred (fun x : Fin 2 → Nat =>
      validF P (x 1) ∧ leafTest P s.toFlags (tester s.E (x 1) (cert (x 0))) (x 0) (x 1)) :=
    ((recognition P).2.1.comp (coordinate 1)).and
      (leafPR P s.toFlags ((testerPR s.E).comp (coordinate 1)
        (certificatePR.comp (coordinate 0))) (coordinate 0) (coordinate 1))
  obtain ⟨l,hl⟩ := (PRScheme.tuple_iff _).mpr
    (Primrec.ite test (.const (1 : Nat)) (.const 0))
  refine ⟨l,fun x => ?_⟩
  rw [hl]
  simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨_,h,leaf_iff.mpr ?_⟩
    rwa [show form (parse P (x 1)).2 = x 1 from h]
  rintro ⟨a,ha,h⟩
  exact ⟨ha ▸ validForm a,by simpa only [ha] using leaf_iff.mp h⟩


structure Program where
  fn : Fn 2
  good : Good fn

def program (l : PRScheme 2) : Program := ⟨fun M => meaning M l, schemeGood l⟩

def leafValue (l : Program) (d b : N) := l.fn N ![d,b]

def Fast (P : List Nat) (d b : N) :=
  let i := fst (snd d)
  let a := fst (snd (snd d))
  let t := fst (snd (snd (snd d)))
  let c := raw P i t a
  d = node 1 [i,a,t,c] ∧ sortOf P a = lit 2 ∧ runAt numeralGood t = lit 1 ∧
    sortOf P b = lit 2 ∧ b = node 7 [node 8 [i,a],c]

def Accept (P : List Nat) (l : Program) (k r : N) :=
  let b := fst k
  let d := snd k
  let p := fst (snd d)
  let q := fst (snd (snd d))
  k = join b d ∧ (leafValue l d b = lit 1 ∨ Fast P d b ∨
    (d = node 8 [p,q] ∧ fst p = node 7 [fst q,b] ∧
      PARecCodes.get r p = lit 1 ∧ PARecCodes.get r q = lit 1) ∨
    (d = node 9 [p,q] ∧ b = node 8 [p,fst q] ∧ PARecCodes.get r q = lit 1))

def proofRow (P : List Nat) (l : Program) : Fn 2 :=
  fun _ x => if Accept P l (x 0) (x 1) then lit 1 else lit 0

theorem leafGood (l : Program) {d b : Fn n} (hd : Good d) (hb : Good b) :
    Good (fun M x => leafValue l (d M x) (b M x) : Fn n) := by
  convert Good.comp l.good (a := ![d,b]) (by intro i; fin_cases i <;> simp [hd,hb]) using 1
  funext M x
  apply congrArg (l.fn M)
  funext i
  fin_cases i <;> rfl

theorem fastGood (P : List Nat) {d b : Fn n} (hd : Good d) (hb : Good b) :
    Effective (fun M x => Fast P (d M x) (b M x) : Test n) := by
  have i := hd.right.left
  have a := hd.right.right.left
  have t := hd.right.right.right.left
  have c := Defined.sub P i t a
  unfold Fast node
  simp only [List.foldr_cons,List.foldr_nil]
  exact Effective.and (Effective.eq hd (.pairG (.const _) (i.pairG (a.pairG (t.pairG (c.pairG (.const _)))))))
    (Effective.and (Effective.eq (Defined.kind P a) (.const _))
      (Effective.and (Effective.eq (runGood numeralGood t) (.const _))
        (Effective.and (Effective.eq (Defined.kind P hb) (.const _)) (Effective.eq hb (.pairG (.const _) (.pairG (.pairG (.const _) (i.pairG (a.pairG (.const _))))
          (c.pairG (.const _))))))))

theorem proofGood (P : List Nat) (l : Program) : Good (proofRow P l) := by
  have k := Good.proj (0 : Fin 2)
  have r := Good.proj (1 : Fin 2)
  have b := k.left
  have d := k.right
  have p := d.right.left
  have q := d.right.right.left
  suffices e : Effective (fun _ x => Accept P l (x 0) (x 1) : Test 2) from e (.const 1) (.const 0)
  unfold Accept node
  simp only [List.foldr_cons,List.foldr_nil]
  exact Effective.and (Effective.eq k (b.pairG d)) (Effective.or (Effective.eq (leafGood l d b) (.const _)) (Effective.or (fastGood P d b)
    (Effective.or (Effective.and (Effective.eq d (.pairG (.const _) (p.pairG (q.pairG (.const _)))))
      (Effective.and (Effective.eq p.left (.pairG (.const _) (q.left.pairG (b.pairG (.const _)))))
        (Effective.and (Effective.eq (r.read p) (.const _)) (Effective.eq (r.read q) (.const _)))))
      (Effective.and (Effective.eq d (.pairG (.const _) (p.pairG (q.pairG (.const _)))))
        (Effective.and (Effective.eq b (.pairG (.const _) (p.pairG (q.left.pairG (.const _)))))
          (Effective.eq (r.read q) (.const _)))))))

variable (P : List Nat) (l : Program)

def historyAt (k : N) := (proofGood P l).asUpdate.hist Fin.elim0 k
def OK (k b : N) := fst k = b ∧ runAt (proofGood P l) k = lit 1

theorem rowEq (k : N) :
    runAt (proofGood P l) k = lit 1 ↔ Accept P l k (historyAt P l k) := by
  change (if Accept P l k (historyAt P l k) then lit 1 else lit 0) = lit 1 ↔ _
  simp

theorem child {t : Nat} {xs : List N} {x : N} (b : N) (h : x ∈ xs) :
    R x (join b (node t xs)) := by
  rw [joinEq]
  exact shift (PAInst.smaller t xs _ h) (weakR (pairBounds _ _).2)

theorem okLeaf (k b : N) (h : leafValue l k b = lit 1 ∨ Fast P k b) :
    OK P l (join b k) b := by
  refine ⟨jl _ _,(rowEq P l _).mpr ?_⟩
  simp only [Accept,jl,jr]
  exact ⟨trivial,h.elim Or.inl (fun e => .inr (.inl e))⟩

theorem okMP (p q a b : N) (h : OK P l p (node 7 [a,b])) (g : OK P l q a) :
    OK P l (join b (node 8 [p,q])) b := by
  refine ⟨jl _ _,(rowEq P l _).mpr ?_⟩
  simp only [Accept,jl,jr]
  have e : fst (snd (node 8 [p,q])) = p := by simp [node]
  have f : fst (snd (snd (node 8 [p,q]))) = q := by simp [node]
  rw [e,f]
  refine ⟨trivial,.inr (.inr (.inl ⟨rfl,by rw [h.1,g.1],?_,?_⟩))⟩
  · exact (entryAt (proofGood P l) (child b (by simp))).trans h.2
  · exact (entryAt (proofGood P l) (child b (by simp))).trans g.2

theorem okGen (p a i : N) (h : OK P l p a) :
    OK P l (join (node 8 [i,a]) (node 9 [i,p])) (node 8 [i,a]) := by
  refine ⟨jl _ _,(rowEq P l _).mpr ?_⟩
  simp only [Accept,jl,jr]
  have e : fst (snd (node 9 [i,p])) = i := by simp [node]
  have f : fst (snd (snd (node 9 [i,p]))) = p := by simp [node]
  rw [e,f]
  refine ⟨trivial,.inr (.inr (.inr ⟨rfl,by rw [h.1],?_⟩))⟩
  exact (entryAt (proofGood P l) (child _ (by simp))).trans h.2

theorem okInst (i a k : N) (ha : sortOf P a = lit 2) :
    let b := (PAInst.operations P N).U i a k
    let c := node 7 [node 8 [i,a],b]
    OK P l (join c (node 1 [i,a,digits k,b])) c := by
  apply okLeaf
  right
  have ne := nonzero P (Or.inr rfl) ha
  have ht := (preserve P i i (digits k) ⟨(digitClosed P k k).1,fun j => (digitClosed P j k).2⟩ a ne).1.trans ha
  have h := sortNode (P := P) (d := ⟨7,2,2,2⟩) (xs := [node 8 [i,a],raw P i (digits k) a]) (by simp [rules]) rfl
  have u : sortOf P (node 7 [node 8 [i,a],raw P i (digits k) a]) = lit 2 := by
    apply h.trans
    apply ite_eq_left
    simp [ht,sortAll,ha]
  unfold node at u
  simp [Fast,Ops.U,PAInst.operations,guardEq P ne,node,ha,numeralOK]
  exact u


theorem unroll {k b : N} (h : OK P l k b) :
    (∃ d, k = join b d ∧ (leafValue l d b = lit 1 ∨ Fast P d b)) ∨
    (∃ p q, k = join b (node 8 [p,q]) ∧ OK P l p (node 7 [fst q,b]) ∧
       OK P l q (fst q)) ∨
    (∃ i p, k = join b (node 9 [i,p]) ∧ b = node 8 [i,fst p] ∧ OK P l p (fst p)) := by
  obtain ⟨rfl,h⟩ := h
  obtain ⟨e,t⟩ := (rowEq P l _).mp h
  rcases t with g|g|⟨d,f,u,v⟩|⟨d,f,v⟩
  · exact .inl ⟨_,e,.inl g⟩
  · exact .inl ⟨_,e,.inr g⟩
  · have z := e.trans (congrArg (join (fst k)) d)
    refine .inr (.inl ⟨_,_,z,⟨f,?_⟩,rfl,?_⟩)
    · exact (entryAt (proofGood P l) (z.symm ▸ child _ (by simp [node]))).symm.trans u
    · exact (entryAt (proofGood P l) (z.symm ▸ child _ (by simp [node]))).symm.trans v
  · have z := e.trans (congrArg (join (fst k)) d)
    refine .inr (.inr ⟨_,_,z,f,rfl,?_⟩)
    exact (entryAt (proofGood P l) (z.symm ▸ child _ (by simp [node]))).symm.trans v

theorem numCases (t : N) (h : runAt numeralGood t = lit 1) :
    t = node 1 [] ∨ ∃ u, t = node 2 [u] ∧ runAt numeralGood u = lit 1 := by
  change (if t = node 1 [] then lit 1 else if t = node 2 [fst (snd t)] then
    PARecCodes.get (numeralGood.asUpdate.hist Fin.elim0 t) (fst (snd t)) else lit 0) = lit (M := N) 1 at h
  by_cases z : t = node 1 []
  · exact .inl z
  rw [ite_eq_right z] at h
  by_cases e : t = node 2 [fst (snd t)]
  · rw [ite_eq_left e] at h
    refine .inr ⟨_,e,?_⟩
    rw [entryAt numeralGood (show R (fst (snd t)) t by
      exact (congrArg (R (fst (snd t))) e).mpr (PAInst.smaller _ _ _ (by simp)))] at h
    exact h
  · rw [ite_eq_right e] at h
    simp at h

theorem numSound : ∀ t : Nat, runAt numeralGood (N := naturals) t = lit 1 →
    ∃ k : Nat, t = digits (N := naturals) k := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro h
    rcases numCases _ h with e|⟨u,e,h⟩
    · exact ⟨0,e.trans (digitsZero (N := naturals)).symm⟩
    have z : (u : Nat) < node (M := naturals) 2 [u] := by
      rw [nodeStd]
      exact (Pack.smaller [u] u (by simp)).trans (Pack.bounds _ _).2
    obtain ⟨k,g⟩ := ih u (z.trans_eq e.symm) h
    exact ⟨k+1,e.trans ((congrArg (fun w => node (M := naturals) 2 [w]) g).trans
      (digitsSucc (N := naturals) k).symm)⟩

open ProofCheck hiding node
variable {P l} {s : Presentation}

def LeafSpec (P : List Nat) (s : Presentation) (l : Program) :=
  ∀ d b : Nat, leafValue (N := naturals) l d b = lit 1 ↔ LeafAt P s d b

theorem fastSound {d b : Nat} (h : Fast (N := naturals) P d b) : LeafAt P s d b := by
  let i : Nat := fst (N := naturals) (snd (N := naturals) d)
  let a : Nat := fst (N := naturals) (snd (N := naturals) (snd (N := naturals) d))
  let t : Nat := fst (N := naturals) (snd (N := naturals) (snd (N := naturals) (snd (N := naturals) d)))
  obtain ⟨hd,ha,ht,_,hb⟩ := h
  change K P a = 2 at ha
  have fa : ∃ u : Fm P, form u = a := by
    have w := reverseKind P a (by omega)
    rw [ha] at w
    exact (w.resolve_left (by simp)).2
  obtain ⟨u,hu⟩ := fa
  obtain ⟨k,hk⟩ := numSound t ht
  let r : Tm P := numeral k
  have hr : r.varFinset = ∅ := by
    unfold r
    clear r hk
    induction k with
    | zero => simp [numeral,zero]
    | succ k ih => simp [numeral,succ,ih]
  have et : t = term r := hk.trans (digitStd P k)
  have ec : W P i t a = form (u.inst i r) := by
    rw [et,← hu,(formStd P i r u).2.2, (agreement P i r hr).2 u |>.1]
  change d = node (M := naturals) 1 [i,a,t,W P i t a] at hd
  change b = node (M := naturals) 7 [node (M := naturals) 8 [i,a],W P i t a] at hb
  rw [nodeStd,ec,et,← hu] at hd
  rw [nodeStd,nodeStd,ec,← hu] at hb
  refine ⟨(u.all i).imp (u.inst i r),hb.symm,?_⟩
  rw [hd]
  exact .logic (.inst i u r _ rfl)


theorem invertImp (u a : Fm P) (b : Nat) (e : form u = nd 7 [form a,b]) :
    ∃ v : Fm P, form v = b ∧ u = .imp a v := by
  cases u <;> rw [form] at e <;> obtain ⟨t,h⟩ := Pack.injective e <;> try omega
  obtain ⟨i,j⟩ := List.cons.inj (Pack.unique h)
  rw [form_injective i]
  exact ⟨_,(List.cons.inj j).1,rfl⟩

theorem soundTree (hl : LeafSpec P s l) : ∀ k b : Nat, OK (N := naturals) P l k b →
    ∃ a, form a = b ∧ Tree P s.toFlags (tester s.E) k a := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b h
    rcases unroll P l h with ⟨d,e,g⟩|⟨p,q,e,f,g⟩|⟨i,p,e,f,g⟩
    · obtain ⟨a,ha,u⟩ : LeafAt P s d b :=
        g.elim (hl d b).mp fastSound
      rw [joinStd] at e
      subst b
      rw [e]
      exact ⟨_,rfl,.leaf u⟩
    · rw [joinStd,nodeStd] at e
      obtain ⟨a,ha,ga⟩ := ih q ((childBound b 8 [p,q] (by simp)).trans_eq e.symm) _ g
      obtain ⟨u,hu,gu⟩ := ih p ((childBound b 8 [p,q] (by simp)).trans_eq e.symm) _ f
      rw [nodeStd,← ha] at hu
      obtain ⟨v,hv,rfl⟩ := invertImp u a b hu
      rw [e,← hv]
      exact ⟨_,rfl,.mp gu ga⟩
    · rw [joinStd,nodeStd] at e
      obtain ⟨a,ha,ga⟩ := ih p ((childBound b 9 [i,p] (by simp)).trans_eq e.symm) _ g
      rw [nodeStd,← ha] at f
      rw [e,f]
      exact ⟨_,rfl,.gen i ga⟩

theorem completeTree (hl : LeafSpec P s l) {k : Nat} {a : Fm P}
    (h : Tree P s.toFlags (tester s.E) k a) : OK (N := naturals) P l k (form a) := by
  induction h with
  | @leaf d a h =>
    rw [← joinStd]
    exact okLeaf P l _ _ (.inl ((hl _ _).mpr ⟨a,rfl,h⟩))
  | @mp p q a b _ _ ih jh =>
    have u := okMP P l p q (form a) (form b) (N := naturals)
    rw [joinStd,nodeStd,nodeStd] at u
    apply u _ jh
    rwa [form] at ih
  | @gen i p a _ ih =>
    have u := okGen P l p (form a) i (N := naturals) ih
    rw [joinStd,nodeStd,nodeStd] at u
    rw [form]
    exact u


def testFn (P : List Nat) (l : Program) : Fn 2 := fun _ x =>
  if OK P l (x 0) (x 1) then lit 1 else lit 0

theorem testGood (P : List Nat) (l : Program) : Good (testFn P l) := by
  have h : Effective (fun _ x => OK P l (x 0) (x 1) : Test 2) :=
    Effective.and (Effective.eq (.left (.proj 0)) (.proj 1))
      (Effective.eq (runGood (proofGood P l) (.proj 0)) (.const 1))
  exact h (.const _) (.const _)

theorem testStd (hl : LeafSpec P s l) {c : Parts} (hc : ProofCheck.Correct P s.toFlags c)
    (x : Fin 2 → Nat) : testFn P l std x = (V c s.E).eval x := by
  have hx : x = pairArgs (x 0) (x 1) := by funext i; fin_cases i <;> rfl
  have ⟨le,iff⟩ := (checking P s c hc).2 (x 0) (x 1)
  unfold tester at le iff
  rw [← hx] at le iff
  unfold testFn
  split
  · rename_i h
    exact (iff.mpr (soundTree hl _ _ h)).symm
  · rename_i h
    have ne : (V c s.E).eval x ≠ 1 := by
      intro e
      obtain ⟨a,ea,ha⟩ := iff.mp e
      exact h (ea ▸ completeTree hl ha)
    change 0 = _
    omega

open private bit bitSat bitDecides liftGraph argsUpdate from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_02

theorem bitCorrect {d : Code} {v : PRScheme 2} (cg : Coded d.graph v.eval)
    (hg : Describes d.graph (testFn P l)) (hd : Delta0 d.body)
    (e : d.graph = exBlock d.ws d.body) :
    C03_02.Decides 2 (fun x => v.eval x = 1) d.chk ∧
    valid (equivalent d.chk (d.graph.inst 0 (numeral 1))) ∧
    ∀ (M : Model) (ρ : Nat → M), sat ρ d.chk ↔ OK P l (ρ 1) (ρ 2) := by
  have r := liftGraph (ws := d.ws) (fun x y => y = v.eval x) hd (e ▸ cg.2.2.1)
    (by rw [← e]; exact cg.2.2.2.1) (fun _ _ _ a b => a.trans b.symm)
  have h : valid (equivalent (LeastGraph.F d.body d.ws 0) (exBlock d.ws d.body)) := by
    apply C03_02.bridge d.body d.ws 0 hd
    intro M st ne H ρ u w hu hw
    let L : Model := ⟨M,st,ne,⟨H⟩⟩
    rw [← e] at hu hw
    have a := (hg L _).mp hu
    have b := (hg L _).mp hw
    simp only [update_self,update_of_ne (Nat.succ_ne_zero _)] at a b
    exact a.trans b.symm
  rw [← e] at h
  have eq (M : Model) (ρ : Nat → M) :
      sat ρ d.chk ↔ sat (update ρ 0 ((numeral 1 : T).realize ρ)) d.graph :=
    (bitSat (b := d.body) (ws := d.ws) ρ).trans
      ((equivSat _ _ _).mp ((closure _).mp (Hilbert.sound h M M.pa.out) _))
  refine ⟨bitDecides v hd r,validOf _ (fun M ρ => (equivSat _ _ _).mpr
    ((eq M ρ).trans (instn _ _ _ _).symm)),?_⟩
  intro M ρ
  rw [eq,hg M,update_self,Graphs.literal]
  change lit (M := M) 1 = (if OK P l (ρ 1) (ρ 2) then lit 1 else lit 0) ↔ _
  simp

theorem slotEq {u : Fn n} {g : F} (h : Describes g u) (M : Model) (x : Fin n → M) (y : M) :
    sat (slots x y) g ↔ y = u M x := by
  rw [h M]
  simp [slots]

theorem makeConstructors {d : Code} (M : Model)
    (ho : Represents d.syntaxOps (PAInst.operations P M))
    (hl : Describes d.leaf l.fn)
    (eq : ∀ ρ : Nat → M, sat ρ d.chk ↔ OK P l (ρ 1) (ρ 2)) :
    Constructors P d (PAInst.operations P M) := by
  have e (p a : M) : checks d p a ↔ OK P l p a := eq (slots ![p,a] (lit 0))
  refine ⟨ho,modelLaws P M,?_,?_,?_,?_⟩
  · intro p q a b h g
    exact (e _ _).mpr (okMP P l p q a b ((e _ _).mp h) ((e _ _).mp g))
  · intro p a i h
    exact (e _ _).mpr (okGen P l p a i ((e _ _).mp h))
  · intro k a h
    exact (e _ _).mpr (okLeaf P l k a (.inl ((slotEq hl M ![k,a] (lit 1)).mp h).symm))
  · intro i a k ha
    exact (e _ _).mpr (okInst P l i a k ha)


/-- A true standard Σ₁ computation also holds on the corresponding
numerals of any PA model. -/
theorem liftSigma {a : F} (h : Sigma1 a) (ρ : Nat → Nat) (t : TrueInNat a ρ) :
    sat (M := N) (lit ∘ ρ) a := by
  obtain ⟨xs,b,hb,rfl⟩ := h
  induction xs generalizing ρ with
  | nil =>
    have q : Hilbert.Models (Q []) N := fun u hu => N.pa.out u (.inl hu)
    have r := Hilbert.sound ((QFinite.decideQ b hb ρ).1 t) N q (fun _ => Z)
    have z := (subSat _ _ _).mp r
    simpa only [comp_apply,Graphs.literal,comp_def,exBlock,List.foldr_nil] using z
  | cons i xs ih =>
    change sat ρ (.ex i (exBlock xs b)) at t
    obtain ⟨u,hu⟩ := (exn _ _ _).mp t
    apply (exn _ _ _).mpr
    refine ⟨lit u,?_⟩
    have e : update (lit (M := N) ∘ ρ) i (lit u) = lit ∘ update ρ i u := by
      funext j
      by_cases h : j = i <;> simp [h]
    rw [e]
    exact ih _ hu

theorem liftGood {u : Fn n} (h : Good u) (x : Fin n → Nat) :
    u N (lit ∘ x) = lit (u std x) := by
  obtain ⟨a,c,e⟩ := h.graphAs (u std) (fun _ => rfl)
  have t : TrueInNat a (slots x (u std x)) :=
    (slotEq e std x _).mpr rfl
  have k := liftSigma (N := N) c.2.1 _ t
  rw [e N] at k
  simpa [slots,comp_def] using k.symm

theorem liftJoin (x y : Nat) :
    lit (M := N) (Pack.pack x y) = join (lit x) (lit y) := by
  have e := liftGood (N := N) ((Good.proj (0 : Fin 2)).pairG (.proj 1)) ![x,y]
  change join (lit x) (lit y) = lit (M := N) (join (M := naturals) x y) at e
  rw [joinStd] at e
  exact e.symm

theorem liftForm (a : Fm P) : sortOf P (lit (M := N) (form a)) = lit 2 := by
  have e := liftGood (N := N) (Defined.kind P (Good.proj (0 : Fin 1))) ![form a]
  change sortOf P (lit (M := N) (form a)) = lit (K P (form a)) at e
  rwa [(formStd P 0 zero a).1] at e

theorem start (hl : LeafSpec P s l) {k : Nat} {a : Fm P}
    (h : Tree P s.toFlags (tester s.E) k a) :
    OK (N := N) P l (lit k) (lit (form a)) := by
  have e := liftGood (N := N) (testGood P l) ![k,form a]
  have iff (M : Model) (x : Fin 2 → M) : testFn P l M x = lit 1 ↔ OK P l (x 0) (x 1) := by
    unfold testFn
    simp
  apply (iff N (lit ∘ ![k,form a])).mp
  exact e.trans (congrArg lit (show (testFn P l std ![k,form a] : Nat) = (1 : Nat) from
    (iff std ![k,form a]).mpr (completeTree hl h)))

def wrap (xs : List (Nat × Fin n)) (b : N) : N :=
  xs.foldr (fun z c => node 8 [lit z.1,c]) b

theorem wrapLit (xs : List (Nat × Fin n)) (a : Fm P) :
    lit (M := N) (form (allBlock (xs.map Prod.fst) a)) = wrap xs (lit (form a)) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change lit (M := N) (form (.all z.1 (allBlock (xs.map Prod.fst) a))) =
      node 8 [lit z.1, wrap xs (lit (form a))]
    rw [form]
    simp only [Pack.payload,List.foldr_cons,List.foldr_nil,liftJoin,ih,node]

theorem wrapKind (xs : List (Nat × Fin n)) {b : N} (h : sortOf P b = lit 2) :
    sortOf P (wrap xs b) = lit 2 := by
  induction xs with
  | nil => exact h
  | cons z xs ih =>
    change sortOf P (node 8 [lit z.1,wrap xs b]) = _
    rw [sortAll,ite_eq_left ih]

theorem wrapSub (xs : List (Nat × Fin n)) (i : Nat) (hi : i ∉ xs.map Prod.fst)
    (r b : N) : raw P (lit i) r (wrap xs b) = wrap xs (raw P (lit i) r b) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hi
    change raw P (lit i) r (node 8 [lit z.1,wrap xs b]) =
      node 8 [lit z.1,wrap xs (raw P (lit i) r b)]
    rw [rawAll,ite_eq_right (mt (litInj (N := N)).eq_iff.mp hi.1),ih hi.2]


theorem wrapGood (xs : List (Nat × Fin n)) {b : Fn n} (hb : Good b) :
    Good (fun M x => wrap xs (b M x) : Fn n) := by
  induction xs with
  | nil => exact hb
  | cons z xs ih =>
    exact .pairG (.const 8) (.pairG (.const z.1) (.pairG ih (.const 0)))

def attach (i a t b p : N) :=
  let c := node 7 [node 8 [i,a],b]
  join b (node 8 [join c (node 1 [i,a,t,b]),p])

theorem attachGood {i a t b p : Fn n} (hi : Good i) (ha : Good a) (ht : Good t)
    (hb : Good b) (hp : Good p) :
    Good (fun M x => attach (i M x) (a M x) (t M x) (b M x) (p M x) : Fn n) := by
  have u := (Good.const 8).pairG (hi.pairG (ha.pairG (.const 0)))
  have c := (Good.const 7).pairG (u.pairG (hb.pairG (.const 0)))
  have d := (Good.const 1).pairG (hi.pairG (ha.pairG (ht.pairG (hb.pairG (.const 0)))))
  exact hb.pairG (.pairG (.const 8) ((c.pairG d).pairG (hp.pairG (.const 0))))

theorem attachOK {i a k p : N} (ha : sortOf P a = lit 2)
    (hp : OK P l p (node 8 [i,a])) :
    let b := raw P i (digits k) a
    OK P l (attach i a (digits k) b p) b := by
  have h := okInst P l i a k ha
  simp only [Ops.U,PAInst.operations,guardEq P (nonzero P (Or.inr rfl) ha)] at h
  exact okMP P l _ _ _ _ h hp

theorem compileTemplate (xs : List (Nat × Fin n)) (hd : (xs.map Prod.fst).Nodup)
    {b p : Fn n} (hb : Good b) (hp : Good p)
    (wf : ∀ M x, sortOf P (b M x) = lit 2)
    (pr : ∀ M x, OK P l (p M x) (wrap xs (b M x))) :
    ∃ q : Fn n, Good q ∧ ∀ M x, OK P l (q M x)
      ((PAInst.operations P M).instances (b M x) (xs.map fun z => (lit z.1,x z.2))) := by
  induction xs generalizing b p with
  | nil => exact ⟨p,hp,pr⟩
  | cons z xs ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    let t : Fn n := fun _ x => digits (x z.2)
    let b' : Fn n := fun M x => raw P (lit z.1) (t M x) (b M x)
    have ht : Good t := digitsGood (.proj _)
    have hb' : Good b' := Defined.sub P (.const _) ht hb
    have wf' (M : Model) (x : Fin n → M) : sortOf P (b' M x) = lit 2 := by
      have h := (closedEq P _).mp ((modelLaws P M).numerals (x z.2))
      exact (preserve P (lit z.1) (lit 0) _ h _ (nonzero P (Or.inr rfl) (wf M x))).1.trans (wf M x)
    have g := attachGood (.const z.1) (wrapGood xs hb) ht (wrapGood xs hb') hp
    obtain ⟨q,hq,k⟩ := ih hd.2 hb' g wf' (by
      intro M x
      have w := attachOK (k := x z.2) (i := lit z.1) (wrapKind xs (wf M x)) (pr M x)
      dsimp only at w
      rw [wrapSub xs z.1 hd.1] at w
      exact w)
    refine ⟨q,hq,fun M x => ?_⟩
    simp only [Ops.instances,List.map_cons,List.foldl_cons,Ops.U,PAInst.operations,
      guardEq P (nonzero P (Or.inr rfl) (wf M x))]
    exact k M x

theorem templateProof {d : Code} (hl : LeafSpec P s l)
    (co : ∀ M : Model, Constructors P d (PAInst.operations P M))
    (eq : ∀ (M : Model) (ρ : Nat → M), sat ρ d.chk ↔ OK P l (ρ 1) (ρ 2)) :
    templates P s d := by
  intro n xs nd a p h
  obtain ⟨q,hq,r⟩ := compileTemplate (P := P) (l := l) xs nd (Good.const (form a))
    (Good.const p) (fun _ _ => liftForm a) (by
      intro M x
      rw [← wrapLit]
      exact start hl h)
  obtain ⟨g,c,e⟩ := hq.graphAs (q std) (fun _ => rfl)
  refine ⟨_,g,c,?_⟩
  intro N st ne pa
  let M : Model := ⟨N,st,ne,⟨pa⟩⟩
  refine ⟨_,co M,?_⟩
  intro x y hy
  have ey := (slotEq e M x y).mp hy
  subst y
  exact (eq M (slots ![q M x,_] (lit 0))).mpr (r M x)


theorem verifyGraph (hl : LeafSpec P s l) {c : Parts} {g b : F} {ws : List Nat}
    (hc : ProofCheck.Correct P s.toFlags c) (cg : Coded g (ProofCheck.V c s.E).eval)
    (dg : Describes g (testFn P l)) (hb : Delta0 b) (eb : g = exBlock ws b) :
    ∃ d, Verified P s d ∧ (∀ (M : Model) (ρ : Nat → M),
      sat ρ d.chk ↔ OK P l (ρ 1) (ρ 2)) ∧ d.graph = g ∧ d.ws = ws ∧ d.body = b := by
  obtain ⟨leaf,cl,dl⟩ := l.good.graphAs (l.fn std) (fun _ => rfl)
  obtain ⟨ops,st,sem⟩ := graphsExist P
  let d : Code := ⟨g,ws,b,leaf,ops⟩
  obtain ⟨dec,eq,ok⟩ := bitCorrect (d := d) cg dg hb eb
  have co (M : Model) : Constructors P d (PAInst.operations P M) :=
    makeConstructors M (sem M) dl (ok M)
  refine ⟨d,⟨?_,?_,?_,templateProof hl co ok⟩,ok,rfl,rfl,rfl⟩
  have leafCorrect (x : Fin 2 → Nat) : l.fn std x = (1 : Nat) ↔ LeafAt P s (x 0) (x 1) := by
    have ex : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun w => l.fn std w = (1 : Nat)) ex).to_iff.trans (hl _ _)
  · refine ⟨st,Graphs.internal sem,⟨_,cl,leafCorrect⟩,c,hc,cg,hb,eb,dec,eq,?_⟩
    have tree (ρ : Nat → Nat) : TrueInNat d.chk ρ ↔
        ∃ a, form a = ρ 2 ∧ Tree P s.toFlags (tester s.E) (ρ 1) a := by
      apply (ok std ρ).trans
      refine ⟨soundTree hl _ _,?_⟩
      rintro ⟨a,ha,h⟩
      rw [← ha]
      exact completeTree hl h
    refine ⟨tree,?_,?_,?_⟩
    · obtain ⟨is,u,hu,e⟩ := dec.1
      unfold Code.thm
      rw [e]
      exact ⟨1::is,u,hu,rfl⟩
    · intro i hi
      obtain ⟨ne,mem⟩ := (fvEx _ _ _).mp hi
      obtain ⟨lo,up⟩ := dec.2.1 i mem
      omega
    · intro ρ
      change sat ρ (.ex 1 d.chk) ↔ _
      rw [exn]
      change (∃ p, TrueInNat d.chk (update ρ 1 p)) ↔ _
      simp only [tree,update_self,update_of_ne (by decide : (2 : Nat) ≠ 1),
        ← decoration P s.toFlags (tester s.E)]
      exact ⟨fun ⟨p,a,e,h⟩ => ⟨a,e,p,h⟩,fun ⟨a,e,p,h⟩ => ⟨p,a,e,h⟩⟩
  · intro M st ne pa
    exact ⟨_,co ⟨M,st,ne,⟨pa⟩⟩⟩
  · intro a h
    exact validOf a (fun M => h M M.pa.out _ (co M))


theorem verifyLeaf (hl : LeafSpec P s l) :
    ∃ d, Verified P s d ∧ ∀ (M : Model) (ρ : Nat → M),
      sat ρ d.chk ↔ OK P l (ρ 1) (ρ 2) := by
  let c := ProofRep.fixed.parts P s.toFlags
  have hc : ProofCheck.Correct P s.toFlags c := ProofRep.fixed_good.2.2.2.1 P s.toFlags
  obtain ⟨g,cg,dg⟩ := (testGood P l).graphAs (V c s.E).eval (testStd hl hc)
  obtain ⟨ws,b,hb,eb⟩ := cg.2.1
  obtain ⟨d,h,ok,_⟩ := verifyGraph hl hc cg dg hb eb
  exact ⟨d,h,ok⟩

def IsSentence (P : List Nat) (b : Nat) :=
  validF P b ∧ (parse P b).2.fv = ∅

theorem sentenceProgram (P : List Nat) :
    ∃ u : Program, ∀ b : Nat, leafValue (N := naturals) u b b = lit 1 ↔ IsSentence P b := by
  have r : PrimrecPred (fun x : Fin 2 → Nat => IsSentence P (x 0)) :=
    (((recognition P).2.1).and (sentencePR P)).comp (coordinate 0)
  obtain ⟨l,hl⟩ := (PRScheme.tuple_iff _).mpr (Primrec.ite r (.const (1 : Nat)) (.const 0))
  refine ⟨program l,fun b => ?_⟩
  have e := (relMeaning naturals l ![b,b] _).mp (standardRel l ![b,b])
  apply (congrArg (· = lit (M := naturals) 1) e.symm).to_iff.trans
  change l.eval ![b,b] = (1 : Nat) ↔ _
  rw [hl]
  by_cases h : IsSentence P b <;> simp [h]

theorem extraIff {b w : Nat} :
    LeafAt P s (dataCode 7 [w]) b ↔ IsSentence P b ∧ tester s.E b w = 1 := by
  rw [LeafAt,cert_eq]
  constructor
  · rintro ⟨a,rfl,h⟩
    have z := leaf_iff.mp h
    have no (i : Nat) (hi : i ≠ 7) (xs : List Nat) : dataCode 7 [w] ≠ dataCode i xs :=
      fun e => hi (Pack.injective e).1.symm
    simp only [leafTest,L0,L1,L2,L3,L4,L5,L6,L7,
      no 0 (by decide),no 1 (by decide),no 2 (by decide),no 3 (by decide),
      no 4 (by decide),no 5 (by decide),no 6 (by decide),false_and,and_false,false_or] at z
    exact ⟨⟨validForm _,z.2.2⟩,z.2.1⟩
  · rintro ⟨⟨h,f⟩,e⟩
    exact ⟨_,h,.extra ⟨_,f⟩ w e⟩

def gate (base sen e : Program) : Fn 2 := fun _ x =>
  let d := x 0
  let b := x 1
  let w := fst (snd d)
  if d = node 7 [w] then
    if leafValue sen b b = lit 1 then leafValue e b w else lit 0
  else leafValue base d b

theorem gateGood (base sen e : Program) : Good (gate base sen e) := by
  have d := Good.proj (0 : Fin 2)
  have b := Good.proj (1 : Fin 2)
  have w := d.right.left
  exact d.cond (.pairG (.const 7) (w.pairG (.const 0)))
    ((leafGood sen b b).cond (.const 1) (leafGood e b w) (.const 0)) (leafGood base d b)

def gated (base sen e : Program) : Program := ⟨_,gateGood base sen e⟩

theorem gateEq (base sen e : Program) (d b : N) :
    leafValue (gated base sen e) d b = lit 1 ↔
    (if d = node 7 [fst (snd d)] then
      leafValue sen b b = lit 1 ∧ leafValue e b (fst (snd d)) = lit 1
    else leafValue base d b = lit 1) := by
  change (if d = node 7 [fst (snd d)] then
    if leafValue sen b b = lit 1 then leafValue e b (fst (snd d)) else lit 0
    else leafValue base d b) = lit 1 ↔ _
  by_cases h : d = node 7 [fst (snd d)]
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases t : leafValue sen b b = lit 1 <;> simp [t]
  rw [ite_eq_right h,ite_eq_right h]

theorem gateSpec {base sen e : Program} (hb : LeafSpec P s base)
    (hs : ∀ b : Nat, leafValue (N := naturals) sen b b = lit 1 ↔ IsSentence P b)
    (he : ∀ x, e.fn std x = s.E.eval x) : LeafSpec P s (gated base sen e) := by
  intro d b
  rw [gateEq]
  by_cases h : d = node (M := naturals) 7 [fst (N := naturals) (snd (N := naturals) d)]
  · rw [ite_eq_left h,hs]
    let w := fst (N := naturals) (snd (N := naturals) d)
    have k : d = dataCode 7 [w] := h.trans (nodeStd _ _)
    exact (and_congr_right (fun _ =>
      (congrArg (· = (1 : Nat)) (he ![b,w])).to_iff)).trans
      (extraIff.symm.trans (congrArg (fun j => LeafAt P s j b) k.symm).to_iff)
  · rw [ite_eq_right h,hb]


theorem extraRow (P : List Nat) (l : Program) (w b : N) :
    OK P l (join b (node 7 [w])) b ↔ leafValue l (node 7 [w]) b = lit 1 := by
  refine ⟨fun h => ?_,fun h => okLeaf P l _ _ (.inl h)⟩
  have r := (rowEq P l _).mp h.2
  simp only [Accept,jl,jr] at r
  rcases r.2 with e|e|e|e
  · exact e
  · exact (diff (by decide : 7 ≠ 1) e.1).elim
  · exact (diff (by decide : 7 ≠ 8) e.1).elim
  · exact (diff (by decide : 7 ≠ 9) e.1).elim

/-- The graph for a supplied certificate computation is used directly
inside the proof table. This permits composition with earlier checkers. -/
theorem verifyWith (P : List Nat) (s : Presentation) (e : Program)
    (he : ∀ x, e.fn std x = s.E.eval x) :
    ∃ (d : Code) (u : Program), Verified P s d ∧
      (∀ (M : Model) (ρ : Nat → M), sat ρ d.chk ↔ u.fn M ![ρ 1,ρ 2] = lit 1) ∧
      (∀ x, u.fn std x = (ProofRep.checker ProofRep.fixed P s).eval x) ∧
      ∀ g, Describes g e.fn → Extra P d g := by
  obtain ⟨v,hv⟩ := leafScheme P s
  have hb : LeafSpec P s (program v) := by
    intro k b
    have a := (relMeaning naturals v ![k,b] _).mp (standardRel v ![k,b])
    exact (congrArg (· = lit (M := naturals) 1) a.symm).to_iff.trans (hv ![k,b])
  obtain ⟨sen,hs⟩ := sentenceProgram P
  let l := gated (program v) sen e
  have hl : LeafSpec P s l := gateSpec hb hs he
  obtain ⟨d,vd,ok⟩ := verifyLeaf hl
  refine ⟨d,⟨_,testGood P l⟩,vd,?_,testStd hl (ProofRep.fixed_good.2.2.2.1 P s.toFlags),?_⟩
  · intro M ρ
    apply (ok M ρ).trans
    change OK P l (ρ 1) (ρ 2) ↔ testFn P l M ![ρ 1,ρ 2] = lit 1
    have t (x : Fin 2 → M) : testFn P l M x = lit 1 ↔ OK P l (x 0) (x 1) := by
      unfold testFn
      simp
    exact (t ![ρ 1,ρ 2]).symm
  intro g eg N st ne pa a w
  let M : Model := ⟨N,st,ne,⟨pa⟩⟩
  let b := form a.val
  have se := (hs b).mpr ⟨validForm _,by rw [parseF,a.property]⟩
  have sn : leafValue (N := M) sen (lit b) (lit b) = lit 1 := by
    have r := liftGood (N := M) (leafGood sen (Good.proj (0 : Fin 1)) (.proj 0)) ![b]
    exact r.trans (congrArg (lit (M := M)) (show leafValue (N := naturals) sen b b = (1 : Nat) from se))
  apply (ok M (slots ![join (lit b) (node 7 [w]),lit b] (lit 0))).trans
  change OK (N := M) P l (join (lit b) (node 7 [w])) (lit b) ↔
    sat (slots ![lit b,w] (lit (M := M) 1)) g
  unfold l
  rw [extraRow,gateEq,slotEq eg M]
  have j : fst (N := M) (snd (N := M) (node 7 [w])) = w := by simp [node]
  rw [j,ite_eq_left rfl,and_iff_right sn]
  exact eq_comm


namespace Uniform
variable {m : Nat}
def Real (f : Fn n) := ∃ a : PRScheme n, ∀ M : Model, ∀ x, meaning M a x = f M x
def val (s : PRScheme n) : Fn n := fun M => meaning M s

theorem compVal (s : PRScheme m) (a : Fin m → PRScheme n) (x : Fin n → N) :
    meaning N (.comp s a) x = meaning N s (fun i => meaning N (a i) x) := by
  symm
  apply (relMeaning _ _ _ _).mp
  rw [Graph.Rel]
  exact ⟨_,fun i => (relMeaning _ _ _ _).mpr rfl,(relMeaning _ _ _ _).mpr rfl⟩

theorem baseVal (g : PRScheme n) (h : PRScheme (n+2)) (x : Fin n → N) :
    meaning N (.prec g h) (Fin.snoc x Z) = meaning N g x := by
  symm
  rw [← relMeaning,Graph.base,relMeaning]

theorem stepVal (g : PRScheme n) (h : PRScheme (n+2)) (x : Fin n → N) (j : N) :
    meaning N (.prec g h) (Fin.snoc x (S j)) =
    meaning N h (Fin.snoc (Fin.snoc x j) (meaning N (.prec g h) (Fin.snoc x j))) := by
  symm
  rw [← relMeaning,Graph.step]
  exact ⟨_,(relMeaning _ _ _ _).mpr rfl,(relMeaning _ _ _ _).mpr rfl⟩

namespace Real
variable {f g h k : Fn n}
theorem good (hf : Real f) : Good f := by
  obtain ⟨s,e⟩ := hf
  rw [show f = val s from funext fun M => funext fun x => (e M x).symm]
  exact schemeGood s

theorem stdEq {s : PRScheme n} (e : ∀ M : Model, ∀ x, meaning M s x = f M x) (x) :
    s.eval x = f std x := ((relMeaning std s x _).mp (standardRel s x)).trans (e _ _)

theorem proj (i : Fin n) : Real (fun _ x => x i : Fn n) := by
  refine ⟨.proj i,fun M x => ?_⟩
  symm
  rw [← relMeaning,Graph.Rel]

theorem comp {u : Fn m} (hu : Real u) {a : Fin m → Fn n} (ha : ∀ i, Real (a i)) :
    Real (fun M x => u M (fun i => a i M x) : Fn n) := by
  obtain ⟨s,e⟩ := hu
  choose t ht using ha
  exact ⟨.comp s t,fun M x => by simp only [compVal,e,ht]⟩

theorem succ (hf : Real f) : Real (fun M x => S (f M x) : Fn n) := by
  obtain ⟨s,e⟩ := hf
  refine ⟨.comp .succ (fun _ => s),fun M x => ?_⟩
  rw [compVal,e]
  symm
  rw [← relMeaning,Graph.Rel]

theorem const (j : Nat) : Real (fun _ _ => lit j : Fn n) := by
  induction j with
  | zero =>
    refine ⟨.zero,fun M x => ?_⟩
    symm
    rw [← relMeaning,Graph.Rel]; rfl
  | succ j ih => exact ih.succ

theorem bin (u : (M : Model) → M → M → M)
    (hu : Real (fun M x => u M (x 0) (x 1) : Fn 2)) (hf : Real f) (hg : Real g) :
    Real (fun M x => u M (f M x) (g M x) : Fn n) :=
  hu.comp (a := ![f,g]) (by intro i; fin_cases i <;> simp [hf,hg])

theorem binaryRec (u : (M : Model) → M → M → M)
    (hu : Good (fun M x => u M (x 0) (x 1) : Fn 2))
    {b : Fn 1} {t : Fn 3} (hb : Real b) (ht : Real t)
    (hz : ∀ (M : Model) (a : M), u M a Z = b M ![a])
    (hs : ∀ (M : Model) (a j : M), u M a (S j) = t M ![a,j,u M a j]) :
    Real (fun M x => u M (x 0) (x 1) : Fn 2) := by
  obtain ⟨g,eg⟩ := hb
  obtain ⟨h,eh⟩ := ht
  let s := PRScheme.prec g h
  refine ⟨s,fun M x => ?_⟩
  let a := x 0
  obtain ⟨r,hr⟩ := Defined.eq (schemeGood s) hu
  have eq : ∀ j : M, meaning M s (Fin.snoc ![a] j) = u M a j := by
    refine ind r 1 (fun _ => a) _ (fun j => ?_) ?_ ?_
    · rw [hr]
      have e : (fun i : Fin 2 => update (fun _ => a) 1 j i.val) = Fin.snoc ![a] j := by
        funext i; fin_cases i <;> rfl
      rw [e]; rfl
    · rw [show s = .prec g h from rfl,baseVal,eg,hz]
    · intro j ih
      unfold s at *
      rw [stepVal,ih,eh,hs]
      congr 1
      funext i; fin_cases i <;> rfl
  rw [show x = Fin.snoc ![a] (x 1) by funext i; fin_cases i <;> rfl]
  exact eq _
end Real


namespace Real
variable {f g h k : Fn n}
theorem add (hf : Real f) (hg : Real g) : Real (fun M x => A (f M x) (g M x) : Fn n) := by
  refine bin (fun _ => A) (binaryRec _ ?_ (proj 0) (succ (proj 2)) (fun _ => az) (fun _ => asu)) hf hg
  exact ⟨fun x y => ⟨_,.bounded (.equal y (Arithmetic.add (x 0) (x 1))),
    fun M ρ => by rw [eqn,ea]; rfl⟩, Primrec.nat_add.comp (Good.proj 0).pr (Good.proj 1).pr⟩
theorem mul (hf : Real f) (hg : Real g) : Real (fun M x => B (f M x) (g M x) : Fn n) := by
  refine bin (fun _ => B) (binaryRec _ ?_ (const 0) (add (proj 2) (proj 0)) (fun _ => bz) (fun _ => bsu)) hf hg
  exact ⟨fun x y => ⟨_,.bounded (.equal y (Arithmetic.mul (x 0) (x 1))),
    fun M ρ => by rw [eqn,eb]; rfl⟩, Primrec.nat_mul.comp (Good.proj 0).pr (Good.proj 1).pr⟩
theorem pairG (hf : Real f) (hg : Real g) : Real (fun M x => join (f M x) (g M x) : Fn n) := by
  simp only [joinEq,pk]
  exact (((hf.add hg).mul (hf.add hg)).add hf).succ

theorem loop {b : Fn n} {t : Fn (n+2)} (hb : Real b) (ht : Real t) :
    ∃ u : Fn (n+1), Real u ∧
    (∀ (M : Model) x, u M (Fin.snoc x Z) = b M x) ∧
    ∀ (M : Model) x j, u M (Fin.snoc x (S j)) =
      t M (Fin.snoc (Fin.snoc x j) (u M (Fin.snoc x j))) := by
  obtain ⟨a,ea⟩ := hb
  obtain ⟨c,ec⟩ := ht
  exact ⟨val (.prec a c),⟨_,fun _ _ => rfl⟩,fun M x => (baseVal a c x).trans (ea _ _),
    fun M x j => (stepVal a c x j).trans (ec _ _)⟩

theorem ifZ (hf : Real f) (hh : Real h) (hk : Real k) :
    Real (fun M x => if f M x = Z then h M x else k M x : Fn n) := by
  obtain ⟨u,hu,hz,hs⟩ := loop (proj (0 : Fin 2)) (proj 1)
  convert hu.comp (a := ![h,k,f]) (by intro i; fin_cases i <;> simp [hf,hh,hk]) using 1
  funext M x
  have e : (fun i => ![h,k,f] i M x) = Fin.snoc ![h M x,k M x] (f M x) := by
    funext i; fin_cases i <;> rfl
  rw [e]
  split
  next a => rw [a,hz]; rfl
  next a => obtain ⟨j,hj⟩ := PABase.pred _ a; rw [hj,hs]; rfl

def subS : PRScheme 2 := .prec (.proj 0)
  (.comp (.prec (.zero (n := 0)) (.proj 0)) (fun _ => .proj 2))
def minus (a b : N) := meaning N subS (Fin.snoc ![a] b)
theorem sub (hf : Real f) (hg : Real g) : Real (fun M x => minus (f M x) (g M x) : Fn n) := by
  apply bin (fun _ => minus) _ hf hg
  refine ⟨subS,fun M x => congrArg (meaning M subS) ?_⟩
  funext i; fin_cases i <;> rfl
theorem subZ (a : N) : minus a (Z : N) = a := by
  rw [minus,subS,baseVal]
  symm
  rw [← relMeaning,Graph.Rel]; rfl
theorem subS' (a b : N) : minus a (S b) = previous (minus a b) := by
  unfold minus subS previous
  rw [stepVal,compVal]
  apply congrArg (meaning N _)
  funext i
  rw [show i = Fin.last 0 by fin_cases i; rfl,Fin.snoc_last]
  symm
  rw [← relMeaning,Graph.Rel]; rfl

theorem subBoth (a : N) : ∀ b : N, minus (S a) (S b) = minus a b := by
  have x := proj (0 : Fin 2)
  have y := proj (1 : Fin 2)
  obtain ⟨r,hr⟩ := Defined.eq (x.succ.sub y.succ).good (x.sub y).good
  refine ind r 1 (fun _ => a) _ (fun j => hr _ _) ?_ ?_
  · rw [subS',subZ,subZ]; exact prevNext _
  intro j ih
  rw [subS',ih,← subS']
theorem subAdd (a : N) : ∀ b : N, minus (A a b) b = a := by
  have x := proj (0 : Fin 2)
  have y := proj (1 : Fin 2)
  obtain ⟨r,hr⟩ := Defined.eq (((x.add y).sub y).good) x.good
  refine ind r 1 (fun _ => a) _ (fun j => hr _ _) ?_ ?_
  · rw [az,subZ]
  intro j ih
  rw [asu,subBoth,ih]
theorem eqSub (a b : N) : a = b ↔ minus a b = Z ∧ minus b a = Z := by
  constructor
  · rintro rfl
    have e := subAdd (Z : N) a
    rw [za] at e
    exact ⟨e,e⟩
  rintro ⟨u,v⟩
  rcases totalD a b with ⟨c,rfl⟩|⟨c,rfl⟩
  · rw [subAdd] at v; rw [v,za]
  · rw [subAdd] at u; rw [u,za]
theorem cond (hf : Real f) (hg : Real g) (hh : Real h) (hk : Real k) :
    Real (fun M x => if f M x = g M x then h M x else k M x : Fn n) := by
  convert (hf.sub hg).ifZ ((hg.sub hf).ifZ hh hk) hk using 1
  funext M x
  simp only [eqSub (f M x) (g M x),ite_and]
end Real


namespace Real
variable {f g h k : Fn n}

theorem stable {u : Fn (n+1)} (hu : Real u) (x : Fin n → N) (i y : N)
    (hi : u N (Fin.snoc x i) = y)
    (hs : ∀ j : N, u N (Fin.snoc x j) = y → u N (Fin.snoc x (S j)) = y)
    {k : N} (hk : D i k) : u N (Fin.snoc x k) = y := by
  let a : Fin n → Fn (n+3) := fun j M z => z ⟨j.val+3,by omega⟩
  let b : Fn (n+3) := fun _ z => A (z 0) (z 1)
  have hb : Real b := add (proj _) (proj _)
  have hc := hu.comp (a := Fin.snoc a b) (by
    intro j
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hb
    | cast j => rw [Fin.snoc_castSucc]; exact proj _)
  obtain ⟨r,hr⟩ := Defined.eq hc.good (Good.proj 2)
  let ρ : Nat → N := fun j => if j = 1 then i else if j = 2 then y else
    if h : j-3 < n then x ⟨j-3,h⟩ else Z
  obtain ⟨d,rfl⟩ := hk
  refine ind r 0 ρ (fun d => u N (Fin.snoc x (A d i)) = y) (fun j => ?_) ?_ ?_ d
  · rw [hr]
    have e : (fun l => Fin.snoc (α := fun _ => Fn (n+3)) a b l N (fun t => update ρ 0 j t.val)) =
        Fin.snoc x (A j i) := by
      funext l
      cases l using Fin.lastCases with
      | last => rw [Fin.snoc_last,Fin.snoc_last]; rfl
      | cast l =>
        rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
        simp [a,ρ,Function.update,show l.val + 3 ≠ 1 by omega,show l.val + 3 ≠ 2 by omega]
    simp only []; rw [e]; rfl
  · rwa [za]
  intro z hz
  rw [sa]
  exact hs _ hz

def field (w : Bool) (x y : N) := if w then x else y
theorem fields (w : Bool) :
    Real (fun _ x => field w (fst (x 0)) (snd (x 0)) : Fn 1) := by
  let t : Fn 5 := fun _ x =>
    if join (x 1) (x 3) = x 0 then field w (x 1) (x 3) else x 4
  have ht : Real t := cond (pairG (proj _) (proj _)) (proj _)
    (by cases w <;> exact proj _) (proj _)
  obtain ⟨u,hu,hz,hs⟩ := loop (proj (2 : Fin 3)) ht
  have row (M : Model) (r a z j : M) :
      u M (Fin.snoc ![r,a,z] (S j)) =
      if join a j = r then field w a j else u M (Fin.snoc ![r,a,z] j) := hs _ _ _
  let step : Fn 3 := fun M x => u M (Fin.snoc ![x 0,x 1,x 2] (x 0))
  have ht' : Real step := by
    convert hu.comp (a := (![fun _ x => x 0,fun _ x => x 1,fun _ x => x 2,fun _ x => x 0] : Fin 4 → Fn 3))
      (by intro i; fin_cases i <;> exact proj _) using 1
    funext M x
    apply congrArg (u M)
    funext i; fin_cases i <;> rfl
  obtain ⟨v,hv,vz,vs⟩ := loop (const (n := 1) 0) ht'
  convert hv.comp (a := fun _ => (fun _ x => x 0 : Fn 1)) (fun _ => proj _) using 1
  funext M x
  let r := x 0
  have col (j : M) : v M (Fin.snoc ![r] (S j)) =
      u M (Fin.snoc ![r,j,v M (Fin.snoc ![r] j)] r) := vs _ _ _
  rw [show (fun _ : Fin 2 => x 0) = Fin.snoc ![r] r by funext i; fin_cases i <;> rfl]
  change field w (fst r) (snd r) = v M (Fin.snoc ![r] r)
  symm
  have keep (a z : M) (h : ∀ b : M, join a b = r → field w a b = z) :
      u M (Fin.snoc ![r,a,z] r) = z := by
    refine stable hu _ Z _ (hz _ _) ?_ (botD _)
    intro j ih
    rw [row,ih]
    split
    · exact h _ ‹_›
    · rfl
  by_cases e : ∃ a b : M, join a b = r
  · obtain ⟨a,b,hab⟩ := e
    have bounds := pairBounds a b
    rw [← joinEq,hab] at bounds
    have same (c d : M) (h : join c d = r) : field w c d = field w (fst r) (snd r) := by
      rw [← h,jl,jr]
    refine stable hv _ (S a) _ ?_ ?_ bounds.1
    · rw [col]
      refine stable hu _ (S b) _ ?_ ?_ bounds.2
      · rw [row,ite_eq_left hab,same _ _ hab]
      intro j ih
      rw [row,ih]
      split
      · exact same _ _ ‹_›
      · rfl
    intro j ih
    rw [col,ih]
    exact keep _ _ (same j)
  · have no (a b : M) (h : join a b = r) : False := e ⟨a,b,h⟩
    have z := ((decoded r).choose_spec.choose_spec).2
      (fun a _ b _ h => no a b ((joinEq _ _).trans h))
    change fst r = Z ∧ snd r = Z at z
    rw [z.1,z.2,show field w (Z : M) Z = Z by cases w <;> rfl]
    refine stable hv _ Z _ (vz _ _) ?_ (botD _)
    intro j ih
    rw [col,ih]
    exact keep _ _ fun b h => (no _ _ h).elim
theorem left (hf : Real f) : Real (fun M x => fst (f M x) : Fn n) :=
  (fields true).comp (a := fun _ => f) (fun _ => hf)
theorem right (hf : Real f) : Real (fun M x => snd (f M x) : Fn n) :=
  (fields false).comp (a := fun _ => f) (fun _ => hf)
end Real




structure Stack where
  rest : Fn 2
  real : Real rest
  zero : ∀ (M : Model) (a : M), rest M ![a,Z] = a
  next : ∀ (M : Model) (a j : M), rest M ![a,S j] = snd (rest M ![a,j])

theorem stackExists : Nonempty Stack := by
  obtain ⟨u,h,z,s⟩ := Real.loop (Real.proj (0 : Fin 1)) (Real.right (Real.proj 2))
  have e (M : Model) (a b : M) : ![a,b] = Fin.snoc ![a] b := by funext i; fin_cases i <;> rfl
  exact ⟨u,h,fun M a => by rw [e,z]; rfl,fun M a j => by rw [e,e,s]; rfl⟩

def stack := Classical.choice stackExists
def popN (x j : N) := stack.rest N ![x,j]
theorem Real.pop {f g : Fn n} (hf : Real f) (hg : Real g) :
    Real (fun M x => popN (f M x) (g M x) : Fn n) := by
  convert stack.real.comp (a := ![f,g]) (by intro i; fin_cases i <;> simp [hf,hg]) using 1
  funext M x
  apply congrArg (stack.rest M)
  funext i; fin_cases i <;> rfl
theorem popZero (x : N) : popN x (Z : N) = x := stack.zero _ _
theorem popSucc (x j : N) : popN x (S j) = snd (popN x j) := stack.next _ _ _
theorem popJoin (x r : N) : ∀ j : N, popN (join x r) (S j) = popN r j := by
  have a := Real.proj (0 : Fin 3)
  have b := Real.proj (1 : Fin 3)
  have c := Real.proj (2 : Fin 3)
  obtain ⟨f,h⟩ := Defined.eq ((b.pairG c).pop a.succ).good (c.pop a).good
  refine ind f 0 (fun i => if i = 1 then x else r) _ (fun j => h _ _) ?_ ?_
  · rw [popSucc,popZero,popZero,jr]
  intro j ih
  rw [popSucc,ih,← popSucc]

def lookup (j r i : N) := fst (popN r (Real.minus j (S i)))
theorem Real.read {f g h : Fn n} (hf : Real f) (hg : Real g) (hh : Real h) :
    Real (fun M x => lookup (f M x) (g M x) (h M x) : Fn n) :=
  (hg.pop (hf.sub hh.succ)).left

theorem lookupStd (j r i : Nat) (h : i < j) :
    lookup (N := std) j r i = Pack.read r (j - (i+1)) := by
  have e : Real.minus (N := std) j (S (M := std) i) = (j - (i+1) : Nat) := by
    have u := Real.subAdd (N := std) (j-(i+1)) (i+1)
    rwa [show A (M := std) (j-(i+1)) (i+1) = j from Nat.sub_add_cancel h] at u
  have p (d : Nat) : popN (N := std) r d = Pack.rest r d := by
    induction d with
    | zero => exact popZero _
    | succ d ih =>
      change popN (N := std) r (S (M := std) d) = _
      exact (popSucc (N := std) r d).trans (((decodeStd _).2).trans
        ((congrArg Pack.right ih).trans (iterate_succ_apply' _ _ _).symm))
  exact (decodeStd _).1.trans (congrArg Pack.left ((congrArg (popN (N := std) r) e).trans (p _)))

theorem entry {u : Fn (n+1)} (hu : Real u) (x : Fin n → N)
    (row : N → N)
    (hs : ∀ j : N, u N (Fin.snoc x (S j)) = join (row j) (u N (Fin.snoc x j)))
    (i j : N) (lt : R i j) :
    lookup j (u N (Fin.snoc x j)) i = row i := by
  let a : Fin n → Fn (n+3) := fun l M z => z ⟨l.val+3,by omega⟩
  have d := Real.proj (0 : Fin (n+3))
  have b := d.add (Real.proj 1).succ
  have hc := hu.comp (a := Fin.snoc a (fun _ z => A (z 0) (S (z 1)) : Fn (n+3))) (by
    intro l
    cases l using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact b
    | cast l => rw [Fin.snoc_castSucc]; exact Real.proj _)
  obtain ⟨f,h⟩ := Defined.eq (hc.pop d).left.good (Good.proj 2)
  let ρ : Nat → N := fun l => if l = 1 then i else if l = 2 then row i else
    if h : l-3 < n then x ⟨l-3,h⟩ else Z
  obtain ⟨k,rfl⟩ := lt
  rw [lookup,Real.subAdd]
  refine ind f 0 ρ (fun t => fst (popN (u N (Fin.snoc x (A t (S i)))) t) = row i)
    (fun t => ?_) ?_ ?_ k
  · rw [h]
    have e : (fun l => Fin.snoc (α := fun _ => Fn (n+3)) a
        (fun _ z => A (z 0) (S (z 1))) l N (fun q => Function.update ρ 0 t q.val)) =
        Fin.snoc x (A t (S i)) := by
      funext l
      cases l using Fin.lastCases with
      | last => rw [Fin.snoc_last,Fin.snoc_last]; rfl
      | cast l =>
        rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
        simp [a,ρ,Function.update,show l.val + 3 ≠ 1 by omega,show l.val + 3 ≠ 2 by omega]
    simp only []; rw [e]; rfl
  · rw [za,popZero,hs,jl]
  intro t ih
  rw [sa,hs,popJoin,ih]


abbrev Action := (M : Model) → M → M → M → (M → M) → M
def rowFn (a : Action) : Fn 4 := fun M x => a M (x 0) (x 1) (x 2) (lookup (x 2) (x 3))

theorem tabulate (a : Action) (ha : Real (rowFn a))
    (locality : ∀ (M : Model) (i t c : M) (u v : M → M),
      (∀ j, R j c → u j = v j) → a M i t c u = a M i t c v)
    (f : Fn 3) (hf : Good f)
    (fix : ∀ (M : Model) (i t c : M), f M ![i,t,c] = a M i t c (fun j => f M ![i,t,j])) :
    Real f := by
  obtain ⟨u,hu,_,hs⟩ := Real.loop (Real.const (n := 2) 0) (ha.pairG (.proj 3))
  let w : Fn 3 := fun M x => a M (x 0) (x 1) (x 2) (lookup (x 2) (u M x))
  have hw : Real w := ha.comp (a := ![(fun _ x => x 0 : Fn 3),fun _ x => x 1,fun _ x => x 2,u])
    (by intro l; fin_cases l <;> first | exact Real.proj _ | exact hu)
  suffices w = f from this ▸ hw
  funext M x
  let i := x 0
  let t := x 1
  have e (j : M) : ![i,t,j] = Fin.snoc ![i,t] j := by funext l; fin_cases l <;> rfl
  have step (j : M) : u M (Fin.snoc ![i,t] (S j)) =
      join (w M ![i,t,j]) (u M (Fin.snoc ![i,t] j)) := by
    rw [e]; exact hs _ _ _
  rw [show x = ![i,t,x 2] by funext l; fin_cases l <;> rfl]
  let p : Fin 3 → Fn 3 := ![fun _ x => x 1,fun _ x => x 2,fun _ x => x 0]
  have hp (i) : Good (p i) := by fin_cases i <;> exact Good.proj _
  refine (Defined.eq (hw.good.comp hp) (hf.comp hp)).strong (fun l => if l = 1 then i else t)
    (fun c => w M ![i,t,c] = f M ![i,t,c]) ?_ ?_ (x 2)
  · intro c
    have he : (fun l => p l M (fun q => Function.update (fun l => if l = 1 then i else t) 0 c q.val)) = ![i,t,c] := by
      funext l; fin_cases l <;> rfl
    rw [he]
  intro c ih
  rw [fix]
  apply locality
  intro j hj
  change lookup c (u M ![i,t,c]) j = _
  rw [e]
  exact (entry hu ![i,t] (fun l => w M ![i,t,l]) step j c hj |>.trans (ih j hj))

theorem Real.calcList {z : Fin m → Fn n} (hz : ∀ i, Real (z i)) (d : Rule) (b : Mode) :
    Real (fun M x => (List.ofFn fun i => z i M x).foldr join (lit 0) : Fn n) ∧
    Real (fun M x => combine b d (List.ofFn fun i => z i M x) : Fn n) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero,List.foldr_nil]
    refine ⟨.const _,?_⟩
    cases b <;> first | exact .const _ | exact .pairG (.const _) (.const _)
  | succ m ih =>
    obtain ⟨p,q⟩ := ih (z := fun j => z j.succ) (fun j => hz j.succ)
    simp only [List.ofFn_succ,List.foldr_cons]
    refine ⟨(hz 0).pairG p,?_⟩
    cases b
    · exact (hz 0).cond (.const _) q (.const _)
    · exact (hz 0).cond (.const _) (.const _) q
    · exact .pairG (.const _) ((hz 0).pairG p)

theorem rulesReal (b : Mode) (ds : List Rule) :
    Real (fun _ x => chooseRule b (x 2) (lookup (x 2) (x 3)) ds : Fn 4) := by
  have c := Real.proj (2 : Fin 4)
  induction ds with
  | nil => exact .const _
  | cons d ds ih =>
    let z : Fin d.arity → Fn 4 := fun j _ x => fst (snd^[j.val] (snd (x 2)))
    have h (k : Nat) : Real (fun _ x => snd^[k] (snd (x 2)) : Fn 4) := by
      induction k with
      | zero => exact c.right
      | succ k ih => simp only [iterate_succ_apply']; exact ih.right
    have hz (j) : Real (z j) := (h j.val).left
    simp only [chooseRule,children,List.map_ofFn]
    exact c.cond ((Real.const _).pairG (Real.calcList hz d b).1)
      (Real.calcList (z := fun j M x => lookup (x 2) (x 3) (z j M x))
        (fun j => c.read (.proj 3) (hz j)) d b).2 ih

def act (P : List Nat) (b : Mode) : Action := fun _ => compute P b

theorem actReal (P : List Nat) (b : Mode) : Real (rowFn (act P b)) := by
  unfold rowFn act compute varCode node
  simp only [List.foldr_cons,List.foldr_nil]
  refine Real.cond (.proj _) (.pairG (.const _) (.right (.proj _))) ?_
    (.cond (.proj _) (.pairG (.const _) (.pairG (.left (.right (.proj _)))
      (.pairG (.left (.right (.right (.proj _)))) (.const _)))) ?_ (rulesReal b _))
  all_goals
    cases b <;> simp only [leaf,quant,varCode,node,List.foldr_cons,List.foldr_nil]
    all_goals repeat' first | apply Real.cond | apply Real.pairG | apply Real.read | apply Real.left | apply Real.right | apply Real.const | apply Real.proj

theorem actLocal (P : List Nat) (b : Mode) (M : Model) (i t c : M) (u v : M → M)
    (h : ∀ j, R j c → u j = v j) : act P b M i t c u = act P b M i t c v := by
  unfold act compute
  split
  · rfl
  dsimp only
  split
  next e =>
    rw [h _ (e.symm ▸ PAInst.smaller _ _ _ (by simp [node]))]
  generalize rules P = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [chooseRule]
    split
    next e =>
      exact congrArg _ (List.map_congr_left fun x hx => h x (e.symm ▸ PAInst.smaller _ _ x hx))
    exact ih

theorem treeReal (P : List Nat) (b : Mode) :
    Real (fun _ x => evalTree P b (x 0) (x 1) (x 2) : Fn 3) := by
  apply tabulate _ (actReal P b) (actLocal P b) _ (calcGood P b (.proj _) (.proj _) (.proj _))
  intro M i t c
  exact actLocal P b M i t c _ _ (calcEntry P b i t c)


def numAct : Action := fun _ _ _ c g =>
  if c = node 1 [] then lit 1 else if c = node 2 [fst (snd c)] then g (fst (snd c)) else lit 0
theorem numLocal (M : Model) (i t c : M) (u v : M → M)
    (h : ∀ j, R j c → u j = v j) : numAct M i t c u = numAct M i t c v := by
  unfold numAct
  split
  · rfl
  split
  next e => exact h _ (e.symm ▸ PAInst.smaller _ _ _ (by simp [node]))
  rfl
theorem numReal : Real (fun _ x => runAt numeralGood (x 2) : Fn 3) := by
  have a : Real (rowFn numAct) := by
    unfold rowFn numAct node
    simp only [List.foldr_cons,List.foldr_nil]
    repeat' first | apply Real.cond | apply Real.pairG | apply Real.read | apply Real.left | apply Real.right | apply Real.const | apply Real.proj
  apply tabulate _ a numLocal _ (runGood numeralGood (.proj _))
  intro M i t c
  exact numLocal M i t c (PARecCodes.get (numeralGood.asUpdate.hist Fin.elim0 c))
    _ (fun _ h => entryAt numeralGood h)

theorem Real.kind (P : List Nat) {c : Fn n} (hc : Real c) :
    Real (fun M x => sortOf P (c M x) : Fn n) :=
  (treeReal P .sort).comp (a := ![fun _ _ => lit 0,fun _ _ => lit 0,c])
    (by intro i; fin_cases i <;> first | exact Real.const _ | exact hc)

theorem Real.rawG (P : List Nat) {i t c : Fn n} (hi : Real i) (ht : Real t) (hc : Real c) :
    Real (fun M x => raw P (i M x) (t M x) (c M x) : Fn n) :=
  (treeReal P .replace).comp (a := ![i,t,c]) (by intro j; fin_cases j <;> simp [hi,ht,hc])


def Branch (p : Test n) := ∀ ⦃f g : Fn n⦄, Real f → Real g →
  Real (fun M x => if p M x then f M x else g M x : Fn n)
namespace Branch
variable {p q : Test n}
theorem eq {f g : Fn n} (a : Real f) (b : Real g) :
    Branch (fun M x => f M x = g M x : Test n) :=
  fun _ _ c d => .cond a b c d
theorem and (a : Branch p) (b : Branch q) :
    Branch (fun M x => p M x ∧ q M x : Test n) := by
  intro f g hf hg
  convert a (b hf hg) hg using 1
  funext M x
  by_cases e : p M x <;> simp [e]
theorem or (a : Branch p) (b : Branch q) :
    Branch (fun M x => p M x ∨ q M x : Test n) := by
  intro f g hf hg
  convert a hf (b hf hg) using 1
  funext M x
  by_cases e : p M x <;> simp [e]

theorem fast (P : List Nat) {d b : Fn n} (hd : Real d) (hb : Real b) :
    Branch (fun M x => Fast P (d M x) (b M x) : Test n) := by
  have i := hd.right.left
  have a := hd.right.right.left
  have t := hd.right.right.right.left
  have c := Real.rawG P i t a
  have num := numReal.comp (a := fun _ M x => fst (snd (snd (snd (d M x))))) (fun _ => t)
  unfold Fast node
  simp only [List.foldr_cons,List.foldr_nil]
  exact and (eq hd (.pairG (.const _) (i.pairG (a.pairG (t.pairG (c.pairG (.const _)))))))
    (and (eq (Real.kind P a) (.const _)) (and (eq num (.const _))
      (and (eq (Real.kind P hb) (.const _))
        (eq hb (.pairG (.const _) (.pairG (.pairG (.const _) (i.pairG (a.pairG (.const _))))
          (c.pairG (.const _))))))))
end Branch

theorem sortStd (P : List Nat) (b : Nat) : sortOf (N := std) P b = lit 2 ↔ validF P b := by
  change K P b = 2 ↔ _
  constructor
  · intro h
    rw [kindStandard] at h
    split at h
    · contradiction
    split at h <;> first | assumption | contradiction
  intro h
  have e := (formStd P 0 zero (parse P b).2).1
  rwa [show form (parse P b).2 = b from h] at e

def localLeaf (P : List Nat) (f : Flags) (z d b : Nat) :=
  validF P b ∧ Leaf P f z d (parse P b).2

theorem localPR (P : List Nat) (f : Flags) :
    ∃ v : PRScheme 3, ∀ x, v.eval x = 1 ↔ localLeaf P f (x 2) (x 0) (x 1) := by
  have h : PrimrecPred (fun x : Fin 3 → Nat => validF P (x 1) ∧
      leafTest P f (x 2) (x 0) (x 1)) :=
    ((recognition P).2.1.comp (coordinate 1)).and
      (leafPR P f (coordinate 2) (coordinate 0) (coordinate 1))
  obtain ⟨v,hv⟩ := (PRScheme.tuple_iff _).mpr (Primrec.ite h (.const (1 : Nat)) (.const 0))
  refine ⟨v,fun x => ?_⟩
  rw [hv]
  simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not,localLeaf]
  exact and_congr_right fun e => by rw [leaf_iff,show form (parse P (x 1)).2 = x 1 from e]


structure Leaves (P : List Nat) (f : Flags) where
  fn : Fn 3
  compiled : Real fn
  correct : ∀ d b z : Nat, fn std ![d,b,z] = lit 1 ↔ localLeaf P f z d b
  typed : ∀ (M : Model) (d b z : M), fn M ![d,b,z] = lit 1 → sortOf P b = lit 2
  extra : ∀ (M : Model) (a : Sentence (lang P)) (w z : M),
    fn M ![node 7 [w],lit (form a.val),z] = lit 1 ↔ z = lit 1

theorem tagged (P : List Nat) (f : Flags) (w b z : Nat) :
    localLeaf P f z (dataCode 7 [w]) b ↔ IsSentence P b ∧ z = 1 := by
  constructor
  · rintro ⟨h,k⟩
    have t := leaf_iff.mp k
    have no (i : Nat) (hi : i ≠ 7) (xs : List Nat) : dataCode 7 [w] ≠ dataCode i xs :=
      fun e => hi (Pack.injective e).1.symm
    simp only [leafTest,L0,L1,L2,L3,L4,L5,L6,L7,
      no 0 (by decide),no 1 (by decide),no 2 (by decide),no 3 (by decide),
      no 4 (by decide),no 5 (by decide),no 6 (by decide),false_and,and_false,false_or,
      show form (parse P b).2 = b from h] at t
    exact ⟨⟨h,t.2.2⟩,t.2.1⟩
  rintro ⟨⟨h,k⟩,rfl⟩
  exact ⟨h,.extra ⟨_,k⟩ w rfl⟩

theorem leavesExist (P : List Nat) (f : Flags) : Nonempty (Leaves P f) := by
  obtain ⟨v,hv⟩ := localPR P f
  obtain ⟨y,hy⟩ := (PRScheme.tuple_iff _).mpr
    (Primrec.ite ((((recognition P).2.1).and (sentencePR P)).comp (coordinate (0 : Fin 1)))
      (.const (1 : Nat)) (.const 0))
  have test (b : Nat) : meaning std y ![b] = lit 1 ↔ IsSentence P b := by
    apply (congrArg (· = lit (M := std) 1) ((relMeaning std y _ _).mp (standardRel y ![b])).symm).to_iff.trans
    change y.eval ![b] = (1 : Nat) ↔ _
    rw [hy]
    simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not]; rfl
  let u : Fn 3 := fun M x =>
    if sortOf P (x 1) = lit 2 then
      if x 0 = node 7 [fst (snd (x 0))] then
        if meaning M y ![x 1] = lit 1 then x 2 else lit 0
      else meaning M v x
    else lit 0
  have cy : Real (fun M x => meaning M y ![x 1] : Fn 3) := by
    refine ⟨.comp y (fun _ => .proj 1), fun M x => ?_⟩
    rw [compVal]
    apply congrArg (meaning M y)
    funext i; fin_cases i
    symm; rw [← relMeaning,Graph.Rel]; rfl
  have cu : Real u := (Real.kind P (.proj 1)).cond (.const 2)
    ((Real.proj 0).cond (.pairG (.const 7) (.pairG (.left (.right (.proj 0))) (.const 0)))
      (cy.cond (.const 1) (.proj 2) (.const 0)) ⟨v,fun _ _ => rfl⟩) (.const 0)
  refine ⟨u,cu,?_,?_,?_⟩
  · intro d b z
    have ev : meaning std v ![d,b,z] = lit 1 ↔ localLeaf P f z d b :=
      (congrArg (· = lit (M := std) 1) ((relMeaning std v _ _).mp
        (standardRel v ![d,b,z])).symm).to_iff.trans (hv ![d,b,z])
    unfold u
    split
    next h =>
      split
      next hd =>
        let w := fst (N := std) (snd (N := std) d)
        have e : d = dataCode 7 [w] := Eq.trans hd (nodeStd _ _)
        apply Iff.trans _ ((tagged P f w b z).symm.trans (congrArg (fun j => localLeaf P f z j b) e.symm).to_iff)
        split
        next h => exact (and_iff_right ((test b).mp h)).symm
        next h => have no := mt (test b).mpr h; simp [no]
      exact ev
    next h => have no := mt (sortStd P b).mpr h; simp [localLeaf,no]
  · intro M d b z
    unfold u
    split
    · exact fun _ => ‹_›
    simp
  intro M a w z
  let b := form a.val
  have se := (test b).mpr ⟨validForm _,by rw [parseF,a.property]⟩
  have sn : meaning M y ![lit b] = lit 1 := by
    have k := liftGood (N := M) (schemeGood y) ![b]
    exact (congrArg (meaning M y) (show ![lit (M := M) b] = lit ∘ ![b] by
      funext j; fin_cases j; rfl)).trans (k.trans (congrArg (lit (M := M)) se))
  have e : fst (N := M) (snd (N := M) (node 7 [w])) = w := by simp [node]
  unfold u
  split
  · split
    · split
      · rfl
      next h => exact (h sn).elim
    next h => exact (h (congrArg (fun j => node 7 [j]) e.symm)).elim
  next h => exact (h (liftForm (P := P) (N := M) a.val)).elim




variable {f : Flags}
def passM (L : Leaves P f) (k r z : N) :=
  let b := fst k
  let d := snd k
  let p := fst (snd d)
  let q := fst (snd (snd d))
  (join b d = k ∧ (L.fn N ![d,b,z] = lit 1 ∨ Fast P d b)) ∨
  (join b (node 8 [p,q]) = k ∧ sortOf P b = lit 2 ∧ fst p = node 7 [fst q,b] ∧
    lookup k r p = lit 1 ∧ lookup k r q = lit 1) ∨
  (join b (node 9 [p,q]) = k ∧ b = node 8 [p,fst q] ∧ lookup k r q = lit 1)
def pushFn (L : Leaves P f) : Fn 3 := fun _ x =>
  join (if passM L (x 0) (x 1) (x 2) then lit 1 else lit 0) (x 1)
def endFn : Fn 3 := fun _ x => if fst (x 0) = x 1 then fst (x 2) else lit 0
def witFn : Fn 1 := fun _ x => fst (snd (snd (x 0)))

theorem pushReal (L : Leaves P f) : Real (pushFn L) := by
  have k := Real.proj (0 : Fin 3)
  have r := Real.proj (1 : Fin 3)
  have b := k.left
  have d := k.right
  have p := d.right.left
  have q := d.right.right.left
  have l : Real (fun M x => L.fn M ![snd (x 0),fst (x 0),x 2] : Fn 3) := by
    let a : Fin 3 → Fn 3 := ![fun _ x => snd (x 0),fun _ x => fst (x 0),fun _ x => x 2]
    convert L.compiled.comp (a := a) (by intro i; fin_cases i <;> first | exact d | exact b | exact Real.proj _) using 1
    funext M x
    apply congrArg (L.fn M)
    funext i; fin_cases i <;> rfl
  suffices h : Branch (fun _ x => passM L (x 0) (x 1) (x 2) : Test 3) from
    (h (.const 1) (.const 0)).pairG r
  unfold passM node
  simp only [List.foldr_cons,List.foldr_nil]
  have pair := p.pairG (q.pairG (.const 0))
  exact .or (.and (.eq (b.pairG d) k) (.or (.eq l (.const _)) (.fast _ d b)))
    (.or (.and (.eq (b.pairG (.pairG (.const 8) pair)) k)
      (.and (.eq (Real.kind P b) (.const _))
        (.and (.eq p.left (.pairG (.const _) (q.left.pairG (b.pairG (.const _)))))
          (.and (.eq (k.read r p) (.const _)) (.eq (k.read r q) (.const _))))))
      (.and (.eq (b.pairG (.pairG (.const 9) pair)) k)
        (.and (.eq b (.pairG (.const _) (p.pairG (q.left.pairG (.const _)))))
          (.eq (k.read r q) (.const _)))))

theorem fastLocal (P : List Nat) (f : Flags) (d b z : Nat) (h : Fast (N := std) P d b) :
    localLeaf P f z d b := by
  obtain ⟨t,ht⟩ := (PRScheme.tuple_iff (n := 2) _).mpr (Primrec.const z)
  obtain ⟨a,rfl,u⟩ := fastSound (s := ⟨f,t⟩) h
  refine ⟨validForm _,?_⟩
  unfold tester at u
  rw [ht] at u
  rwa [parseF]

set_option maxHeartbeats 150000 in
theorem passStd (L : Leaves P f) (k r z : Nat) :
    passM (N := std) L k r z ↔ pass P f k r z := by
  have leaf (d b : Nat) : L.fn std ![d,b,z] = lit 1 ∨ Fast (N := std) P d b ↔
      localLeaf P f z d b :=
    ⟨fun h => h.elim (L.correct _ _ _).mp (fastLocal P f d b z),
      fun h => .inl ((L.correct _ _ _).mpr h)⟩
  have prev (i : Nat) (hi : i < k) : lookup (N := std) k r i = lit 1 ↔ earlier k r i :=
    (congrArg (· = (1 : Nat)) (lookupStd k r i hi)).to_iff.trans (and_iff_right hi).symm
  let b := Pack.left k
  let p := cert (Pack.right k)
  let q := Pack.read (Pack.right (Pack.right k)) 1
  have mp (e : mpCode b p q = k) := And.intro
    (prev p ((childBound b 8 [p,q] (by simp)).trans_eq e))
    (prev q ((childBound b 8 [p,q] (by simp)).trans_eq e))
  have gen (e : genCode b p q = k) := prev q ((childBound b 9 [p,q] (by simp)).trans_eq e)
  have de (j : Nat) : fst (N := std) j = Pack.left j := (decodeStd _).1
  have dr (j : Nat) : snd (N := std) j = Pack.right j := (decodeStd _).2
  have jn (a b : Nat) : join (M := std) a b = Pack.pack a b := joinStd _ _
  have nd2 (a u v : Nat) : node (M := std) a [u,v] = dataCode a [u,v] := nodeStd _ _
  simp only [passM,de,dr,leaf,sortStd,jn,pass]
  have j2 (t : Nat) : join (M := std) b (node  (M := std) t [p,q]) = ProofCheck.node b t [p,q] :=
    (jn _ _).trans (congrArg (Pack.pack b) (nd2 _ _ _))
  have e8 : join (M := std) b (node (M := std) 8 [p,q]) = k ↔ mpCode b p q = k :=
    (congrArg (· = k) (j2 8)).to_iff
  have e9 : join (M := std) b (node (M := std) 9 [p,q]) = k ↔ genCode b p q = k :=
    (congrArg (· = k) (j2 9)).to_iff
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · refine (and_congr e8 Iff.rfl).trans (and_congr_right fun e => ?_)
    exact and_congr Iff.rfl (and_congr (congrArg (Pack.left p = ·) (nd2 7 (Pack.left q) b)).to_iff
      (and_congr (mp e).1 (mp e).2))
  refine (and_congr e9 Iff.rfl).trans (and_congr_right fun e => ?_)
  exact and_congr (congrArg (b = ·) (nd2 8 p (Pack.left q))).to_iff (gen e)

structure Components (L : Leaves P f) (c : Parts) : Prop where
  root : ∀ M : Model, ∀ x, meaning M c.root x = fst (x 0)
  witness : ∀ M : Model, ∀ x, meaning M c.witness x = witFn M x
  push : ∀ M : Model, ∀ x, meaning M c.push x = pushFn L M x
  finish : ∀ M : Model, ∀ x, meaning M c.finish x = endFn M x

theorem componentsExist (L : Leaves P f) : ∃ c, Components L c ∧ ProofCheck.Correct P f c := by
  obtain ⟨a,ha⟩ := (Real.proj (0 : Fin 1)).left
  obtain ⟨b,hb⟩ := (show Real witFn from .left (.right (.right (.proj 0))))
  obtain ⟨c,hc⟩ := pushReal L
  obtain ⟨d,hd⟩ := (show Real endFn from .cond (.left (.proj 0)) (.proj 1) (.left (.proj 2)) (.const 0))
  refine ⟨⟨a,b,c,d⟩,⟨ha,hb,hc,hd⟩,fun x => (Real.stdEq ha x).trans (decodeStd _).1,?_,?_,?_⟩
  · intro x
    apply (Real.stdEq hb x).trans
    exact (decodeStd _).1.trans (congrArg Pack.left ((decodeStd _).2.trans
      (congrArg Pack.right (decodeStd _).2)))
  · intro x
    apply (Real.stdEq hc x).trans
    apply (joinStd _ _).trans
    unfold ProofCheck.update
    apply congrArg (fun j => Pack.pack j (x 1))
    by_cases e : pass P f (x 0) (x 1) (x 2)
    · rw [ite_eq_left e,ite_eq_left ((passStd L _ _ _).mpr e)]; rfl
    rw [ite_eq_right e,ite_eq_right (mt (passStd L _ _ _).mp e)]; rfl
  intro x
  apply (Real.stdEq hd x).trans
  unfold endFn output
  split
  next e =>
    rw [ite_eq_left ((decodeStd _).1.symm.trans e)]
    exact (decodeStd _).1
  next e =>
    rw [ite_eq_right (fun h => e ((decodeStd _).1.trans h))]
    rfl







variable (L : Leaves P f) (E : PRScheme 2) {c : Parts}
def leavesFn : Fn 2 := fun M x => L.fn M ![x 0,x 1,meaning M E ![x 1,fst (snd (x 0))]]
theorem leavesGood : Good (leavesFn L E) := by
  have a : Real (fun M x => meaning M E ![x 1,fst (snd (x 0))] : Fn 2) := by
    have he : Real (val E) := ⟨E,fun _ _ => rfl⟩
    convert he.comp (a := ![(fun _ x => x 1 : Fn 2),fun _ x => fst (snd (x 0))])
      (by intro i; fin_cases i; exact .proj _; exact .left (.right (.proj _))) using 1
    funext M x
    apply congrArg (meaning M E)
    funext i; fin_cases i <;> rfl
  apply Real.good
  convert L.compiled.comp (a := ![(fun _ x => x 0 : Fn 2),fun _ x => x 1,
      fun M x => meaning M E ![x 1,fst (snd (x 0))]])
    (by intro i; fin_cases i <;> first | exact Real.proj _ | exact a) using 1
  funext M x
  apply congrArg (L.fn M)
  funext i; fin_cases i <;> rfl

def leaves : Program := ⟨_,leavesGood L E⟩
theorem leavesSpec : LeafSpec P ⟨f,E⟩ (leaves L E) := by
  intro d b
  have e : meaning std E ![b,fst (N := std) (snd (N := std) d)] = tester E b (cert d) := by
    refine ((relMeaning std E _ _).mp (standardRel E _)).symm.trans (congrArg E.eval ?_)
    funext i
    fin_cases i
    · rfl
    exact (decodeStd _).1.trans (congrArg Pack.left (decodeStd _).2)
  apply (L.correct d b _).trans
  apply (congrArg (fun z => localLeaf P f z d b) e).to_iff.trans
  constructor
  · rintro ⟨h,k⟩
    exact ⟨_,h,k⟩
  rintro ⟨a,rfl,k⟩
  exact ⟨validForm _,by rw [parseF]; exact k⟩

theorem projVal (i : Fin n) (x : Fin n → N) : meaning N (.proj i) x = x i := by
  symm; rw [← relMeaning,Graph.Rel]

def tape (c : Parts) (E : PRScheme 2) := PRScheme.prec (n := 0) .zero (stepScheme c E)
def hist (c : Parts) (E : PRScheme 2) (j : N) := meaning N (tape c E) (Fin.snoc Fin.elim0 j)
def bitAt (c : Parts) (E : PRScheme 2) (j : N) := fst (hist c E (S j))
def ax (E : PRScheme 2) (k : N) := meaning N E ![fst k,fst (snd (snd k))]

variable {L E}
theorem stepEq (h : Components L c) (k r : N) :
    meaning N (stepScheme c E) ![k,r] = pushFn L N ![k,r,ax E k] := by
  rw [stepScheme,compVal,h.push]
  apply congrArg (pushFn L N)
  funext i
  fin_cases i
  · exact projVal _ _
  · exact projVal _ _
  change meaning N (.comp E ![.comp c.root ![.proj 0], .comp c.witness ![.proj 0]]) ![k,r] = ax E k
  rw [compVal]
  apply congrArg (meaning N E)
  funext j
  fin_cases j
  · change meaning N (.comp c.root ![.proj 0]) ![k,r] = fst k
    rw [compVal,h.root,Matrix.cons_val_zero,projVal]; rfl
  change meaning N (.comp c.witness ![.proj 0]) ![k,r] = fst (snd (snd k))
  rw [compVal,h.witness,witFn,Matrix.cons_val_zero,projVal]; rfl

theorem advance (h : Components L c) (k : N) :
    hist c E (S k) = join (if passM L k (hist c E k) (ax E k) then lit 1 else lit 0) (hist c E k) := by
  unfold hist tape
  rw [stepVal]
  have e (r : N) : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → N) k) r = ![k,r] := by
    funext i; fin_cases i <;> rfl
  rw [e]
  exact stepEq h k _

theorem row (h : Components L c) (k : N) :
    bitAt c E k = lit 1 ↔ passM L k (hist c E k) (ax E k) := by
  rw [bitAt,advance h,jl]
  simp

theorem past (h : Components L c) (k i : N) (hi : R i k) :
    lookup k (hist c E k) i = bitAt c E i := by
  have hu : Real (val (tape c E)) := ⟨_,fun _ _ => rfl⟩
  refine entry hu Fin.elim0 (bitAt c E) ?_ i k hi
  intro j
  change hist c E (S j) = join (fst (hist c E (S j))) (hist c E j)
  rw [advance h,jl]

theorem finish (h : Components L c) (x : Fin 2 → N) :
    meaning N (V c E) x = if fst (x 0) = x 1 then bitAt c E (x 0) else lit 0 := by
  rw [ProofCheck.V,compVal,h.finish]
  unfold endFn
  simp only [Matrix.cons_val,projVal,compVal]
  have e : meaning N .succ (fun i => meaning N (![PRScheme.proj (0 : Fin 2)] i) x) = S (x 0) := by
    symm; rw [← relMeaning,Graph.Rel,Matrix.cons_val_zero,projVal]
  congr 2
  unfold hist tape
  apply congrArg (meaning N _)
  funext i; fin_cases i
  change meaning N (.comp .succ ![.proj 0]) x = S (x 0)
  rw [compVal]; exact e



theorem okSort (L : Leaves P f) (E : PRScheme 2) :
    ∀ k : N, runAt (proofGood P (leaves L E)) k = lit 1 → sortOf P (fst k) = lit 2 := by
  have g := Good.proj (0 : Fin 1)
  refine ((Defined.eq (runGood (proofGood P (leaves L E)) g) (.const 1)).imp
    (Defined.eq (Defined.kind P g.left) (.const 2))).strong (fun _ => Z) _ (fun _ => Iff.rfl) ?_
  intro k ih a
  rcases unroll P (leaves L E) (k := k) (b := fst k) ⟨rfl,a⟩ with
    ⟨d,e,h|h⟩|⟨p,q,e,h,_⟩|⟨i,p,e,g,h⟩
  · exact L.typed _ d (fst k) _ h
  · exact h.2.2.2.1
  · have u := ih p (e.symm ▸ child _ (by simp [node])) h.2
    rw [h.1] at u
    have v := sortNode (P := P) (d := ⟨7,2,2,2⟩) (xs := [fst q,fst k]) (by simp [rules]) rfl
    have eq : sortOf P (node 7 [fst q,fst k]) =
        if ∀ x ∈ [fst q,fst k], sortOf P x = lit 2 then lit 2 else lit 0 := v
    rw [eq] at u
    split at u
    next a => exact a _ (by simp)
    simp at u
  · have u := ih p (e.symm ▸ child _ (by simp [node])) h.2
    rw [g,sortAll,ite_eq_left u]

theorem agree (h : Components L c) (E : PRScheme 2) :
    ∀ k : N, bitAt c E k = lit 1 ↔ runAt (proofGood P (leaves L E)) k = lit 1 := by
  have g := Good.proj (0 : Fin 1)
  have t : Good (fun _ x => bitAt c E (x 0) : Fn 1) := by
    have u : Real (val (tape c E)) := ⟨_,fun _ _ => rfl⟩
    apply Real.good
    convert (u.comp (a := fun _ _ x => S (x 0)) (fun _ => Real.succ (Real.proj (0 : Fin 1)))).left using 1
    funext M x
    apply congrArg (fst (N := M))
    apply congrArg (meaning M (tape c E))
    funext i; fin_cases i; rfl
  refine ((Defined.eq t (.const 1)).iff
    (Defined.eq (runGood (proofGood P (leaves L E)) g) (.const 1))).strong (fun _ => Z) _ (fun _ => Iff.rfl) ?_
  intro k ih
  have earlierEq (i : N) (hi : R i k) : lookup k (hist c E k) i = lit 1 ↔
      PARecCodes.get (historyAt P (leaves L E) k) i = lit 1 := by
    rw [past h _ _ hi,historyAt,entryAt _ hi]
    exact ih _ hi
  rw [row h]
  constructor
  · intro a
    apply (rowEq _ _ _).mpr
    rcases a with ⟨e,w⟩|⟨e,_,z,u,v⟩|⟨e,z,v⟩
    · exact ⟨e.symm,w.elim Or.inl (fun x => .inr (.inl x))⟩
    · have eq := congrArg (snd (N := N)) e
      rw [jr] at eq
      refine ⟨e.symm.trans (congrArg (join _) eq),.inr (.inr (.inl ⟨eq.symm,z,?_,?_⟩))⟩
      · exact (earlierEq _ (by rw [← e]; apply child; simp [node])).mp u
      · exact (earlierEq _ (by rw [← e]; apply child; simp [node])).mp v
    · have eq := congrArg (snd (N := N)) e
      rw [jr] at eq
      refine ⟨e.symm.trans (congrArg (join _) eq),.inr (.inr (.inr ⟨eq.symm,z,?_⟩))⟩
      exact (earlierEq _ (by rw [← e]; apply child; simp [node])).mp v
  intro a
  obtain ⟨e,w⟩ := (rowEq _ _ _).mp a
  rcases w with w|w|⟨d,z,u,v⟩|⟨d,z,v⟩
  · exact .inl ⟨e.symm,.inl w⟩
  · exact .inl ⟨e.symm,.inr w⟩
  · have eq := (e.trans (congrArg (join _) d)).symm
    refine .inr (.inl ⟨eq,okSort L E _ a,z,?_,?_⟩)
    · exact (earlierEq _ (by rw [← eq]; apply child; simp [node])).mpr u
    · exact (earlierEq _ (by rw [← eq]; apply child; simp [node])).mpr v
  have eq := (e.trans (congrArg (join _) d)).symm
  refine .inr (.inr ⟨eq,z,?_⟩)
  exact (earlierEq _ (by rw [← eq]; apply child; simp [node])).mpr v


theorem fullMeaning (h : Components L c) (E : PRScheme 2) (x : Fin 2 → N) :
    meaning N (ProofCheck.V c E) x = testFn P (leaves L E) N x := by
  rw [finish h]
  unfold testFn OK
  by_cases u : fst (x 0) = x 1
  · rw [ite_eq_left u,and_iff_right u,← agree h E]
    have eq : bitAt c E (x 0) =
        if passM L (x 0) (hist c E (x 0)) (ax E (x 0)) then lit 1 else lit 0 := by
      rw [bitAt,advance h,jl]
    rw [eq]
    split <;> simp
  simp [u]

theorem verifiedData (D : ProofRep.Data) (gc : Graph.Correct D.G)
    (cg : ∀ {n} (v : PRScheme n), Coded (D.G v) v.eval)
    (P : List Nat) (s : Presentation)
    (L : Leaves P s.toFlags) (hc : Components L (D.parts P s.toFlags))
    (cc : ProofCheck.Correct P s.toFlags (D.parts P s.toFlags))
    (hb : Delta0 (D.body P s))
    (eb : D.G (ProofRep.checker D P s) = exBlock (D.ws P s) (D.body P s)) :
    ∃ d, Verified P s d ∧ Coded (D.G s.E) s.E.eval ∧ Extra P d (D.G s.E) ∧
      d.graph = D.G (ProofRep.checker D P s) ∧ d.ws = D.ws P s ∧ d.body = D.body P s ∧
      d.chk = ProofRep.proof D P s ∧ d.thm = ProofRep.pr D P s := by
  let l := leaves L s.E
  have hl : LeafSpec P s l := leavesSpec L s.E
  have dg : Describes (D.G (ProofRep.checker D P s)) (testFn P l) := by
    intro M ρ
    exact (gc _ M ρ).trans ((relMeaning _ _ _ _).trans
      (congrArg (ρ 0 = ·) (fullMeaning hc s.E _)).to_iff)
  obtain ⟨d,vd,ok,eg,ew,eh⟩ := verifyGraph hl cc (cg _) dg hb eb
  refine ⟨d,vd,cg _,?_,eg,ew,eh,?_,?_⟩
  · intro N st ne pa a w
    let M : Model := ⟨N,st,ne,⟨pa⟩⟩
    let b : M := lit (form a.val)
    apply (ok M (slots ![join b (node 7 [w]),b] (lit 0))).trans
    change OK (N := M) P l (join b (node 7 [w])) b ↔ sat (slots ![b,w] (lit (M := M) 1)) (D.G s.E)
    rw [extraRow]
    apply Iff.trans _ (meaningCorrect gc M s.E ![b,w] (lit 1)).symm
    change L.fn M ![node 7 [w],b,meaning M s.E ![b,fst (snd (node 7 [w]))]] = lit 1 ↔ _
    have k : fst (N := M) (snd (N := M) (node 7 [w])) = w := by simp [node]
    rw [k]
    exact (L.extra M a w _).trans eq_comm
  · unfold Code.chk
    rw [ew,eh]; rfl
  unfold Code.thm Code.chk
  rw [ew,eh]; rfl

open private representBit closedNum from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProofRep

theorem internalVerification : internal := by
  obtain ⟨G,gc,gs⟩ := familyExists
  let L (P : List Nat) (f : Flags) := Classical.choice (leavesExist P f)
  choose parts hp using fun P f => componentsExist (L P f)
  have bodies (P : List Nat) (s : Presentation) :
      ∃ ws b, Delta0 b ∧ G (ProofCheck.V (parts P s.toFlags) s.E) = exBlock ws b :=
    (gs _).1
  choose ws body hb using bodies
  let D : ProofRep.Data := ⟨G,parts,ws,body⟩
  have cg {n} (v : PRScheme n) : Coded (G v) v.eval :=
    ⟨PRScheme.evalPR _,(gs v).1,(gs v).2,standardCorrect gc v,functional gc v⟩
  have ver := fun P s => verifiedData D gc cg P s (L P s.toFlags)
    (hp P s.toFlags).1 (hp P s.toFlags).2 (hb P s).1 (hb P s).2
  refine ⟨D,⟨equations gc,eliminates gc,?_,fun P f => (hp P f).2,?_⟩,ver⟩
  · intro n v
    exact (cg v).2
  intro P s
  obtain ⟨d,vd,_,_,_,_,_,chk,thm⟩ := ver P s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tree,sig,free,prov⟩ := vd.1
  rw [chk] at tree
  rw [thm] at sig free prov
  obtain ⟨hd,e⟩ := hb P s
  have rep := representBit gc (ProofRep.checker D P s) (gs _).2 hd e
  refine ⟨hd,e,rep.1,rep.2,tree,sig,free,prov,?_⟩
  intro a
  constructor
  · apply Finset.eq_empty_of_forall_notMem
    intro i hi
    unfold ProofRep.box Formula.inst Formula.fv at hi
    rw [Hilbert.toSub,FOL.SubProof.free] at hi
    obtain ⟨j,hj,mem⟩ := hi
    simp [free j hj,FOL.single,codeNumeral,closedNum] at mem
  intro ρ
  change sat ρ ((ProofRep.pr D P s).inst 2 (numeral (form a.val))) ↔ _
  rw [instn]
  have en : (numeral (form a.val) : T).realize ρ = form a.val :=
    (Graphs.literal (N := std) ρ _).trans (litStd _)
  rw [en]
  apply (prov _).trans
  rw [update_self]
  exact ⟨fun ⟨b,e,h⟩ => form_injective e ▸ h,fun h => ⟨_,rfl,h⟩⟩
end Uniform
theorem internalVerification : internal := Uniform.internalVerification

/-- Eliminate the code operations to obtain Hilbert proofs for arbitrary
terms naming the inputs, including variables. -/
def checkAt (d : Code) (p a : T) := useAt d.chk ![p,a] zero

theorem usePair (ρ : Nat → N) (f : F) (p a z : T) :
    sat ρ (useAt f ![p,a] z) ↔
      sat (slots ![p.realize ρ,a.realize ρ] (z.realize ρ)) f := by
  rw [useAt,subSat]
  apply Iff.of_eq
  apply congrArg (fun η => sat η f)
  funext i
  match i with
  | 0 | 1 | 2 => rfl
  | k+3 => simp [slots]

theorem checkSat (ρ : Nat → N) (d : Code) (p a : T) :
    sat ρ (checkAt d p a) ↔ checks d (p.realize ρ) (a.realize ρ) := by
  rw [checkAt,usePair,ez]
  rfl

open Graphs
variable {d : Code}

theorem mpValid (h : Verified P s d) (p q a b : T) :
    valid (((checkAt d p (constructorCode 7 [a,b])).conj (checkAt d q a)).imp
      (checkAt d (pair b (constructorCode 8 [p,q])) b)) := by
  apply validOf
  intro M ρ
  obtain ⟨o,c⟩ := h.2.1 M M.pa.out
  simp only [impn,conjn,checkSat,ctorReal,pairReal,List.map_cons,List.map_nil]
  exact fun ⟨u,v⟩ => c.mp _ _ _ _ u v

theorem genValid (h : Verified P s d) (p a i : T) :
    let b := constructorCode 8 [i,a]
    valid ((checkAt d p a).imp (checkAt d (pair b (constructorCode 9 [i,p])) b)) := by
  apply validOf
  intro M ρ
  obtain ⟨o,c⟩ := h.2.1 M M.pa.out
  simp only [impn,checkSat,ctorReal,pairReal,List.map_cons,List.map_nil]
  exact c.gen _ _ _

theorem leafValid (h : Verified P s d) (k a : T) :
    valid ((useAt d.leaf ![k,a] (numeral 1)).imp (checkAt d (pair a k) a)) := by
  apply validOf
  intro M ρ
  obtain ⟨o,c⟩ := h.2.1 M M.pa.out
  rw [impn,usePair,literal,checkSat,pairReal]
  exact c.leaf _ _

theorem instValid (h : Verified P s d) (i a k r b : T) :
    let c := constructorCode 7 [constructorCode 8 [i,a],b]
    valid ((d.syntaxOps.isSort 2 a).imp ((at1 d.syntaxOps.num k r).imp
      ((d.syntaxOps.put i r a b).imp (checkAt d (pair c (constructorCode 1 [i,a,r,b])) c)))) := by
  apply validOf
  intro M ρ
  obtain ⟨o,c⟩ := h.2.1 M M.pa.out
  simp only [impn,kindSat c.represented,numSat c.represented,putSat c.represented,
    checkSat,ctorReal,pairReal,List.map_cons,List.map_nil]
  intro ha hr hb
  rw [hb,hr]
  exact c.inst _ _ _ ha

theorem certifiedProofs : expected :=
  ⟨outside,PAInst.verification,internalVerification⟩

end
end PC2D1.FND04.C03_03


