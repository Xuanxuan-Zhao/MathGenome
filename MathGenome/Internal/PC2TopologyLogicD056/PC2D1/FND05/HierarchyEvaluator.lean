import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.HierarchyEvaluator
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.JumpHierarchy
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BorelSyntax
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OracleFix

namespace PC2D1.FND05.HierarchyEvaluator
open Lightface BorelSyntax JumpHierarchy Oracle FND04 PairData Pair StringCodes OracleBlocks
noncomputable section
open scoped Classical

private def flag (P : Prop) : ℕ := if P then 1 else 0
private theorem char (X : Set ℕ) (x : ℕ) : characteristic X x = flag (x ∈ X) := by
  by_cases h : x ∈ X <;> simp [characteristic, bit, flag, h]

private def prefixCode (n k : ℕ) :=
  code ((List.range k).map fun i => if i < 1 then n else 0)

private theorem prefix_pr : Primrec₂ prefixCode :=
  code_pr.comp (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.ite (Primrec.nat_lt.comp .snd (.const 1)) (.comp .fst .fst) (.const 0)).to₂)

private theorem prefix_ok (n : ℕ) (u : List ℕ) :
    prefixCode n u.length = code u ↔ integerInput n ∈ SequenceTrees.cylinder u := by
  have h : (List.range u.length).map (fun i => if i < 1 then n else 0) =
      SequenceTrees.initial (integerInput n) u.length := by
    apply List.ext_getElem <;> simp [SequenceTrees.initial,integerInput,interleave]
  unfold prefixCode
  rw [h]
  exact (Function.LeftInverse.injective decode_code).eq_iff

-- The second query searches for a positive disjunct or a negative conjunct.
private def hit (b : Bool) (m n l t v : ℕ) : Prop :=
  if m = 0 then l = (!b).toNat else
  if l < 2 then t = 1 ∧ (v = 1 ↔ l = b.toNat)
  else if l < 4 then l = 2 + b.toNat
  else (prefixCode n (length ((l-4)/2)) = (l-4)/2 ↔ l%2 = b.toNat)

private def R {α : Type} (X : α → Set ℕ) (q v : α → ℕ) : Prop :=
  ∃ f, Generated f ∧ ∀ a, f (X a) (q a) = Part.some (v a)

variable {α : Type} {X : α → Set ℕ} {q v w : α → ℕ}

private theorem R.input : R X q q := ⟨_, .pr _ Primrec.id, fun _ => rfl⟩
private theorem R.map (h : R X q v) {f} (hf : Primrec f) : R X q (fun a => f (v a)) := by
  obtain ⟨_,g,e⟩ := h
  exact ⟨_, g.bind (.pr _ hf), fun a => by rw [e,Part.bind_some]⟩
private theorem R.two (h : R X q v) (k : R X q w) {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    R X q (fun a => f (v a) (w a)) := by
  obtain ⟨_,g,e⟩ := h
  obtain ⟨_,j,d⟩ := k
  exact ⟨_, (g.pair j).bind (.pr _ (hf.comp fstT_pr sndT_pr)), fun a => by simp [e,d]⟩
private theorem R.ask (h : R X q v) : R X q (fun a => characteristic (X a) (v a)) := by
  obtain ⟨_,g,e⟩ := h
  exact ⟨_, g.bind .ask, fun a => by rw [e,Part.bind_some]⟩

private theorem R.run (h : R X q v) (e : ℕ) (he : ∀ a, w a ∈ phi e (X a) (v a)) :
    R X q w := by
  obtain ⟨_,g,d⟩ := h
  exact ⟨_, (g.bind (.pr _ (pairT_pr.comp (.const e) .id))).bind generatedInterpreter,
    fun a => by simp [d,Part.eq_some_iff.mpr (he a)]⟩


private theorem iffPR {p r : ℕ → Prop} (hp : PrimrecPred p) (hr : PrimrecPred r) :
    PrimrecPred (fun x => p x ↔ r x) :=
  ((hp.and hr).or (hp.not.and hr.not)).of_eq (by intro; tauto)

private theorem ifPR {p r s : ℕ → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (hr : PrimrecPred r) (hs : PrimrecPred s) :
    PrimrecPred (fun x => if p x then r x else s x) :=
  ((hp.and hr).or (hp.not.and hs)).of_eq (by intro x; split <;> simp_all)

private theorem flagPR {β : Type} [Primcodable β] {p : β → Prop} (hp : PrimrecPred p) :
    Primrec (fun x => flag (p x)) := Primrec.ite hp (.const 1) (.const 0)

private theorem hitPR (b : Bool) {m n l t v : ℕ → ℕ} (hm : Primrec m) (hn : Primrec n)
    (hl : Primrec l) (ht : Primrec t) (hv : Primrec v) :
    Primrec (fun x => flag (¬ hit b (m x) (n x) (l x) (t x) (v x))) := by
  have u := Primrec.nat_div.comp (Primrec.nat_sub.comp hl (.const 4)) (.const 2)
  have h : PrimrecPred (fun x => hit b (m x) (n x) (l x) (t x) (v x)) :=
    ifPR (Primrec.eq.comp hm (.const 0)) (Primrec.eq.comp hl (.const (!b).toNat))
      (ifPR (Primrec.nat_lt.comp hl (.const 2))
        ((Primrec.eq.comp ht (.const 1)).and (iffPR (Primrec.eq.comp hv (.const 1))
          (Primrec.eq.comp hl (.const b.toNat))))
        (ifPR (Primrec.nat_lt.comp hl (.const 4)) (Primrec.eq.comp hl (.const (2+b.toNat)))
          (iffPR (Primrec.eq.comp (prefix_pr.comp hn (length_pr.comp u)) u)
            (Primrec.eq.comp (Primrec.nat_mod.comp hl (.const 2)) (.const b.toNat)))))
  exact flagPR h.not

private def pos : Base → ℕ → ℕ
  | none, i => i
  | some _, i => 2*i+1

private theorem pos_pr (z : Base) : Primrec (pos z) := by
  cases z
  · exact Primrec.id
  · exact Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)

private theorem pos_mem (z : Base) (B : Set ℕ) (i : ℕ) :
    pos z i ∈ withBase z B ↔ i ∈ B := by
  cases z with
  | none => rfl
  | some Z =>
    simp only [pos,withBase,join,Set.mem_union,Set.mem_image]
    constructor
    · rintro (⟨j,_,h⟩|⟨j,hj,h⟩)
      · omega
      · rwa [show i = j by omega]
    · exact fun h => Or.inr ⟨i,h,rfl⟩

private theorem baseProgram (z : Base) :
    ∃ d, ∀ B, computes d (withBase z B) (characteristic (oracle z)) := by
  cases z with
  | none =>
    obtain ⟨d,h⟩ := basic.1 _ (Primrec.const (α := ℕ) (0 : ℕ))
    exact ⟨d,fun B x => by simp [h,oracle,characteristic,bit]⟩
  | some Z =>
    obtain ⟨d,h⟩ := ((Generated.pr _ (Primrec.nat_mul.comp (.const 2) Primrec.id)).bind
      .ask).uniform
    refine ⟨d,fun B x => ?_⟩
    have e : 2*x ∈ join Z B ↔ x ∈ Z := by
      simp only [join,Set.mem_union,Set.mem_image]
      constructor
      · rintro (⟨j,hj,hj'⟩|⟨j,_,hj'⟩)
        · rwa [show x = j by omega]
        · omega
      · exact fun hx => Or.inl ⟨x,hx,rfl⟩
    simp [h,withBase,char,e,oracle]

private def arg (s n m : ℕ) := pairT s (pairT n m)
private def val (F : ℕ → ℕ → ℕ) (e s n : ℕ) (Y : Set ℕ) :=
  flag (characteristic Y (F e (arg s n 0)) ≠ characteristic Y (F e (arg s n 1)))

private theorem readVal {F : ℕ → ℕ → ℕ} (hf : Primrec₂ F)
    {e s n : α → ℕ} (he : R X q e) (hs : R X q s) (hn : R X q n)
    (Y : α → Set ℕ) (read : ∀ u, R X q u → R X q (fun a => characteristic (Y a) (u a))) :
    R X q (fun a => val F (e a) (s a) (n a) (Y a)) := by
  have get (m : ℕ) := read _ (he.two (hs.two (hn.two
    (hn.map (Primrec.const m)) pairT_pr) pairT_pr) hf)
  have pr : Primrec₂ (fun x y : ℕ => flag (x ≠ y)) :=
    flagPR (Primrec.eq.comp Primrec.fst Primrec.snd).not
  exact (get 0).two (get 1) pr

private def col (B : Set ℕ) (s : ℕ) := {i | pairT s i ∈ B}

private theorem R.column {z : Base} {B : α → Set ℕ} {s : α → ℕ}
    (hs : R (fun a => withBase z (B a)) q s) (u)
    (hu : R (fun a => withBase z (B a)) q u) :
    R (fun a => withBase z (B a)) q (fun a => characteristic (col (B a) (s a)) (u a)) := by
  simpa only [char,pos_mem,col,Set.mem_ofPred_eq] using
    ((hs.two hu pairT_pr).map (pos_pr z)).ask

variable {z : Base} (C : Code z)
private abbrev nodes := C.val.tree.val
private abbrev field := code '' nodes C

private structure Trial (C : Code z) where
  B : Set ℕ
  e : ℕ
  s : nodes C
  n : ℕ
  m : ℕ
  i : ℕ

private def input (e s n m : ℕ) := pairT 0 (pairT e (arg s n m))
private def Trial.request (a : Trial C) := pairT (input a.e (code a.s.val) a.n a.m) a.i
private def Trial.child (a : Trial C) := code (a.s.val ++ [a.i])

private theorem trialProgram {F : ℕ → ℕ → ℕ} (hf : Primrec₂ F) (b : Bool) (l : ℕ)
    (hl : ∀ s ∈ nodes C, encode b (C.val.label s) ∈ phi l (oracle z) (code s)) :
    R (fun a : Trial C => withBase z a.B) (Trial.request C)
      (fun a => flag (¬ hit b a.m a.n (encode b (C.val.label a.s.val))
        (characteristic (field C) (Trial.child C a))
        (val F a.e (Trial.child C a) a.n (col a.B (Trial.child C a))))) := by
  let X := fun a : Trial C => withBase z a.B
  let q := Trial.request C
  have h : R X q q := R.input
  have ha := (h.map fstT_pr).map sndT_pr
  have he : R X q (fun a => a.e) := by
    simpa [q,Trial.request,input] using ha.map fstT_pr
  have hs : R X q (fun a => code a.s.val) := by
    simpa [q,Trial.request,input,arg] using (ha.map sndT_pr).map fstT_pr
  have hn : R X q (fun a => a.n) := by
    simpa [q,Trial.request,input,arg] using ((ha.map sndT_pr).map sndT_pr).map fstT_pr
  have hm : R X q (fun a => a.m) := by
    simpa [q,Trial.request,input,arg] using ((ha.map sndT_pr).map sndT_pr).map sndT_pr
  have hc : R X q (Trial.child C) := by
    unfold Trial.child
    simpa [q,Trial.request,Trial.child,concat,show ∀ i, cons i 0 = code [i] from fun _ => rfl] using
      hs.two ((h.map sndT_pr).map (cons_pr.comp Primrec.id (.const 0))) concat_pr
  obtain ⟨d,hd⟩ := baseProgram z
  obtain ⟨sub,_,hsub⟩ := OraclePrograms.substitution
  have lab : R X q (fun a => encode b (C.val.label a.s.val)) :=
    hs.run (sub d l) (fun a => by
      rw [hsub d l _ _ (hd a.B)]
      exact hl _ a.s.property)
  obtain ⟨t,ht⟩ := C.property.2.2.1
  have tree : R X q (fun a => characteristic (field C) (Trial.child C a)) :=
    hc.run (sub d t) (fun a => by
      rw [hsub d t _ _ (hd a.B)]
      exact ht _)
  have value := readVal hf he hc hn (fun a => col a.B (Trial.child C a))
    (R.column (z := z) (B := Trial.B) hc)
  have pack := hm.two (hn.two (lab.two (tree.two value pairT_pr) pairT_pr) pairT_pr) pairT_pr
  have h2 := sndT_pr.comp sndT_pr
  have h3 := sndT_pr.comp h2
  simpa only [Machine.left,Machine.right] using pack.map
    (hitPR b fstT_pr (fstT_pr.comp sndT_pr) (fstT_pr.comp h2) (fstT_pr.comp h3)
      (sndT_pr.comp h3))

private def succeeds (F : ℕ → ℕ → ℕ) (b : Bool) (e : ℕ) (B : Set ℕ)
    (s : List ℕ) (n m : ℕ) :=
  ∃ i : ℕ, hit b m n (encode b (C.val.label s))
    (characteristic (field C) (code (s ++ [i])))
    (val F e (code (s ++ [i])) n (col B (code (s ++ [i]))))

private theorem selfReference :
    ∃ (F : ℕ → ℕ → ℕ) (b : Bool) (e : ℕ), Primrec₂ F ∧
      ∀ B s, s ∈ nodes C → ∀ n m,
        F e (arg (code s) n m) ∈ jump (withBase z B) ↔ succeeds C F b e B s n m := by
  obtain ⟨F,hF,_,freeze⟩ := C03_02.freezeInput
  obtain ⟨b,l,hl⟩ := C.property.2.2.2.1
  obtain ⟨g,hg,eq⟩ := trialProgram C hF b l hl
  obtain ⟨r,hr⟩ := (generatedSearch g hg).uniform
  obtain ⟨p,_,_,fix⟩ := OracleFix.fixedPoint
  let e := p r 0
  refine ⟨F,b,e,hF,?_⟩
  intro B s hs n m
  let x := arg (code s) n m
  change (phi (F e x) (withBase z B) (F e x)).Dom ↔ _
  rw [freeze, show phi e (withBase z B) x = _ from fix r 0 _ x,hr,search]
  refine Nat.rfind_dom.trans ?_
  have step (i : ℕ) := eq ⟨B,e,⟨s,hs⟩,n,m,i⟩
  simp only [Trial.request,Trial.child,input] at step
  unfold succeeds
  apply exists_congr
  intro i
  have total : ∀ j, (g (withBase z B) (pairT (pairT 0 (pairT e x)) j)).Dom := by
    intro j
    rw [step j]
    trivial
  refine (and_iff_left (fun {j} _ => show (g (withBase z B)
    (pairT (pairT 0 (pairT e x)) j)).Dom from total j)).trans ?_
  dsimp [x,e]
  simp [step,flag,e]

private theorem modeZero (b : Bool) (L : Label) (n t v : ℕ) :
    hit b 0 n (encode b L) t v ↔ L = .inter := by
  cases L <;> cases b <;> simp [hit,encode]
  omega

private theorem modeOne (b : Bool) (L : Label) (n t v : ℕ) :
    hit b 1 n (encode b L) t v ↔
    match L with
    | .union => t = 1 ∧ v = 1
    | .inter => t = 1 ∧ v ≠ 1
    | .yes => True
    | .no => False
    | .test u => integerInput n ∈ SequenceTrees.cylinder u
    | .avoid u => integerInput n ∉ SequenceTrees.cylinder u := by
  have div (u k : ℕ) (hk : k ≤ 1) : (4 + 2*u + k - 4)/2 = u := by omega
  have mod (u k : ℕ) (hk : k ≤ 1) : (4 + 2*u + k)%2 = k := by omega
  have lt (u k : ℕ) : ¬ 4 + 2*u + k < 2 := by omega
  have lt' (u k : ℕ) : ¬ 4 + 2*u + k < 4 := by omega
  cases L <;> cases b <;>
    simp only [hit,encode,Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true,
      lt,lt',div _ 0 (by decide),div _ 1 (by decide),mod _ 0 (by decide),mod _ 1 (by decide),
      length_code,prefix_ok] <;> simp

private theorem imageCode (A : Set (List ℕ)) (s : List ℕ) :
    code s ∈ code '' A ↔ s ∈ A :=
  (Function.LeftInverse.injective decode_code).mem_set_image

private def prior (H : Set ℕ) (s : List ℕ) :=
  {q | (KBOrder.kbCode (field C)).rel (fstT q) (code s) ∧ q ∈ H}

private theorem childCol (H : Set ℕ) (s : List ℕ) (hs : s ∈ nodes C) (i : ℕ)
    (hi : s ++ [i] ∈ nodes C) :
    col (prior C H s) (code (s ++ [i])) = col H (code (s ++ [i])) := by
  have k : KBOrder.kb (s ++ [i]) s :=
    ⟨s.length,by simp,by simp,Or.inl rfl⟩
  ext j
  simp only [col,prior,Set.mem_ofPred_eq,Machine.left,KBOrder.kbCode,field,imageCode,hi,hs,decode_code,k,true_and]

private def truth (F : ℕ → ℕ → ℕ) (e : ℕ) (H : Set ℕ) (n : ℕ) :=
  {s | s ∈ nodes C ∧ val F e (code s) n (col H (code s)) = 1}

private theorem decodeSuccess (F : ℕ → ℕ → ℕ) (b : Bool) (e : ℕ)
    (H : Set ℕ) (s : List ℕ) (hs : s ∈ nodes C) (n : ℕ) :
    (flag (succeeds C F b e (prior C H s) s n 0) ≠
      flag (succeeds C F b e (prior C H s) s n 1)) ↔
    rule C.val.tree (integerInput n) (truth C F e H n) s (C.val.label s) := by
  simp only [succeeds,modeZero,modeOne,char,field,imageCode]
  have repl (i : ℕ) (h : s ++ [i] ∈ nodes C) :
      val F e (code (s ++ [i])) n (col (prior C H s) (code (s ++ [i]))) = 1 ↔
      s ++ [i] ∈ truth C F e H n := by
    simp [truth,h,childCol C H s hs i h]
  cases C.val.label s <;> simp [flag,rule]
  · exact exists_congr fun i => and_congr_right (repl i)
  · exact forall_congr' fun i => imp_congr_right (repl i)

private theorem agree {x A D} (ha : Assignment C.val x A) (hd : Assignment C.val x D) :
    ∀ s ∈ nodes C, s ∈ A ↔ s ∈ D := by
  have wf := (KBOrder.recursion _).mp C.property.2.1
  suffices h : ∀ s : nodes C, s.val ∈ A ↔ s.val ∈ D from fun s hs => h ⟨s,hs⟩
  intro s
  induction s using wf.induction with
  | h s ih =>
    have child (i : ℕ) (hi : s.val ++ [i] ∈ nodes C) :
        s.val ++ [i] ∈ A ↔ s.val ++ [i] ∈ D :=
      ih ⟨_,hi⟩ ⟨⟨[i],rfl⟩,by simp⟩
    rw [ha.2 _ s.property,hd.2 _ s.property]
    cases C.val.label s.val <;> simp only [rule]
    · exact exists_congr fun i => and_congr_right (child i)
    · exact forall_congr' fun i => imp_congr_right (child i)

private theorem producer {F : ℕ → ℕ → ℕ} (hf : Primrec₂ F) (e : ℕ) :
    ∃ p : ℕ → ℕ → ℕ, Primrec₂ p ∧
      ∀ s n Y, phi (p s n) Y 0 = Part.some (val F e s n Y) := by
  let X : Set ℕ × ℕ → Set ℕ := Prod.fst
  have h : R X Prod.snd Prod.snd := R.input
  obtain ⟨g,hg,eq⟩ := readVal hf (h.map (.const e)) ((h.map fstT_pr).map fstT_pr)
    ((h.map fstT_pr).map sndT_pr) X (fun _ r => r.ask)
  obtain ⟨p,hp,ep⟩ := hg.uniform.parameters
  refine ⟨fun s n => p (pairT s n), hp.comp₂ pairT_pr, ?_⟩
  intro s n Y
  rw [ep]
  simpa [X] using eq (Y,pairT (pairT s n) 0)

theorem evaluation : Expected.evaluation := by
  intro z C
  obtain ⟨F,b,e,hf,step⟩ := selfReference C
  obtain ⟨p,hp,ep⟩ := producer hf e
  refine ⟨p,hp,?_⟩
  intro H hh
  have assigned (n : ℕ) : Assignment C.val (integerInput n) (truth C F e H n) := by
    refine ⟨fun _ h => h.1,?_⟩
    intro s hs
    have dom : code s ∈ (KBOrder.kbCode (field C)).dom := ⟨s,hs,rfl⟩
    have eq (m : ℕ) : F e (arg (code s) n m) ∈ col H (code s) ↔
        succeeds C F b e (prior C H s) s n m :=
      (hh _ _).trans ((and_iff_right dom).trans (step _ s hs n m))
    change (s ∈ nodes C ∧ val F e (code s) n (col H (code s)) = 1) ↔ _
    rw [and_iff_right (show s ∈ nodes C from hs),val,char,char,eq,eq]
    have one (P : Prop) : flag P = 1 ↔ P := by by_cases h : P <;> simp [flag,h]
    rw [one]
    exact decodeSuccess C F b e H s hs n
  have bitEq (n : ℕ) (s : List ℕ) (hs : s ∈ nodes C) :
      characteristic (code '' truth C F e H n) (code s) = val F e (code s) n (col H (code s)) := by
    rw [char,imageCode]
    simp [truth,hs,val,flag]
  constructor
  · intro n
    refine ⟨_,assigned n,?_⟩
    intro s hs
    rw [ep,bitEq n s hs]
    exact Part.mem_some _
  · let X : ℕ → Set ℕ := fun _ => withBase z H
    have h : R X id id := R.input
    have root := h.map (Primrec.const (code []))
    obtain ⟨g,hg,eq⟩ := readVal hf (h.map (.const e)) root h
      (fun _ => col H (code [])) (R.column (z := z) (B := fun _ => H) root)
    obtain ⟨r,hr⟩ := hg.uniform
    refine ⟨r,fun n => ?_⟩
    have mem : integerInput n ∈ denotes C ↔ [] ∈ truth C F e H n := by
      constructor
      · rintro ⟨A,ha,hA⟩
        exact (agree C ha (assigned n) [] C.property.1).mp hA
      · exact fun hn => ⟨_,assigned n,hn⟩
    rw [hr,show g (fullJoin z H) n = Part.some (val F e (code []) n (col H (code []))) from eq n,← bitEq n [] C.property.1,
      char,char,imageCode,Set.mem_ofPred_eq,mem]
    exact Part.mem_some _

end
end PC2D1.FND05.HierarchyEvaluator
