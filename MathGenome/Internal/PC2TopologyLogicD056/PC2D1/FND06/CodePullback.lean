import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CodePullback
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FastCodes

namespace PC2D1.FND06.CodePullback
open FND05 SequenceTrees Lightface BorelSyntax Presented FND04.PairData FND04.Pair
open C05_01 Oracle OracleBlocks StringCodes
open private cyl from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BorelTruth
open private bitJoin bitGraph from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
universe u
set_option maxHeartbeats 1000000
abbrev W := List ℕ
abbrev Leaf := ℕ → ℕ → Label
variable {z : Base} (T : Code z) (r : Bool) (H : Leaf)

def atom (l : Label) := 4 ≤ encode false l
def topLab : Label → Label
  | .test _ => if r then .union else .inter
  | .avoid _ => if r then .inter else .union
  | l => l

def subLab (i : ℕ) : Label → Label
  | .test w => H (code w) i
  | .avoid w => dual (H (code w) i)
  | _ => .no

def extra (s : W) := s ∈ T.val.tree.val ∧ atom (T.val.label s)
def nodes (s : W) := s ∈ T.val.tree.val ∨ extra T s.dropLast

theorem parent {s : W} {i : ℕ} (h : nodes T (s ++ [i])) : s ∈ T.val.tree.val := by
  rcases h with h|h
  · exact T.val.tree.property ⟨_,rfl⟩ h
  · simpa using h.1

def tree : SequenceTrees.Tree ℕ :=
  ⟨{s | nodes T s}, by
    rintro s _ ⟨t,rfl⟩
    change nodes T (s ++ t) → nodes T s
    induction t using List.reverseRecOn with
    | nil => simp
    | append_singleton t i ih =>
      rw [← List.append_assoc]
      exact fun h => ih (.inl (parent T h))⟩

def last (s : W) := read (code s) (s.length - 1)
@[simp] theorem last_eq (s : W) (i : ℕ) : last (s ++ [i]) = i := by
  simp [last, read_code,List.getD_eq_getElem?_getD]

open Classical in
def graft : SyntaxTree :=
  ⟨tree T, fun s => if s ∈ T.val.tree.val then topLab r (T.val.label s)
    else subLab H (last s) (T.val.label s.dropLast)⟩

theorem old {s} (h : s ∈ T.val.tree.val) :
    (graft T r H).label s = topLab r (T.val.label s) := by simp [graft,h]

theorem kids (s : W) (i : ℕ) :
    s ++ [i] ∈ (tree T).val ↔ s ++ [i] ∈ T.val.tree.val ∨ extra T s := by
  change nodes T _ ↔ _
  simp [nodes]

theorem newKid {s : W} (h : extra T s) (i : ℕ) :
    s ++ [i] ∈ (tree T).val ∧ s ++ [i] ∉ T.val.tree.val ∧
    (graft T r H).label (s ++ [i]) = subLab H i (T.val.label s) := by
  have hn : s ++ [i] ∉ T.val.tree.val := by
    intro a
    have o := T.property.2.2.2.2 s i a
    have b := h.2
    cases he : T.val.label s <;> simp_all [operation,atom,encode]
  exact ⟨(kids T s i).mpr (.inr h),hn,by simp [graft,hn]⟩

theorem wf : WellFoundedTree (tree T) := by
  rintro ⟨p,hp⟩
  apply T.property.2.1
  refine ⟨p,fun n => ?_⟩
  have a := hp (n+1)
  rw [BorelSeparator.initSucc] at a
  exact parent T a

theorem op (s : W) (i : ℕ) (h : s ++ [i] ∈ (tree T).val) :
    operation ((graft T r H).label s) := by
  rw [old T r H (parent T h)]
  rcases (kids T s i).mp h with a|a
  · have b := T.property.2.2.2.2 s i a
    cases he : T.val.label s <;> simp_all [operation,topLab]
  · have b := a.2
    cases r <;> cases he : T.val.label s <;> simp_all [operation,topLab,atom,encode]

def lit (Q : W → Prop) (l : Label) :=
  evalRule T.val.tree Q ∅ [] l

variable (Q P : W → Prop)
def Matches : Prop :=
  (∀ n i, ¬ operation (H n i)) ∧ ∀ w : W,
    P w ↔ if r then ∃ i, lit T Q (H (code w) i) else ∀ i, lit T Q (H (code w) i)

theorem leafEq {l : Label} (h : ¬ operation l) (B : Set W) (s : W) :
    evalRule (tree T) Q B s l ↔ lit T Q l := by
  cases l <;> simp_all [operation,evalRule,lit]

theorem auxLeaf {s : W} (_h : nodes T s) (g : s ∉ T.val.tree.val)
    (hh : ∀ n i, ¬ operation (H n i)) :
    ¬ operation ((graft T r H).label s) := by
  simp only [graft,ite_eq_right g]
  cases T.val.label s.dropLast with
  | test w => exact hh _ _
  | avoid w =>
    have a := hh (code w) (last s)
    simp only [subLab]
    cases he : H (code w) (last s) <;> simp_all [dual,operation]
  | _ => simp [subLab,operation]

theorem dualLit {l : Label} (h : ¬ operation l) :
    lit T Q (dual l) ↔ ¬ lit T Q l := by
  cases l <;> simp_all [operation,lit,evalRule,dual]

theorem localEq (m : Matches T r H Q P) (A B : Set W)
    (same : ∀ t ∈ T.val.tree.val, t ∈ B ↔ t ∈ A)
    (add : ∀ t, nodes T t → t ∉ T.val.tree.val → (t ∈ B ↔ lit T Q ((graft T r H).label t)))
    (s : W) (hs : s ∈ T.val.tree.val) :
    evalRule (tree T) Q B s ((graft T r H).label s) ↔
      evalRule T.val.tree P A s (T.val.label s) := by
  rw [old T r H hs]
  have reg (o : operation (T.val.label s)) (i : ℕ) :
      s ++ [i] ∈ (tree T).val ↔ s ++ [i] ∈ T.val.tree.val := by
    rw [kids]
    have hn : ¬ extra T s := by
      intro h
      have a := h.2
      cases he : T.val.label s <;> simp_all [operation,atom,encode]
    simp [hn]
  have sub (h : atom (T.val.label s)) (i : ℕ) :
      s ++ [i] ∈ (tree T).val ∧
      (s ++ [i] ∈ B ↔ lit T Q (subLab H i (T.val.label s))) := by
    obtain ⟨a,b,c⟩ := newKid T r H ⟨hs,h⟩ i
    exact ⟨a,by rw [add _ a b,c]⟩
  cases e : T.val.label s with
  | yes | no => rfl
  | union =>
    apply exists_congr
    intro i
    rw [reg (by rw [e]; trivial)]
    exact and_congr_right (same _)
  | inter =>
    apply forall_congr'
    intro i
    rw [reg (by rw [e]; trivial)]
    exact imp_congr_right (same _)
  | test w =>
    have a := sub (by rw [e]; simp [atom,encode])
    simp only [e,subLab] at a
    cases r <;> simp [topLab,evalRule,fun i => (a i).1,fun i => (a i).2,m.2 w]
  | avoid w =>
    have a := sub (by rw [e]; simp [atom,encode]; omega)
    simp only [e,subLab] at a
    cases r <;> simp [topLab,evalRule,fun i => (a i).1,fun i => (a i).2,m.2 w,
      fun i => dualLit T Q (m.1 (code w) i)]

theorem semantics (m : Matches T r H Q P) :
    holds (graft T r H) Q ↔ holds T.val P := by
  classical
  constructor
  · rintro ⟨B,⟨_,b⟩,h⟩
    let A := B ∩ T.val.tree.val
    have same : ∀ t ∈ T.val.tree.val, t ∈ B ↔ t ∈ A := fun t ht => by simp [A,ht]
    have add : ∀ t, nodes T t → t ∉ T.val.tree.val →
        (t ∈ B ↔ lit T Q ((graft T r H).label t)) :=
      fun t ht hn => (b t ht).trans (leafEq T Q (auxLeaf T r H ht hn m.1) B t)
    exact ⟨A,⟨Set.inter_subset_right,fun s hs => (same s hs).symm.trans
      ((b s (Or.inl hs)).trans (localEq T r H Q P m A B same add s hs))⟩,h,T.property.1⟩
  rintro ⟨A,⟨_,a⟩,h⟩
  let B := {s | nodes T s ∧ if s ∈ T.val.tree.val then s ∈ A else lit T Q ((graft T r H).label s)}
  have same : ∀ t ∈ T.val.tree.val, t ∈ B ↔ t ∈ A := fun t ht => by simp [B,ht,nodes]
  have add : ∀ t, nodes T t → t ∉ T.val.tree.val →
      (t ∈ B ↔ lit T Q ((graft T r H).label t)) := fun t ht hn => by simp [B,ht,hn]
  refine ⟨B,⟨fun _ hb => hb.1,?_⟩,(same _ T.property.1).mpr h⟩
  intro s hs
  by_cases g : s ∈ T.val.tree.val
  · exact (same _ g).trans ((a _ g).trans (localEq T r H Q P m A B same add s g).symm)
  exact (add _ hs g).trans (leafEq T Q (auxLeaf T r H hs g m.1) B s).symm

theorem nameEq (p : Baire) : p ∈ denotes T ↔ holds T.val (fun w => p ∈ cylinder w) := by
  have e : rule T.val.tree p = evalRule T.val.tree (fun w => p ∈ cylinder w) := by
    funext A s l
    cases l <;> rfl
  simp only [denotes,Set.mem_ofPred_eq,Assignment,holds,e]


open MetricNames PrefixOpen
variable {X : Type u} [TopologicalSpace X] (D : Data X)

def digit (q i : ℕ) : Label :=
  let n := fstT i
  let j := sndT i
  let w := decode (dyBall j n)
  if n < length q then
    if j < read q n then .avoid w else if j = read q n then .test w else .yes
  else .yes

theorem digitOK (x : X) : Matches T false digit (balls D x)
    (fun w => canonical D x ∈ cylinder w) := by
  classical
  constructor
  · intro n i
    unfold digit
    dsimp only
    split_ifs <;> simp [operation]
  intro w
  have ball (n j : ℕ) : balls D x (decode (dyBall j n)) ↔ Eligible D x n j := by
    rw [balls,code_decode,← FastCodes.dy D x n j,FastCodes.S,FastCodes.diag]
  have a := Presented.least D x
  dsimp only
  rw [← cyl]
  simp only [Bool.false_eq_true,↓reduceIte]
  constructor
  · intro h i
    simp only [digit]
    split
    · rename_i hn
      split
      · rename_i hj
        change ¬ balls D x _
        rw [ball]
        intro g
        exact (not_lt_of_ge ((h _ hn) ▸ a.2 _ _ g : read (code w) (fstT i) ≤ sndT i)) hj
      split
      · rename_i hj
        change balls D x _
        rw [ball,hj,← h _ hn]
        exact a.1 _
      · trivial
    · trivial
  intro h n hn
  let j := read (code w) n
  have b := h (pairT n j)
  simp only [digit,Machine.left,Machine.right,hn,↓reduceIte,j,lt_self_iff_false] at b
  have le : canonical D x n ≤ j := a.2 n j ((ball n j).mp b)
  apply Nat.le_antisymm le
  by_contra! g
  have c := h (pairT n (canonical D x n))
  simp only [digit,Machine.left,Machine.right,hn,↓reduceIte,show canonical D x n < read (code w) n from g] at c
  exact c ((ball _ _).mpr (a.1 n))

def margin (D : Data X) (q i : ℕ) : Prop :=
  letI := D.metric
  dist (D.centers q.unpair.1) (D.centers (read (sndT i) (fstT i))) <
    (radius q.unpair.2 : ℝ) - error (fstT i)

open Classical in
def witnessLeaf (q i : ℕ) : Label :=
  if fstT i < length (sndT i) ∧ margin D q i then .test (decode (sndT i)) else .no

theorem witnessOK (x : X) (p : Baire) (hp : Strict D p x) :
    Matches T true (witnessLeaf D) (fun w => p ∈ cylinder w) (balls D x) := by
  classical
  constructor
  · intro n i
    unfold witnessLeaf
    split <;> simp [operation]
  intro w
  let := D.metric
  have hx : FastCodes.Names D .arbitrary p x := hp
  rw [balls,← FastCodes.hit_iff D (FastCodes.total hx)
    (fun n i hi => (FastCodes.sound hx hi).le)]
  simp only [↓reduceIte]
  constructor
  · rintro ⟨n,j,(e : p n = j),h⟩
    let u := SequenceTrees.initial p (n+1)
    have a : n < length (code u) := by simp [length_code,u,SequenceTrees.initial]
    have b : p ∈ cylinder u := by
      change SequenceTrees.initial p u.length = u
      rw [show u.length = n+1 by simp only [u,SequenceTrees.initial,List.length_ofFn]]
    have c := (cyl p u).mpr b n a
    refine ⟨pairT n (code u),?_⟩
    simp only [witnessLeaf,margin,Machine.left,Machine.right,a,← c,e,h,
      and_self,↓reduceIte,decode_code]
    exact b
  rintro ⟨i,hi⟩
  unfold witnessLeaf at hi
  split at hi
  · rename_i g
    have eq := (cyl p (decode (sndT i))).mpr hi
    rw [code_decode] at eq
    exact ⟨_,_,eq _ g.1,g.2⟩
  · exact False.elim hi


section
variable {α : Type} {E : Env α} {f g v : α → ℕ}
open Classical in
theorem chooseC {P : α → Prop} (p : C E (fun a => truth (P a))) (h : C E f) (k : C E g) :
    C E (fun a => if P a then f a else g a) := by
  apply (p.pick k h).eq
  intro a
  by_cases b : P a <;> simp [b,truth,characteristic,bit]

theorem ltC (h : C E f) (k : C E g) : C E (fun a => truth (f a < g a)) :=
  h.bin k (truthPR (Primrec.nat_lt.comp .fst .snd)).to₂

theorem eqC (h : C E f) (k : C E g) : C E (fun a => truth (f a = g a)) :=
  h.bin k (truthPR (Primrec.eq.comp .fst .snd)).to₂

def normLab (n b : ℕ) := 2 * (n/2) + if n%2 = b then 0 else 1

theorem normC (h : C E f) (k : C E g) : C E (fun a => normLab (f a) (g a)) := by
  refine h.bin k ?_
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
    (Primrec.nat_div.comp .fst (.const 2)))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 2)) .snd)
      (.const 0) (.const 1))).to₂

theorem normEq (l : Label) (b : Bool) :
    normLab (encode b l) b.toNat = encode false l := by
  cases l <;> cases b <;> simp [normLab,encode,show ∀ n : ℕ, (4 + 2*n + 1)%2 = 1 by intro; omega] <;> omega

theorem negEq (l : Label) :
    normLab (encode false l) 1 = encode false (dual l) := by
  cases l <;> simp [normLab,encode,dual] <;> (try split_ifs) <;> omega

theorem topC {L : α → Label} (h : C E (fun a => encode false (L a))) :
    C E (fun a => encode false (topLab r (L a))) := by
  have p := (h.bin (C.const E 2) Primrec.nat_mod)
  apply (chooseC (ltC h (C.const E 4)) h
    (chooseC (eqC p (C.const E r.toNat)) (C.const E 1) (C.const E 0))).eq
  intro a
  cases L a <;> cases r <;> simp [encode,topLab] <;> split_ifs <;> omega

abbrev Requirement := Base → ℕ → Leaf → Prop
def Effective (R : Requirement) : Prop :=
  ∀ {α : Type} {E : Env α} {Z : α → Base} {c q i : α → ℕ} {L : α → Leaf},
    (∀ a, E.X a = oracle (Z a)) → (∀ a, R (Z a) (c a) (L a)) →
    C E c → C E q → C E i → C E (fun a => encode false (L a (q a) (i a)))

theorem digitEff : Effective (fun _ _ l => l = digit) := by
  intro α E Z c q i L _ hr _ h j
  have d := h.bin j.left read_pr
  have b := j.right.bin j.left FastCodes.dyPR
  have p := (C.const E 4).bin ((C.const E 2).bin b Primrec.nat_mul) Primrec.nat_add
  apply (chooseC (ltC j.left (h.map length_pr))
    (chooseC (ltC j.right d) (p.bin (C.const E 1) Primrec.nat_add)
      (chooseC (eqC j.right d) p (C.const E 2))) (C.const E 2)).eq
  intro a
  rw [hr a]
  simp only [digit]
  split_ifs <;> simp [encode]

def WitnessReq (z : Base) (c : ℕ) (L : Leaf) :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (D : Data X), center z D c ∧ L = witnessLeaf D

theorem emptyRead {Z : α → Base} (hx : ∀ a, E.X a = oracle (Z a)) :
    C E.more (fun a => characteristic (inputOracle (Z a.1) (Fin.elim0 : Reals 0)) a.2) := by
  have i := C.last E
  have t := i.bin (C.const _ 2) Primrec.nat_div
  apply ((i.bin (C.const _ 2) Primrec.nat_mod).pick
    t.query (eqC (C.const _ 0) t.right)).eq
  rintro ⟨a,j⟩
  simp only [Env.more,hx,characteristic,inputOracle,bitJoin,bitGraph]
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with e|e <;>
    simp [e,interleave,truth,characteristic,bit,Bool.toNat]

theorem runCenter {c : ℕ} (h : center z D c) (j k l : ℕ) :
    truth (@dist X D.metric.toDist (D.centers j) (D.centers k) <
      (RationalCodes.rat l : ℝ)) ∈ phi c (inputOracle z (Fin.elim0 : Reals 0))
        (pairT j (pairT k l)) :=
  h (Fin.cons j (Fin.cons k (fun _ : Fin 1 => l)))

open RationalCodes in
theorem witnessEff : Effective WitnessReq.{u} := by
  classical
  intro α E Z c q i L hx hr hc h j
  have d := j.right.bin j.left read_pr
  have t := h.map (Primrec.fst.comp Primrec.unpair)
  have b := h.map (radiusTheorem.2.2.comp (Primrec.snd.comp Primrec.unpair))
  have v := b.bin (j.left.map dyadicTheorem.2.2.1) arithmeticTheorem.2.2.2.1
  have ex (a : α) : ∃ P : ℕ → ℕ → Prop,
      ∃ (X : Type u) (_ : TopologicalSpace X) (D : Data X),
        center (Z a) D (c a) ∧ L a = witnessLeaf D ∧ P = margin D := by
    obtain ⟨X,t,D,hc,e⟩ := hr a
    exact ⟨_,X,t,D,hc,e,rfl⟩
  choose M spec using ex
  have m : C E (fun a => truth (M a (q a) (i a))) := by
    apply hc.simulate (Y := fun a => inputOracle (Z a) (Fin.elim0 : Reals 0)) (t.pair (d.pair v)) (emptyRead hx)
    intro a
    obtain ⟨X,tx,D,hc,_,eq⟩ := spec a
    rw [eq]
    have s := runCenter D hc (q a).unpair.1 (read (sndT (i a)) (fstT (i a)))
      (RationalCodes.code (rat (RationalCodes.code (radius (q a).unpair.2)) -
        rat (RationalCodes.code (2 ^ fstT (i a) : ℚ)⁻¹)))
    simpa only [margin,rat_code,Rat.cast_sub,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,error] using s
  have p := (C.const E 4).bin ((C.const E 2).bin j.right Primrec.nat_mul) Primrec.nat_add
  apply (chooseC ((ltC j.left (j.right.map length_pr)).and m) p (C.const E 3)).eq
  intro a
  obtain ⟨X,tx,D,_,e,eq⟩ := spec a
  rw [eq,e]
  unfold witnessLeaf
  split_ifs <;> simp [encode]
end


structure Request (R : Requirement) where
  Z : Base
  U : Code Z
  e : ℕ
  d : ℕ
  b : Bool
  c : ℕ
  L : Leaf
  hi : indices Z U.val e d b
  hr : R Z c L
  s : W

namespace Request
variable {R : Requirement}
def env (R : Requirement) : Env (Request R) :=
  ⟨fun a => oracle a.Z,fun a => pairT (pack a.e a.d a.b a.c) (code a.s)⟩

theorem word : C (env R) (fun a => code a.s) :=
  (C.input (env R)).right.eq fun a => by simp [env]

theorem par : C (env R) (fun a => code a.s.dropLast) := by
  have p := code_pr.comp (Primrec.list_take.comp
    (Primrec.nat_sub.comp length_pr (.const 1)) decode_pr)
  exact (word.map p).eq fun a => by simp [List.dropLast_eq_take,length_code]

variable {w : Request R → W}
theorem memC (h : C (env R) (fun a => code (w a))) :
    C (env R) (fun a => truth (w a ∈ a.U.val.tree.val)) := by
  have he : C (env R) Request.e :=
    (C.input (env R)).left.left.left.eq fun a => by simp [env,pack]
  apply (he.run h (fun a => a.hi.1 (code (w a)))).eq
  intro a
  rw [BorelSeparator.charEq]
  apply truthEq
  constructor
  · rintro ⟨s,hs,eq⟩
    have g := congrArg decode eq
    simp only [decode_code] at g
    rwa [← g]
  exact fun g => ⟨_,g,rfl⟩

open Classical in
def safe (a : Request R) (s : W) := if s ∈ a.U.val.tree.val then s else []

theorem labC (h : C (env R) (fun a => code (w a))) :
    C (env R) (fun a => encode false (a.U.val.label (safe a (w a)))) := by
  classical
  have hd : C (env R) Request.d :=
    (C.input (env R)).left.left.right.eq fun a => by simp [env,pack]
  have hb : C (env R) (fun a => a.b.toNat) :=
    (C.input (env R)).left.right.left.eq fun a => by simp [env,pack]
  have hs : C (env R) (fun a => code (safe a (w a))) := by
    apply (chooseC (memC h) h (C.const _ 0)).eq
    intro a
    unfold safe
    split_ifs <;> rfl
  have good (a : Request R) : safe a (w a) ∈ a.U.val.tree.val := by
    unfold safe
    split
    · assumption
    · exact a.U.property.1
  exact (normC (hd.run hs (fun a => a.hi.2 _ (good a))) hb).eq fun a => normEq _ _

theorem nodeC : C (env R) (fun a => truth (nodes a.U a.s)) := by
  classical
  have h := (ltC (labC (par (R := R))) (C.const _ 4)).not
  apply (chooseC (memC word) (C.const (env R) 1) ((memC par).and h)).eq
  intro a
  by_cases g : a.s ∈ a.U.val.tree.val
  · simp [g,nodes,truth,characteristic,bit]
  simp only [g,↓reduceIte,nodes,false_or]
  apply truthEq
  apply and_congr_right
  intro b
  simp [safe,b,atom]

open Classical in
theorem labelC (eff : Effective R) :
    C (env R) (fun a => if nodes a.U a.s then encode false ((graft a.U r a.L).label a.s) else 0) := by
  classical
  have hc : C (env R) Request.c :=
    (C.input (env R)).left.right.right.eq fun a => by simp [env,pack]
  have i : C (env R) (fun a => last a.s) := by
    apply (word.bin ((word.map length_pr).bin (C.const _ 1) Primrec.nat_sub) read_pr).eq
    intro a
    simp [last,length_code]
  have p := labC (par (R := R))
  have q := (p.bin (C.const _ 4) Primrec.nat_sub).bin (C.const _ 2) Primrec.nat_div
  have y := eff (E := env R) (Z := Request.Z) (L := Request.L)
    (fun _ => rfl) Request.hr hc q i
  have l := chooseC (ltC p (C.const _ 4)) (C.const _ 3)
    (chooseC (eqC (p.bin (C.const _ 2) Primrec.nat_mod) (C.const _ 0)) y
      (normC y (C.const _ 1)))
  apply (chooseC nodeC (chooseC (memC word) (topC r (labC word)) l) (C.const _ 0)).eq
  intro a
  by_cases hn : nodes a.U a.s
  swap
  · simp [hn]
  simp only [hn,↓reduceIte]
  by_cases g : a.s ∈ a.U.val.tree.val
  · simp [g,safe,graft]
  simp only [g,↓reduceIte,graft]
  by_cases t : a.s.dropLast ∈ a.U.val.tree.val
  · simp only [safe,t,↓reduceIte]
    cases a.U.val.label a.s.dropLast <;>
      simp only [subLab,negEq] <;> simp [encode,show ∀ n : ℕ, (4 + 2*n - 3)/2 = n by intro; omega]
    split_ifs <;> omega
  · exact (t ((hn.resolve_left g).1)).elim
end Request


theorem specialize {R : Requirement} {f : Request R → ℕ}
    (h : C (Request.env R) f) :
    ∃ k : ℕ → ℕ, Primrec k ∧ ∀ a : Request R,
      f a ∈ phi (k (pack a.e a.d a.b a.c)) (oracle a.Z) (code a.s) := by
  obtain ⟨_,p,t⟩ := h
  obtain ⟨k,hk,e⟩ := p.uniform.parameters
  exact ⟨k,hk,fun a => Part.eq_some_iff.mp ((e _ _ _).trans (t a))⟩

theorem compile {R : Requirement} (eff : Effective R) :
    ∃ k l : ℕ → ℕ, Primrec k ∧ Primrec l ∧
      ∀ {z : Base} (T : Code z) (e d : ℕ) (b : Bool) (c : ℕ) (H : Leaf),
        indices z T.val e d b → R z c H →
        indices z (graft T r H) (k (pack e d b c)) (l (pack e d b c)) false := by
  classical
  obtain ⟨k,hk,f⟩ := specialize (Request.nodeC (R := R))
  obtain ⟨l,hl,g⟩ := specialize (Request.labelC r eff)
  refine ⟨k,l,hk,hl,?_⟩
  intro z T e d b c H hi hr
  constructor
  · intro q
    have h := f ⟨z,T,e,d,b,c,H,hi,hr,decode q⟩
    simp only [code_decode] at h
    rw [BorelSeparator.charEq,truthEq (show q ∈ code '' (graft T r H).tree.val ↔
        nodes T (decode q) from ?_)]
    · exact h
    constructor
    · rintro ⟨s,hs,rfl⟩
      rw [decode_code]
      exact hs
    exact fun hn => ⟨_,hn,code_decode q⟩
  intro s hs
  have h := g ⟨z,T,e,d,b,c,H,hi,hr,s⟩
  simpa only [show nodes T s from hs,↓reduceIte] using h

theorem valid {e d : ℕ} (h : indices z (graft T r H) e d false) :
    BorelSyntax.Valid z (graft T r H) :=
  ⟨Or.inl T.property.1,wf T,⟨e,h.1⟩,⟨false,d,h.2⟩,op T r H⟩

theorem forward : Expected.forward.{u} := by
  obtain ⟨k,l,hk,hl,f⟩ := compile (R := fun _ _ l => l = digit) false digitEff
  refine ⟨k,l,hk,hl,?_⟩
  intro z T e d b hi
  have h := f T e d b 0 digit hi rfl
  refine ⟨⟨_,valid T false digit h⟩,h,?_⟩
  intro X t D x
  exact (semantics T false digit _ _ (digitOK T D x)).trans (nameEq T _).symm

theorem backward : Expected.backward.{u} := by
  obtain ⟨k,l,hk,hl,f⟩ := compile true witnessEff.{u}
  refine ⟨k,l,hk,hl,?_⟩
  intro X t z D c hc T e d b hi
  have h := f T e d b c (witnessLeaf D) hi ⟨X,t,D,hc,rfl⟩
  let U : Code z := ⟨_,valid T true (witnessLeaf D) h⟩
  refine ⟨U,h,?_⟩
  intro x p hp
  exact (nameEq U p).trans (semantics T true (witnessLeaf D) _ _ (witnessOK T D x p hp))

theorem translation : Expected.translation.{u} := by
  intro X t z D h T
  obtain ⟨e,he⟩ := T.property.2.2.1
  obtain ⟨b,d,hd⟩ := T.property.2.2.2.1
  obtain ⟨c,hc⟩ := h.1
  obtain ⟨_,_,_,_,f⟩ := forward.{u}
  obtain ⟨_,_,_,_,g⟩ := backward.{u}
  obtain ⟨U,_,hu⟩ := f T e d b ⟨he,hd⟩
  obtain ⟨V,_,hv⟩ := g D c (fun a => hc a Fin.elim0) T e d b ⟨he,hd⟩
  exact ⟨⟨U,Set.ext (hu D)⟩,V,hv⟩

end
end PC2D1.FND06.CodePullback

