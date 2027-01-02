import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SplitTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinaryTrees

namespace PC2D1.FND05.SplitTree
open SequenceTrees BinaryTrees OracleBlocks FND04.PairData FND04.Pair
noncomputable section
open scoped List
@[simp] theorem initLen (a : Cantor) (n : ℕ) : (initial a n).length = n := by
  simp [initial]

theorem initStep (a : Cantor) (n : ℕ) :
    initial a (n+1) = initial a n ++ [a n] := by
  rw [initial, List.ofFn_succ', List.concat_eq_append]
  rfl

theorem below {s t : BitWord} {P : Cantor} (h : s <+: t)
    (ht : P ∈ SequenceTrees.cylinder t) : P ∈ SequenceTrees.cylinder s := by
  change initial P s.length = s
  change initial P t.length = t at ht
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hh := List.prefix_iff_getElem?.mp h i hj
  rw [← ht] at hh -- dependent rewrite
  simpa [initial, Nat.lt_of_lt_of_le hj h.length_le] using hh

theorem monoChain (w : ℕ → BitWord) (h : ∀ n, w n <+: w (n+1)) :
    ∀ {n m}, n ≤ m → w n <+: w m := by
  intro n m l
  induction l with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (h _)

theorem Embedding.mono (T : Embedding) {s t} (h : s <+: t) :
    T.node s <+: T.node t ∧ (T.node s).length + (t.length - s.length) ≤ (T.node t).length := by
  obtain ⟨u,rfl⟩ := h
  suffices ∀ v : BitWord, T.node s <+: T.node (s ++ v) ∧
      (T.node s).length + v.length ≤ (T.node (s ++ v)).length by simpa using this u
  intro v
  induction v generalizing s with
  | nil => simp
  | cons b v ih =>
    rw [show b :: v = [b] ++ v by rfl, ← List.append_assoc]
    obtain ⟨p,q⟩ := ih (s := s ++ [b])
    obtain ⟨r,u'⟩ := T.grows s b
    exact ⟨r.trans p, by simp only [List.length_append,List.length_singleton]; omega⟩

theorem Embedding.len (T : Embedding) (s) : s.length ≤ (T.node s).length := by
  have h := (T.mono (List.nil_prefix : [] <+: s)).2
  simp at h
  omega

theorem liftPath (T S : Embedding) (g : BitWord → BitWord)
    (eq : ∀ s, S.node s = T.node (g s))
    (hg : ∀ s b, g s <+: g (s ++ [b]) ∧ (g s).length < (g (s ++ [b])).length) :
    Subtree S T := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s,rfl⟩
    exact ⟨g s,(eq s).symm⟩
  rintro P ⟨a,ha⟩
  let w := fun n => g (initial a n)
  have step : ∀ n, w n <+: w (n+1) ∧ (w n).length < (w (n+1)).length := by
    intro n
    unfold w
    rw [initStep]
    exact hg _ _
  have len : ∀ n, n ≤ (w n).length := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => exact Nat.lt_of_le_of_lt ih (step n).2
  let b : Cantor := fun i => (w (i+1))[i]'(len (i+1))
  refine ⟨b,fun n => ?_⟩
  have hh : initial b n <+: w n := by
    apply List.prefix_iff_getElem.mpr
    refine ⟨by simpa using len n,?_⟩
    intro i hi
    rw [initLen] at hi
    simpa [initial,b] using (monoChain w (fun j => (step j).1) hi).getElem (len (i+1))
  apply below (T.mono hh).1
  rw [show T.node (w n) = _ from (eq _).symm]
  exact ha n


theorem boolBit (b : Bool) [Decidable (b = true)] : b = decide (b = true) :=
  Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

theorem bitAt {P : Cantor} {s : BitWord} (h : P ∈ SequenceTrees.cylinder s)
    {i : ℕ} (hi : i < s.length) : Oracle.finite s i = some (Oracle.bit (asSet P) i) := by
  change initial P s.length = s at h
  unfold Oracle.finite
  conv => lhs; rw [← h]
  simp [initial,hi,Oracle.bit,asSet]
  exact @boolBit (P i) (Classical.propDecidable (i ∈ asSet P))

theorem transfer {a b : Oracle.Answers} {e x y}
    (h : y ∈ Oracle.eval e a x)
    (hab : ∀ i v, a i = some v → b i = some v) : y ∈ Oracle.eval e b x := by
  rw [Oracle.exactness.2.2] at *
  obtain ⟨s,l,p,q⟩ := h
  exact ⟨s,l,p,fun z hz => hab _ _ (q z hz)⟩

theorem extendRun {e x y} {s t : BitWord} (h : y ∈ Oracle.phiPrefix e s x)
    (p : s <+: t) : y ∈ Oracle.phiPrefix e t x := by
  apply transfer h
  intro i v hv
  obtain ⟨u,rfl⟩ := p
  unfold Oracle.finite at *
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).choose]
  exact hv

theorem onPath {e x y P s f} (h : y ∈ Oracle.phiPrefix e s x)
    (hp : P ∈ SequenceTrees.cylinder s) (hf : Oracle.computes e (asSet P) f) :
    f x = y := by
  apply Part.mem_unique (hf x)
  apply transfer h
  intro i v hv
  exact (bitAt hp (List.getElem?_eq_some_iff.mp hv).choose).symm.trans hv

theorem witness (S : Embedding) {a P : Cantor}
    (ha : ∀ n, P ∈ SequenceTrees.cylinder (S.node (initial a n)))
    {e f} (hf : Oracle.computes e (asSet P) f) (x : ℕ) :
    ∃ w t, Oracle.phiPrefixStage e (S.node w) x t = some (f x) := by
  obtain ⟨t,l,p,q⟩ := (Oracle.exactness.2.2 _ _ _ _).mp (hf x)
  let w := initial a (Oracle.use l)
  have h : f x ∈ Oracle.phiPrefix e (S.node w) x := by
    apply (Oracle.exactness.2.2 _ _ _ _).mpr
    refine ⟨t,l,p,fun z hz => ?_⟩
    have hle := S.len w
    simp [w] at hle
    exact (bitAt (ha _) (lt_of_lt_of_le (Oracle.lt_use hz) hle)).trans (q z hz)
  exact ⟨w,(Oracle.mem_eval_iff _ _ _ _).mp h⟩

open Encodable
theorem select {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    (test : A → B → Option C) (hc : Computable₂ test)
    (ht : ∀ a, ∃ b c, test a b = some c) :
    ∃ f : A → C, Computable f ∧ ∀ a, ∃ b, test a b = some (f a) := by
  let g := fun a n => (decode (α := B) n).bind (test a)
  have cg : Computable₂ g := Computable.bind_decode_iff.mpr hc
  have d (a) : (Nat.rfindOpt (g a)).Dom := by
    obtain ⟨b,c,h⟩ := ht a
    exact Nat.rfindOpt_dom.mpr ⟨encode b,c,by simp [g,h]⟩
  refine ⟨fun a => (Nat.rfindOpt (g a)).get (d a),
    (Partrec.rfindOpt cg).of_eq_tot (fun a => Part.get_mem _),fun a => ?_⟩
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (Part.get_mem (d a))
  unfold g at hn
  cases h : decode (α := B) n with
  | none => simp [h] at hn
  | some b => exact ⟨b,by simpa [h] using hn⟩

theorem simComp {A : Type} [Primcodable A] (T : Embedding) (e : ℕ)
    {u : A → BitWord} {x t : A → ℕ} (hu : Computable u) (hx : Computable x)
    (ht : Computable t) :
    Computable fun a => Oracle.phiPrefixStage e (T.node (u a)) (x a) (t a) :=
  (Oracle.primitive.1.to_comp.comp ((Computable.const e).pair
    ((T.effective.comp hu).pair (hx.pair ht)))).of_eq (fun _ => rfl)

abbrev Trial := BitWord × ℕ × ℕ
abbrev Data := ℕ × Trial × Trial

def valid (T : Embedding) (e : ℕ) (s : BitWord) (d : Data) : Prop :=
  Oracle.phiPrefixStage e (T.node (s ++ d.2.1.1)) d.1 d.2.1.2.1 = some d.2.1.2.2 ∧
  Oracle.phiPrefixStage e (T.node (s ++ d.2.2.1)) d.1 d.2.2.2.1 = some d.2.2.2.2 ∧
  d.2.1.2.2 ≠ d.2.2.2.2

set_option maxHeartbeats 800000 in
theorem testComp (T : Embedding) (e : ℕ) :
    ∃ g : BitWord → Data → Option Data, Computable₂ g ∧
      ∀ s d z, g s d = some z ↔ valid T e s d ∧ d = z := by
  let check := fun (p : Option ℕ × Option ℕ × ℕ × ℕ) =>
    decide (p.1 = some p.2.2.1 ∧ p.2.1 = some p.2.2.2 ∧ ¬ p.2.2.1 = p.2.2.2)
  have hc : Primrec check := by
    apply PrimrecPred.decide
    exact (Primrec.eq.comp .fst (Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp .snd)))).and
      ((Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))).and
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) (Primrec.snd.comp (Primrec.snd.comp .snd))).not)
  let params := fun (p : BitWord × Data) =>
    (Oracle.phiPrefixStage e (T.node (p.1 ++ p.2.2.1.1)) p.2.1 p.2.2.1.2.1,
     Oracle.phiPrefixStage e (T.node (p.1 ++ p.2.2.2.1)) p.2.1 p.2.2.2.2.1,
     p.2.2.1.2.2,p.2.2.2.2.2)
  have hp : Computable params := by
    have l : Computable (fun p : BitWord × Data => p.2.2.1) := Computable.fst.comp (Computable.snd.comp .snd)
    have r : Computable (fun p : BitWord × Data => p.2.2.2) := Computable.snd.comp (Computable.snd.comp .snd)
    exact (simComp T e (Computable.list_append.comp .fst (Computable.fst.comp l))
      (Computable.fst.comp .snd) (Computable.fst.comp (Computable.snd.comp l))).pair
      ((simComp T e (Computable.list_append.comp .fst (Computable.fst.comp r))
      (Computable.fst.comp .snd) (Computable.fst.comp (Computable.snd.comp r))).pair
      ((Computable.snd.comp (Computable.snd.comp l)).pair (Computable.snd.comp (Computable.snd.comp r))))
  refine ⟨fun s d => cond (check (params (s,d))) (some d) none,
    ((hc.to_comp.comp hp).cond (Computable.option_some.comp .snd) (.const none)).to₂,?_⟩
  intro s d z
  by_cases h : valid T e s d
  · have hv : check (params (s,d)) = true := decide_eq_true h
    simp [hv,h]
  · have hv : check (params (s,d)) = false := decide_eq_false h
    simp [hv,h]

theorem cone (T : Embedding) (s : BitWord) : ∃ S : Embedding,
    Subtree S T ∧ ∀ v, S.node v = T.node (s ++ v) := by
  let S : Embedding := {
    node := fun v => T.node (s ++ v)
    effective := T.effective.comp (Computable.list_append.comp (.const s) .id)
    grows := fun v b => by simpa using T.grows (s ++ v) b
    separates := fun v => by simpa using T.separates (s ++ v) }
  exact ⟨S,liftPath T S (s ++ ·) (fun _ => rfl) (fun v b => by
    rw [← List.append_assoc]
    exact ⟨List.prefix_append _ _, by simp⟩),fun _ => rfl⟩

theorem noSplit (T : Embedding) (e : ℕ) (s : BitWord)
    (h : ¬ ∃ d, valid T e s d) (S : Embedding)
    (hs : ∀ v, S.node v = T.node (s ++ v)) {P f}
    (hp : Path S P) (hf : Oracle.computes e (asSet P) f) : Computable f := by
  obtain ⟨a,ha⟩ := hp
  let test := fun x (b : BitWord × ℕ) => Oracle.phiPrefixStage e (S.node b.1) x b.2
  have hc : Computable₂ test :=
    (simComp S e (Computable.fst.comp .snd) .fst (Computable.snd.comp .snd)).to₂
  have w := witness S ha hf
  obtain ⟨g,cg,hg⟩ := select test hc (fun x => by
    obtain ⟨u,t,hu⟩ := w x
    exact ⟨(u,t),f x,hu⟩)
  apply cg.of_eq
  intro x
  obtain ⟨⟨v,r⟩,hv⟩ := hg x
  change Oracle.phiPrefixStage e (S.node v) x r = _ at hv
  obtain ⟨u,t,hu⟩ := w x
  rw [hs] at hv hu
  by_contra ne
  exact h ⟨(x,(v,r,g x),u,t,f x),hv,hu,ne⟩

def child (d : Data) (b : Bool) := if b then d.2.2.1 else d.2.1.1

theorem incompatible {T e s d} (h : valid T e s d) :
    let u := T.node (s ++ child d false)
    let v := T.node (s ++ child d true)
    ¬ u <+: v ∧ ¬ v <+: u := by
  have l := (Oracle.mem_eval_iff e (Oracle.finite (T.node (s ++ d.2.1.1))) d.1
    d.2.1.2.2).mpr ⟨_,h.1⟩
  have r := (Oracle.mem_eval_iff e (Oracle.finite (T.node (s ++ d.2.2.1))) d.1
    d.2.2.2.2).mpr ⟨_,h.2.1⟩
  exact ⟨fun p => h.2.2 (Part.mem_unique (extendRun l p) r),
    fun p => h.2.2 (Part.mem_unique l (extendRun r p))⟩


def next (D : BitWord → Data) (s : BitWord) (b : Bool) := s ++ child (D s) b

theorem nextComp {D : BitWord → Data} (hc : Computable D) : Computable₂ (next D) := by
  have h : Computable (fun p : BitWord × Bool => (D p.1).2) :=
    Computable.snd.comp (hc.comp Computable.fst)
  apply (Computable.list_append.comp Computable.fst
    (Computable.cond Computable.snd (Computable.fst.comp (Computable.snd.comp h))
      (Computable.fst.comp (Computable.fst.comp h)))).of_eq
  rintro ⟨s,b⟩
  cases b <;> rfl

def walk (D : BitWord → Data) (w : BitWord) := w.foldl (next D) []

theorem walkStep (D w b) : walk D (w ++ [b]) = next D (walk D w) b := by
  simp [walk]

theorem walkComp {D : BitWord → Data} (hc : Computable D) : Computable (walk D) := by
  let step := fun (w : BitWord) (p : ℕ × BitWord) =>
    next D p.2 (w[p.1]?.getD false)
  have hs : Computable₂ step := (nextComp hc).comp (Computable.snd.comp .snd)
    ((Computable.list_getElem?.comp .fst (Computable.fst.comp .snd)).option_getD (.const false))
  apply (Computable.nat_rec Computable.list_length (Computable.const []) hs).of_eq
  intro w
  suffices ∀ n, n ≤ w.length →
      Nat.rec (motive := fun _ => BitWord) [] (fun i v => step w (i,v)) n =
        walk D (w.take n) by simpa using this w.length le_rfl
  intro n hn
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [List.take_succ_eq_append_getElem (show n < w.length from hn),walkStep]
    simp only [ih (by omega),step,List.getElem?_eq_getElem (show n < w.length from hn),Option.getD_some]


theorem splitTree (T : Embedding) (e : ℕ) (D : BitWord → Data)
    (hc : Computable D) (hd : ∀ s, valid T e s (D s)) :
    ∃ S : Embedding, Subtree S T ∧ ∀ w, S.node w = T.node (walk D w) := by
  have h : ∀ w b, walk D w <+: walk D (w ++ [b]) ∧
      (walk D w).length < (walk D (w ++ [b])).length := by
    intro w b
    rw [walkStep]
    generalize walk D w = s
    have p (i) : s <+: next D s i := List.prefix_append _ _
    refine ⟨p b,lt_of_not_ge fun le => ?_⟩
    have he := (p b).eq_of_length_le le
    have hi := incompatible (hd s)
    cases b
    · exact hi.1 ((congrArg T.node he) ▸ (T.mono (p true)).1 : T.node (next D s false) <+: _)
    · exact hi.2 ((congrArg T.node he) ▸ (T.mono (p false)).1 : T.node (next D s true) <+: _)
  let S : Embedding := {
    node := fun w => T.node (walk D w)
    effective := T.effective.comp (walkComp hc)
    grows := fun w b => by
      obtain ⟨p,l⟩ := h w b
      obtain ⟨q,r⟩ := T.mono p
      exact ⟨q,by omega⟩
    separates := fun w => by
      rw [walkStep,walkStep]
      exact incompatible (hd _) }
  exact ⟨S,liftPath T S (walk D) (fun _ => rfl) h,fun _ => rfl⟩

def Rel (X : Set ℕ) (f : ℕ → ℕ) := Oracle.functionReducible f X

theorem Rel.ofComp {X} {f : ℕ → ℕ} (h : Computable f) : Rel X f := by
  obtain ⟨i,hi⟩ := C01_06.acceptable.1 _ h
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  exact ⟨k i,fun x => by rw [Oracle.phi,(hk i).2,hi]; exact Part.mem_some _⟩

theorem Rel.uniformAt {X f} (h : Rel X f) :
    ∃ g : Family, Uniform g ∧ ∀ x, g X x = Part.some (f x) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨Oracle.phi i,⟨i,fun _ _ => rfl⟩,fun x => Part.eq_some_iff.mpr (hi x)⟩

theorem Rel.comp {X f g} (hf : Rel X f) (hg : Rel X g) : Rel X (fun n => f (g n)) := by
  obtain ⟨a,ha,ea⟩ := hf.uniformAt
  obtain ⟨b,hb,eb⟩ := hg.uniformAt
  obtain ⟨i,hi⟩ := (composition _ _ hb ha).1
  exact ⟨i,fun x => by simp [hi,eb,ea]⟩

theorem Rel.pair {X f g} (hf : Rel X f) (hg : Rel X g) : Rel X (fun n => pairT (f n) (g n)) := by
  obtain ⟨a,ha,ea⟩ := hf.uniformAt
  obtain ⟨b,hb,eb⟩ := hg.uniformAt
  obtain ⟨i,hi⟩ := (composition _ _ ha hb).2
  exact ⟨i,fun x => by simp [hi,eb,ea]⟩


theorem Rel.iter {X f} (hf : Rel X f) (v : ℕ → ℕ) (step : ∀ n, v (n+1) = f (v n)) :
    Rel X v := by
  obtain ⟨g,hg,eg⟩ := (Rel.ofComp (X := X) (Computable.const (v 0) : Computable fun _ : ℕ => v 0)).uniformAt
  obtain ⟨h,hh,eh⟩ := (hf.comp (Rel.ofComp (sndT_pr.comp sndT_pr).to_comp)).uniformAt
  obtain ⟨i,hi⟩ := recursion g h hg hh
  have r : Rel X (fun z => v (sndT z)) := by
    -- Start at the constant base independently of the first parameter.
    refine ⟨i,fun z => ?_⟩
    rw [hi]
    change v (sndT z) ∈ iteration g h X (fstT z) (sndT z)
    generalize sndT z = n
    induction n with
    | zero => rw [iteration,eg]; simp
    | succ n ih =>
      rw [iteration,Part.eq_some_iff.mpr ih,Part.bind_some,eh]
      simp [step n,Machine.right]
  simpa only [Machine.right,id] using
    r.comp (Rel.ofComp (pairT_pr.comp (Primrec.const 0) Primrec.id).to_comp)

def unpack (n : ℕ) : BitWord := (decode n).getD []

theorem unpackComp : Computable unpack :=
  Computable.decode.option_getD (.const [])

@[simp] theorem unpack_code (s : BitWord) : unpack (encode s) = s := by
  simp [unpack]

def query (D : BitWord → Data) (n : ℕ) : ℕ :=
  pairT (D (unpack n)).1 (D (unpack n)).2.1.2.2

def move (D : BitWord → Data) (z : ℕ) : ℕ :=
  encode (next D (unpack (fstT z)) (decide (sndT z = 0)))

theorem moveRel (X : Set ℕ) {D : BitWord → Data} (hc : Computable D) :
    Rel X (fun n => move D (pairT n (Oracle.characteristic X (query D n)))) := by
  have a := hc.comp unpackComp
  have cq : Computable (query D) :=
    pairT_pr.to_comp.comp (Computable.fst.comp a)
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp (Computable.snd.comp a))))
  have cm : Computable (move D) := Computable.encode.comp
    ((nextComp hc).comp (unpackComp.comp fstT_pr.to_comp)
      (Primrec.eq.decide.comp sndT_pr (.const 0)).to_comp)
  obtain ⟨i,hi⟩ := basic.2
  have ask : Rel X (Oracle.characteristic X) := ⟨i,fun x => by simp [hi]⟩
  exact (Rel.ofComp cm).comp ((Rel.ofComp Computable.id).pair (ask.comp (.ofComp cq)))


theorem charZero (X : Set ℕ) (x : ℕ) : Oracle.characteristic X x = 0 ↔ x ∉ X := by
  classical
  by_cases h : x ∈ X <;> simp [Oracle.characteristic,Oracle.bit,h]

theorem chooseBit {T e s d P f} (h : valid T e s d) (hf : Oracle.computes e (asSet P) f)
    (b : Bool) (hp : P ∈ SequenceTrees.cylinder (T.node (s ++ child d b))) :
    decide (Oracle.characteristic (graph f) (pairT d.1 d.2.1.2.2) = 0) = b := by
  cases b
  · have hy := onPath (e := e) (x := d.1) (y := d.2.1.2.2)
      ((Oracle.mem_eval_iff _ _ _ _).mpr ⟨_,h.1⟩) hp hf
    simp [charZero,sequences.1,hy]
  · have hy := onPath (e := e) (x := d.1) (y := d.2.2.2.2)
      ((Oracle.mem_eval_iff _ _ _ _).mpr ⟨_,h.2.1⟩) hp hf
    simp [charZero,sequences.1,hy,Ne.symm h.2.2]

def readBit (T : Embedding) (z : ℕ) :=
  ((T.node (unpack (fstT z)))[sndT z]?.getD false).toNat

theorem readComp (T : Embedding) : Computable (readBit T) :=
  (Primrec.dom_finite Bool.toNat).to_comp.comp
    ((Computable.list_getElem?.comp (T.effective.comp (unpackComp.comp fstT_pr.to_comp))
      sndT_pr.to_comp).option_getD (.const false))

theorem recover (T S : Embedding) (e : ℕ) (D : BitWord → Data)
    (hc : Computable D) (hd : ∀ s, valid T e s (D s))
    (hs : ∀ w, S.node w = T.node (walk D w)) {P f}
    (hp : Path S P) (hf : Oracle.computes e (asSet P) f) :
    Oracle.turingLE (asSet P) (graph f) := by
  obtain ⟨a,ha⟩ := hp
  let v := fun n => encode (walk D (initial a n))
  have hv : Rel (graph f) v := by
    apply (moveRel (graph f) hc).iter
    intro n
    have h := ha (n+1)
    rw [hs,initStep,walkStep] at h
    have pick := chooseBit (hd _) hf (a n) h
    simp only [v,initStep,walkStep,move,Machine.left,Machine.right,unpack_code,query,pick]
  have r := (Rel.ofComp (X := graph f) (readComp T)).comp
    ((hv.comp (.ofComp Computable.succ)).pair (.ofComp Computable.id))
  have eq : (fun i => readBit T (pairT (v (i+1)) i)) = Oracle.characteristic (asSet P) := by
    funext i
    have l := S.len (initial a (i+1))
    rw [initLen] at l
    have hb := bitAt (ha (i+1)) (i := i) l
    rw [hs] at hb
    unfold Oracle.finite at hb
    simp [readBit,v,hb,Oracle.characteristic]
  rw [Oracle.turingLE,← eq]
  exact r

theorem thinning : Expected.thinning := by
  intro T e
  by_cases h : ∀ s, ∃ d, valid T e s d
  · obtain ⟨g,hg,eg⟩ := testComp T e
    obtain ⟨D,hc,H⟩ := select g hg (fun s => by
      obtain ⟨d,hd⟩ := h s
      exact ⟨d,d,(eg _ _ _).mpr ⟨hd,rfl⟩⟩)
    have hd (s) : valid T e s (D s) := by
      obtain ⟨d,p⟩ := H s
      obtain ⟨q,rfl⟩ := (eg _ _ _).mp p
      exact q
    obtain ⟨S,sub,hs⟩ := splitTree T e D hc hd
    exact ⟨S,sub,fun _ _ hp hf => Or.inr (recover T S e D hc hd hs hp hf)⟩
  · obtain ⟨s,hn⟩ := not_forall.mp h
    obtain ⟨S,sub,hs⟩ := cone T s
    exact ⟨S,sub,fun _ _ hp hf => Or.inl (noSplit T e s hn S hs hp hf)⟩

end
end PC2D1.FND05.SplitTree
