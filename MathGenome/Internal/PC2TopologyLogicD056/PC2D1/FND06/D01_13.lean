import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_13
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.D01_13
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute Core.Recursion
open RankSearch RankSearch.Internal
open private minimalOfRanking from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsoluteTree
universe u

theorem trees : Expected.trees.{u} := AbsoluteTree.absolute

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o r x a : M}

private theorem forgetChoice (H : SetTheory.models E Core.ZFC) : modelsZF E :=
  fun σ h => H σ (Set.mem_insert_of_mem _ h)

private theorem boundedWitness (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (hx : Maps E x o o) (h : Holds E o r x) :
    ∃ a, isOrdSet E a ∧ (∃ b, E b a) ∧ CountableIn E o a ∧ Witness E o r a (some x) := by
  obtain ⟨y,hy,R,hR,wf⟩ := h
  obtain ⟨Q,hQ,boundQ⟩ := internalBound E H o ho r x y hx hy
  have wfQ : minimalProperty E o Q := by
    intro B subB ne
    obtain ⟨i,hi,mn⟩ := wf B subB ne
    exact ⟨i,hi,fun j hj e => mn j hj ((hR j i).mpr ((hQ j i).mp e))⟩
  obtain ⟨a,ord,pos,ct,l,cert⟩ := boundQ.mp wfQ
  exact ⟨a,ord,pos,ct,x,y,l,hx,hy,fun _ eq => Option.some.inj eq,cert⟩

/-- The labels may range over an uncountable ordinal here. -/
private theorem ofWitness (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (ha : isOrdSet E a) (h : Witness E o r a (some x)) : Holds E o r x := by
  obtain ⟨u,y,l,hu,hy,fixed,⟨g,b⟩,dec⟩ := h
  have eq : u = x := fixed x rfl
  subst u
  obtain ⟨R,hr,_⟩ := internalBound E H o ho r x y hu hy
  refine ⟨y,hy,R,hr,?_⟩
  exact minimalOfRanking (forgetChoice H) (f := l) ⟨g,fun i _ z v =>
    ⟨ordMember ha (b i z v), fun j _ e t w => dec j i ((hr j i).mp e).2.2 t z w v⟩⟩

theorem sigma12 : Expected.sigma12.{u} := by
  intro N _ F H S hS o ho contains r x hx
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub F S) Core.ZFC := hS.2.2
  have d : Down F S := hS.2.1
  have Z := forgetChoice H
  have up := omegaUp Z d ho
    (fun i hi => ((omegaOrder _ (forgetChoice I) o ho).2 i hi).2.2.1)
  have hx' : Maps F x.val o.val o.val := (finiteIff d o o x).mp hx
  have compare (a : S) (ha : isOrdSet (sub F S) a) (pos : ∃ b, sub F S b a) :
      Witness (sub F S) o r a (some x) ↔ Witness F o.val r.val a.val (some x.val) := by
    have fixed : ∀ z, some x = some z → Maps (sub F S) z o o := by
      rintro z eq
      exact Option.some.inj eq ▸ hx
    obtain ⟨⟨A,R,tree⟩,inside⟩ := internalSearch _ I o ho r a ha pos (some x) fixed
    obtain ⟨tree',branches⟩ := transfer F H S hS o ho r a ha pos (some x) fixed A R tree
    have outside := (internalSearch F H o.val up r.val a.val ((ordIff Z d a).mp ha)
      ⟨pos.choose.val,pos.choose_spec⟩ (some x.val)
      (fun _ eq => Option.some.inj eq ▸ hx')).2 A.val R.val tree'
    exact (inside A R tree).symm.trans (branches.trans outside)
  constructor
  · intro h
    obtain ⟨a,ha,pos,_,w⟩ := boundedWitness I ho hx h
    exact ofWitness H up ((ordIff Z d a).mp ha) ((compare a ha pos).mp w)
  · intro h
    obtain ⟨a,ha,⟨b,hb⟩,ct,w⟩ := boundedWitness H up hx' h
    have mem := contains a ha ct
    let α : S := ⟨a,mem⟩
    have ord := (ordIff Z d α).mpr ha
    exact ofWitness I ho ord ((compare α ord ⟨⟨b,d _ _ hb mem⟩,hb⟩).mpr w)


open FND05 FND05.Register
open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private voidEq nextEq cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private theorem finiteSet (Z : modelsZF E) (hz : voidSet E x)
    {s : Set M} (hs : s.Finite) : ∃ b, ∀ t, E t b ↔ t ∈ s := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨x,fun t => iff_of_false (hz t) id⟩
  | @insert a s _ _ ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := two Z a a
    obtain ⟨d,hd⟩ := two Z c b
    obtain ⟨e,he⟩ := unionSet Z d
    unfold twoSet at hc hd
    exact ⟨e,fun t => by simp [he,hd,hc,hb,or_and_right,exists_or]⟩

private theorem finiteGraph (Z : modelsZF E) (hz : voidSet E x)
    {s : Set (M × M)} (hs : s.Finite) :
    ∃ b, ∀ i j, graphValue E b i j ↔ (i,j) ∈ s := by
  choose p hp _ using fun a : M × M => pairExists E Z a.1 a.2
  obtain ⟨b,hb⟩ := finiteSet Z hz (hs.image p)
  refine ⟨b,fun i j => ⟨?_,fun h => ⟨_,(hb _).mpr ⟨_,h,rfl⟩,hp (i,j)⟩⟩⟩
  rintro ⟨w,hw,kw⟩
  obtain ⟨⟨c,d⟩,h,rfl⟩ := (hb w).mp hw
  obtain ⟨rfl,rfl⟩ := (pairEquality E Z c d i j _ _ (hp (c,d)) kw).mp rfl
  exact h

variable {ν : ℕ → M}
private theorem numUnique (Z : modelsZF E) {μ : ℕ → M}
    (h : Numerals E o ν) (k : Numerals E o μ) : ν = μ := by
  funext n
  induction n with
  | zero => exact voidEq Z h.1 k.1
  | succ n ih => exact nextEq Z (ih ▸ h.2.1 n : nextSet E (μ n) (ν (n+1))) (k.2.1 n)

private theorem injectNum (Z : modelsZF E) (ho : leastInductive E o)
    (h : Numerals E o ν) : Function.Injective ν := by
  obtain ⟨D,L,_⟩ := canonicalWorks Z ho
  have e := numUnique Z h (μ := fun n => (D.ops.num n).val)
    ⟨L.empty,fun n => L.next _,fun n => (D.ops.num n).property⟩
  rw [e]
  exact fun _ _ eq => L.inject (Subtype.ext eq)

private def Reg (E : M → M → Prop) (ν : ℕ → M) (s : M) (f : Registers) :=
  ∀ a b, graphValue E s a b ↔ ∃ k, ν k = a ∧ f k ≠ 0 ∧ ν (f k) = b

private theorem storeReg (Z : modelsZF E) (hz : voidSet E (ν 0)) (f : Registers) :
    ∃ s, Reg E ν s f := by
  obtain ⟨s,h⟩ := finiteGraph Z hz
    (f.support.finite_toSet.image (fun k => (ν k,ν (f k))))
  refine ⟨s,fun a b => (h a b).trans ?_⟩
  simp only [Set.mem_image,Finset.mem_coe,Finsupp.mem_support_iff,Prod.mk.injEq]
  exact exists_congr fun k => by tauto

section
variable (E : M → M → Prop) (ν : ℕ → M)
private def Read (s : M) (k : ℕ) (v : M) :=
  graphValue E s (ν k) v ∨ (v = ν 0 ∧ ¬ ∃ w, graphValue E s (ν k) w)

private def Put (s : M) (k : ℕ) (v t : M) :=
  ∀ a b, graphValue E t a b ↔
    (a = ν k ∧ v ≠ ν 0 ∧ b = v) ∨ (a ≠ ν k ∧ graphValue E s a b)

private def Init (x s : M) :=
  ∀ a b, graphValue E s a b ↔ a = ν 0 ∧ x ≠ ν 0 ∧ b = x

private def Jump (A s : M) (k : ℕ) (v : M) (i : ℕ) :=
  ∃ t, Put E ν s k v t ∧ graphValue E A (ν i) t

private def Rule (r A s : M) : Oracle.Instr → Prop
  | .ordinary .halt => Read E ν s 0 (ν 1)
  | .ordinary (.inc k i) => ∃ v w, Read E ν s k v ∧ nextSet E v w ∧ Jump E ν A s k w i
  | .ordinary (.dec k i j) => ∃ v, Read E ν s k v ∧
      ((v = ν 0 ∧ graphValue E A (ν j) s) ∨
       (v ≠ ν 0 ∧ ∀ w, nextSet E w v → Jump E ν A s k w i))
  | .query k i j => ∃ v, Read E ν s k v ∧
      ((E v r ∧ graphValue E A (ν i) s) ∨ (¬ E v r ∧ graphValue E A (ν j) s))

private def ClosedRun (r A : M) (p : Oracle.Program) :=
  ∀ i op, p[i]? = some op → ∀ s, graphValue E A (ν i) s → Rule E ν r A s op

private def Accept (r : M) (p : Oracle.Program) (x : M) :=
  ∃ A s, Init E ν x s ∧ graphValue E A (ν 0) s ∧ ClosedRun E ν r A p
end

variable {s t : M} {f : Registers}

private theorem readReg (inj : Function.Injective ν) (h : Reg E ν s f) (k : ℕ) (v : M) :
    Read E ν s k v ↔ v = ν (f k) := by
  unfold Reg at h
  simp only [Read,h,inj.eq_iff,exists_eq_left]
  by_cases e : f k = 0 <;> simp [e,eq_comm]

private theorem initReg (inj : Function.Injective ν) (n : ℕ) : Init E ν (ν n) s ↔ Reg E ν s (Finsupp.single 0 n) := by
  have aux (a b : M) : (∃ k, ν k = a ∧ (Finsupp.single 0 n : Registers) k ≠ 0 ∧
      ν ((Finsupp.single 0 n : Registers) k) = b) ↔ a = ν 0 ∧ n ≠ 0 ∧ b = ν n := by
    constructor
    · rintro ⟨k,rfl,h,rfl⟩
      by_cases e : k = 0 <;> simp_all [Finsupp.single_apply]
    · rintro ⟨rfl,h,rfl⟩
      exact ⟨0,rfl,by simp [h],by simp⟩
  simp only [Init,Reg,aux,ne_eq,inj.eq_iff]


private theorem putReg (inj : Function.Injective ν) (h : Reg E ν s f) (k n : ℕ) :
    Put E ν s k (ν n) t ↔ Reg E ν t (f.update k n) := by
  have aux (a b : M) :
      ((a = ν k ∧ ν n ≠ ν 0 ∧ b = ν n) ∨ (a ≠ ν k ∧ graphValue E s a b)) ↔
      ∃ j, ν j = a ∧ f.update k n j ≠ 0 ∧ ν (f.update k n j) = b := by
    constructor
    · rintro (⟨rfl,ne,rfl⟩ | ⟨ne,g⟩)
      · exact ⟨k,rfl,by simpa using mt (congrArg ν) ne,by simp⟩
      obtain ⟨j,rfl,p,rfl⟩ := (h _ _).mp g
      have nj : j ≠ k := mt (congrArg ν) ne
      exact ⟨j,rfl,by simpa [nj],by simp [nj]⟩
    · rintro ⟨j,rfl,p,rfl⟩
      by_cases e : j = k
      · subst j
        left
        simpa [inj.eq_iff] using p
      · right
        exact ⟨mt (fun eq => inj eq) e,(h _ _).mpr ⟨j,rfl,by simpa [e] using p,by simp [e]⟩⟩
  simp only [Put,Reg,aux]

private def Post (B : ℕ → Registers → Prop) (c : Config) : Prop :=
  match c.tag with
  | .halted => c.regs 0 = 1
  | .looping => True
  | .running => B c.pc c.regs

open scoped Classical
private def Next (X : Set ℕ) (B : ℕ → Registers → Prop) (f : Registers) :
    Oracle.Instr → Prop
  | .ordinary .halt => f 0 = 1
  | .ordinary (.inc k i) => B i (f.update k (f k + 1))
  | .ordinary (.dec k i j) => if f k = 0 then B j f else B i (f.update k (f k - 1))
  | .query k i j => if f k ∈ X then B i f else B j f

private theorem stepNext (X : Set ℕ) (B : ℕ → Registers → Prop) (p : Oracle.Program)
    (pc : ℕ) (f : Registers) (l : Oracle.Log) :
    Post B (Oracle.step p (Oracle.full X) ⟨start pc f,l⟩).cfg ↔
      ∀ op, p[pc]? = some op → Next X B f op := by
  classical
  cases e : p[pc]? with
  | none => simp [Oracle.step,start,e,Register.step,Oracle.eraseQueries,Post]
  | some op =>
    cases op with
    | ordinary a =>
      cases a with
      | halt => simp [Oracle.step,start,e,Register.step,Oracle.eraseQueries,Post,Next]
      | inc => simp [Oracle.step,start,e,Register.step,Oracle.eraseQueries,Post,Next]
      | dec k i j =>
        by_cases h : f k = 0 <;> simp [Oracle.step,start,e,Register.step,Oracle.eraseQueries,Post,Next,h]
    | query k i j =>
      by_cases h : f k ∈ X <;>
        simp [Oracle.step,start,e,Oracle.full,Oracle.bit,h,Post,Next]

private theorem ruleSound (Z : modelsZF E) (hν : Numerals E o ν)
    (inj : Function.Injective ν) (h : Reg E ν s f) (A : M)
    (op : Oracle.Instr) :
    Rule E ν r A s op →
      Next {n | E (ν n) r} (fun i u => ∃ t, Reg E ν t u ∧ graphValue E A (ν i) t) f op := by
  have jump (k i n) (q : Jump E ν A s k (ν n) i) :
      ∃ t, Reg E ν t (f.update k n) ∧ graphValue E A (ν i) t :=
    let ⟨t,u,v⟩ := q
    ⟨t,(putReg inj h k n).mp u,v⟩
  cases op with
  | ordinary op =>
    cases op with
    | halt => simp [Rule,Next,readReg inj h,inj.eq_iff,eq_comm]
    | inc k i =>
      rintro ⟨v,w,hv,hw,j⟩
      rw [(readReg inj h _ _).mp hv] at hw
      rw [nextEq Z hw (hν.2.1 _)] at j
      exact jump _ _ _ j
    | dec k i j =>
      rintro ⟨v,hv,q⟩
      rw [(readReg inj h _ _).mp hv] at q
      simp only [Next]
      rcases q with ⟨e,b⟩ | ⟨e,b⟩
      · rw [ite_eq_left (inj e)]
        exact ⟨s,h,b⟩
      · have ne : f k ≠ 0 := mt (congrArg ν) e
        rw [ite_eq_right ne]
        have hh := hν.2.1 (f k - 1)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ne)] at hh
        exact jump _ _ _ (b _ hh)
  | query k i j =>
    rintro ⟨v,hv,q⟩
    rw [(readReg inj h _ _).mp hv] at q
    simp only [Next,Set.mem_setOf_eq]
    rcases q with ⟨e,b⟩ | ⟨e,b⟩
    · rw [ite_eq_left e]; exact ⟨s,h,b⟩
    · rw [ite_eq_right e]; exact ⟨s,h,b⟩


private theorem ruleComplete (Z : modelsZF E) (ho : leastInductive E o)
    (hν : Numerals E o ν) (inj : Function.Injective ν)
    {c : Registers → M} (hc : ∀ f, Reg E ν (c f) f) (A : M) (op : Oracle.Instr) :
    Next {n | E (ν n) r} (fun i u => graphValue E A (ν i) (c u)) f op →
    Rule E ν r A (c f) op := by
  have jump (k i n) (g : graphValue E A (ν i) (c (f.update k n))) :
      Jump E ν A (c f) k (ν n) i := ⟨_,(putReg inj (hc f) k n).mpr (hc _),g⟩
  have rd (k) := (readReg inj (hc f) k _).mpr rfl
  cases op with
  | ordinary op =>
    cases op with
    | halt => simp [Rule,Next,readReg inj (hc f),inj.eq_iff,eq_comm]
    | inc k i => exact fun g => ⟨_,_,rd k,hν.2.1 _,jump _ _ _ g⟩
    | dec k i j =>
      simp only [Next]
      intro g
      refine ⟨_,rd k,?_⟩
      split at g
      · next e => exact .inl ⟨congrArg ν e,g⟩
      next ne =>
        refine .inr ⟨mt (fun e => inj e) ne,fun w hw => ?_⟩
        let n := f k - 1
        have hn : nextSet E (ν n) (ν (f k)) := by
          simpa [n,Nat.sub_add_cancel (Nat.pos_of_ne_zero ne)] using (hν.2.1 n)
        have eq : w = ν n := by
          rcases (hn w).mp ((hw w).mpr (.inr rfl)) with h|h
          · rcases (hw _).mp ((hn _).mpr (.inr rfl)) with k'|k'
            · have b := (omegaOrder E Z o ho).2 _ (hν.2.2 n)
              exact (b.2.1 (b.1 _ h _ k')).elim
            · exact k'.symm
          · exact h
        rw [eq]
        exact jump _ _ _ g
  | query k i j =>
    simp only [Next,Set.mem_setOf_eq]
    intro g
    refine ⟨_,rd k,?_⟩
    split at g
    · next e => exact .inl ⟨e,g⟩
    · next e => exact .inr ⟨e,g⟩


private theorem runCorrect (Z : modelsZF E) (ho : leastInductive E o)
    (hν : Numerals E o ν) (r : M) (p : Oracle.Program) (n m : ℕ)
    (halt : (Oracle.run p (Oracle.full {k | E (ν k) r}) (Oracle.initial n) m).cfg.tag =
      .halted) :
    Accept E ν r p (ν n) ↔
      (Oracle.run p (Oracle.full {k | E (ν k) r}) (Oracle.initial n) m).cfg.regs 0 = 1 := by
  let X := {k | E (ν k) r}
  let z := Oracle.run p (Oracle.full X) (Oracle.initial n)
  change (z m).cfg.tag = .halted at halt
  change _ ↔ (z m).cfg.regs 0 = 1
  have inj := injectNum Z ho hν
  constructor
  · rintro ⟨A,s,h,g,cl⟩
    let B (i : ℕ) (u : Registers) := ∃ t, Reg E ν t u ∧ graphValue E A (ν i) t
    have all (k : ℕ) : Post B (z k).cfg := by
      induction k with
      | zero => exact ⟨s,(initReg inj n).mp h,g⟩
      | succ k ih =>
        change Post B (Oracle.step p (Oracle.full X) (z k)).cfg
        revert ih
        obtain ⟨⟨pc,f,tag⟩,l⟩ := z k
        intro ih
        cases tag with
        | halted => exact ih
        | looping => exact ih
        | running =>
          apply (stepNext X B p pc f l).mpr
          obtain ⟨t,ht,gt⟩ := (show B pc f from ih)
          exact fun op e => ruleSound Z hν inj ht A op (cl pc op e t gt)
    simpa only [Post,halt] using all m
  · intro out
    choose c hc using storeReg Z hν.1
    let pairAt (k : ℕ) := (ν (z k).cfg.pc,c (z k).cfg.regs)
    let I := {k | k ≤ m ∧ (z k).cfg.tag = .running}
    have fin : I.Finite := (Set.finite_Iic m).subset fun _ h => h.1
    obtain ⟨A,hA⟩ := finiteGraph Z hν.1 (fin.image pairAt)
    have mem (k) (hk : k ≤ m) (ht : (z k).cfg.tag = .running) :
        graphValue E A (ν (z k).cfg.pc) (c (z k).cfg.regs) :=
      (hA _ _).mpr ⟨k,⟨hk,ht⟩,rfl⟩
    refine ⟨A,_,(initReg inj n).mpr (hc _),mem 0 (Nat.zero_le m) rfl,?_⟩
    intro i op e s g
    obtain ⟨k,⟨le,run⟩,eq⟩ := (hA _ _).mp g
    obtain ⟨eqi,eqs⟩ := Prod.mk.inj eq
    have ei := inj eqi
    subst i s
    have lt : k < m := lt_of_le_of_ne le (by rintro rfl; simp [halt] at run)
    let B (i : ℕ) (f : Registers) := graphValue E A (ν i) (c f)
    have post : Post B (z (k+1)).cfg := by
      unfold Post
      split
      · next he =>
          have frozen (a b : ℕ) (ab : a ≤ b) (ha : (z a).cfg.tag = .halted) : z b = z a := by
            induction b,ab using Nat.le_induction with
            | base => rfl
            | succ b _ ih =>
              change Oracle.step p (Oracle.full X) (z b) = z a
              rw [ih]
              simp [Oracle.step,ha]
          rw [← frozen _ m lt he]
          exact out
      · trivial
      · next he => exact mem _ lt he
    apply ruleComplete Z ho hν inj hc A op
    apply (stepNext X B p (z k).cfg.pc (z k).cfg.regs (z k).log).mp _ op e
    have eqz : (⟨start (z k).cfg.pc (z k).cfg.regs,(z k).log⟩ : Oracle.State) = z k := by
      simp [start,← run]
    rw [eqz]
    exact post


section Syntax
open Codes Codes.Grid
variable {α : Type}
local notation "b0" => none
local notation "b1" => some none
local notation "b2" => some (some none)
local notation "b3" => some (some (some none))
private abbrev u2 (a : α) := some (some a)
private abbrev u3 (a : α) := some (u2 a)
private abbrev u4 (a : α) := some (u3 a)

private def numF : ℕ → {α : Type} → α → Form α
  | 0, _, a => Core.univ (Core.mem none (some a)).not
  | n+1, _, a => Core.exist (numF n none ⊓ Core.successor none (some a))

variable (Z : modelsZF E) (hν : Numerals E o ν)
include Z hν

private theorem numReal (n : ℕ) (v : α → M) (a : α) :
    Core.satisfies E (numF n a) v ↔ v a = ν n := by
  induction n generalizing α with
  | zero =>
    simp only [numF,sat_all,sat_not,memClause,Option.elim]
    exact ⟨fun h => voidEq Z h hν.1,fun e => e.symm ▸ hν.1⟩
  | succ n ih =>
    simp only [numF,sat_ex,sat_inf,ih,Compiler.sat_succ,Option.elim,exists_eq_left]
    exact ⟨fun h => nextEq Z h (hν.2.1 n),fun e => e.symm ▸ hν.2.1 n⟩

private def atF (s : α) (k : ℕ) (v : α) :=
  Core.exist (numF k none ⊓ Core.eval (some s) none (some v))

private theorem atReal (w : α → M) (s : α) (k : ℕ) (v : α) :
    Core.satisfies E (atF s k v) w ↔ graphValue E (w s) (ν k) (w v) := by
  simp only [atF,sat_ex,sat_inf,numReal Z hν,sat_eval,Option.elim,exists_eq_left]

private def readF (s : α) (k : ℕ) (v : α) :=
  atF s k v ⊔ (numF 0 v ⊓ (Core.exist (atF (some s) k none)).not)

private theorem readReal (w : α → M) (s : α) (k : ℕ) (v : α) :
    Core.satisfies E (readF s k v) w ↔ Read E ν (w s) k (w v) := by
  simp only [readF,sat_or,sat_inf,sat_not,sat_ex,atReal Z hν,numReal Z hν,Option.elim,Read]

private def putF (s : α) (k : ℕ) (v t : α) :=
  Core.univ (Core.univ ((Core.eval (u2 t) b1 b0).iff
    ((numF k b1 ⊓ ((numF 0 (u2 v)).not ⊓ Core.eq b0 (u2 v))) ⊔
      ((numF k b1).not ⊓ Core.eval (u2 s) b1 b0))))

private theorem putReal (w : α → M) (s : α) (k : ℕ) (v t : α) :
    Core.satisfies E (putF s k v t) w ↔ Put E ν (w s) k (w v) (w t) := by
  simp only [putF,sat_all,Core.Truth.sat_iff,sat_eval,sat_or,sat_inf,sat_not,
    numReal Z hν,sat_eq,u2,Option.elim,Put,ne_eq]

private def jumpF (A s : α) (k : ℕ) (v : α) (i : ℕ) :=
  Core.exist (putF (some s) k (some v) none ⊓ atF (some A) i none)

private theorem jumpReal (w : α → M) (A s : α) (k : ℕ) (v : α) (i : ℕ) :
    Core.satisfies E (jumpF A s k v i) w ↔ Jump E ν (w A) (w s) k (w v) i := by
  simp only [jumpF,sat_ex,sat_inf,putReal Z hν,atReal Z hν,Option.elim,Jump]

private def ruleF (r A s : α) : Oracle.Instr → Form α
  | .ordinary .halt => Core.exist (numF 1 none ⊓ readF (some s) 0 none)
  | .ordinary (.inc k i) => Core.exist (Core.exist
      (readF (u2 s) k b1 ⊓ (Core.successor b1 b0 ⊓ jumpF (u2 A) (u2 s) k b0 i)))
  | .ordinary (.dec k i j) => Core.exist (readF (some s) k b0 ⊓
      ((numF 0 b0 ⊓ atF (some A) j (some s)) ⊔
       ((numF 0 b0).not ⊓ Core.univ ((Core.successor b0 b1).imp (jumpF (u2 A) (u2 s) k b0 i)))))
  | .query k i j => Core.exist (readF (some s) k b0 ⊓
      ((Core.mem b0 (some r) ⊓ atF (some A) i (some s)) ⊔
       ((Core.mem b0 (some r)).not ⊓ atF (some A) j (some s))))

private theorem ruleReal (w : α → M) (r A s : α) (op : Oracle.Instr) :
    Core.satisfies E (ruleF r A s op) w ↔ Rule E ν (w r) (w A) (w s) op := by
  cases op
  rename_i a
  cases a
  all_goals simp only [ruleF,Rule,sat_ex,sat_all,sat_inf,sat_or,sat_imp,sat_not,memClause,
    Compiler.sat_succ,numReal Z hν,atReal Z hν,readReal Z hν,jumpReal Z hν,u2,Option.elim,
    ne_eq,exists_eq_left]


private def closedF (r A : α) : Oracle.Program → ℕ → Form α
  | [], _ => Core.eq A A
  | op :: p, i => Core.univ ((atF (some A) i none).imp (ruleF (some r) (some A) none op)) ⊓
      closedF r A p (i+1)

private theorem closedReal (w : α → M) (r A : α) (p : Oracle.Program) (i : ℕ) :
    Core.satisfies E (closedF r A p i) w ↔
    ∀ j op, p[j]? = some op → ∀ s, graphValue E (w A) (ν (i+j)) s →
      Rule E ν (w r) (w A) s op := by
  induction p generalizing i with
  | nil => simp [closedF,sat_eq]
  | cons op p ih =>
    simp only [closedF,sat_inf,sat_all,sat_imp,atReal Z hν,ruleReal Z hν,Option.elim,ih]
    constructor
    · rintro ⟨a,b⟩ (_|j) q e
      · simp at e
        subst q
        exact a
      · rw [show i + j.succ = i+1+j by omega]
        exact b j q (by simpa using e)
    · intro h
      exact ⟨h 0 op rfl,fun j q e => by
        rw [show i+1+j = i+j.succ by omega]
        exact h j.succ q (by simpa using e)⟩

private def acceptF (r x : α) (p : Oracle.Program) :=
  Core.exist (Core.exist (
    Core.univ (Core.univ ((Core.eval b2 b1 b0).iff
      (numF 0 b1 ⊓ ((numF 0 (u4 x)).not ⊓ Core.eq b0 (u4 x))))) ⊓
    (atF b1 0 b0 ⊓ closedF (u2 r) b1 p 0)))

private theorem acceptReal (w : α → M) (r x : α) (p : Oracle.Program) :
    Core.satisfies E (acceptF r x p) w ↔ Accept E ν (w r) p (w x) := by
  simp only [acceptF,sat_ex,sat_all,sat_inf,sat_not,Core.Truth.sat_iff,sat_eval,
    sat_eq,numReal Z hν,atReal Z hν,closedReal Z hν,u4,u3,u2,Option.elim,
    Nat.zero_add,Accept,Init,ClosedRun,ne_eq]

end Syntax


theorem computeTable : Expected.computeTable.{u} := by
  rintro M _ E H o ho ν hν r d ⟨e,he⟩
  have Z := forgetChoice H
  obtain ⟨t,ht⟩ := cut Z o (Accept E ν r (Oracle.decodeProgram e))
    (acceptF (some 0) none (Oracle.decodeProgram e)) ![r]
    (fun x => acceptReal Z hν _ _ _ _)
  refine ⟨t,fun i h => ((ht i).mp h).1,fun n => ?_⟩
  obtain ⟨m,hm⟩ := (Oracle.mem_eval_iff _ _ _ _).mp (he n)
  obtain ⟨halt,out⟩ := (Oracle.bounded_iff _ _ _ _ _).mp hm
  rw [ht,and_iff_right (hν.2.2 n),runCorrect Z ho hν r _ n m halt]
  change (Oracle.stage _ _ _ _).cfg.regs 0 = 1 ↔ _
  rw [out]
  simp [Oracle.characteristic,Oracle.bit]


private theorem testIff (H : SetTheory.models E Core.ZFC) (wf : WellFounded E)
    (ho : leastInductive E o) (hν : Numerals E o ν) {d : Set ℕ}
    (ht : ∀ n, E (ν n) t ↔ n ∈ d) (hx : Maps E x o o) :
    TestHolds E o ν d x ↔ Holds E o t x := by
  have Z := forgetChoice H
  obtain ⟨D,L,rep,_⟩ := canonicalWorks Z ho
  have eq := numUnique Z hν (μ := fun n => (D.ops.num n).val)
    ⟨L.empty,fun n => L.next _,fun n => (D.ops.num n).property⟩
  have onto := L.onto Z ho wf
  have cover (i) (hi : E i o) : ∃ n, ν n = i := by
    obtain ⟨n,e⟩ := onto ⟨i,hi⟩
    exact ⟨n,by rw [eq]; exact congrArg Subtype.val e⟩
  have digits (f) (hf : Maps E f o o) : ∃ a : SequenceTrees.Baire,
      ∀ n, graphValue E f (ν n) (ν (a n)) := by
    have one (n) : ∃ k, graphValue E f (ν n) (ν k) := by
      obtain ⟨i,hi,_⟩ := graphEvaluation E Z f o _ hf.1 (hν.2.2 n)
      obtain ⟨k,rfl⟩ := cover i (hf.2 _ _ hi)
      exact ⟨k,hi⟩
    exact Classical.skolem.mp one
  have same (Y) (hy : Maps E Y o o) (a b : SequenceTrees.Baire)
      (da : ∀ n, graphValue E x (ν n) (ν (a n)))
      (db : ∀ n, graphValue E Y (ν n) (ν (b n))) (R) :
      SectionRel E o t x Y R ↔
      ∀ i j, graphValue E R i j ↔ ∃ k l, ν k = i ∧ ν l = j ∧ Triggered d a b k l := by
    have edge (k l) : Edge E o t x Y (ν k) (ν l) ↔ Triggered d a b k l := by
      rw [show d = {n | E (ν n) t} from (Set.ext ht).symm]
      rw [eq] at da db ⊢
      exact agreement E H o ho D L rep onto t x Y hx hy a b da db k l
    unfold SectionRel
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    apply iff_congr Iff.rfl
    constructor
    · rintro ⟨hi,hj,e⟩
      obtain ⟨k,rfl⟩ := cover _ hi
      obtain ⟨l,rfl⟩ := cover _ hj
      exact ⟨k,l,rfl,rfl,(edge k l).mp e⟩
    · rintro ⟨k,l,rfl,rfl,g⟩
      exact ⟨hν.2.2 k,hν.2.2 l,(edge k l).mpr g⟩
  constructor
  · rintro ⟨Y,hy,a,b,da,db,R,g,w⟩
    exact ⟨Y,hy,R,(same Y hy a b da db R).mpr g,w⟩
  · rintro ⟨Y,hy,R,g,w⟩
    obtain ⟨a,da⟩ := digits _ hx
    obtain ⟨b,db⟩ := digits _ hy
    exact ⟨Y,hy,a,b,da,db,R,(same Y hy a b da db R).mp g,w⟩

theorem relativeTests : Expected.relativeTests.{u} := by
  intro N _ F H wf S hS o ho contains
  let _ : Nonempty S := ⟨o⟩
  have I : SetTheory.models (sub F S) Core.ZFC := hS.2.2
  have down : Down F S := hS.2.1
  have up := omegaUp (forgetChoice H) down ho
    (fun i hi => ((omegaOrder _ (forgetChoice I) o ho).2 i hi).2.2.1)
  obtain ⟨D,L,_⟩ := canonicalWorks (forgetChoice I) ho
  let η (n : ℕ) := (D.ops.num n).val
  have hη : Numerals (sub F S) o η :=
    ⟨L.empty,fun n => L.next _,fun n => (D.ops.num n).property⟩
  have hη' : Numerals F o.val (Subtype.val ∘ η) :=
    ⟨voidUp down hη.1,fun n => nextUp down (hη.2.1 n),hη.2.2⟩
  refine ⟨η,hη,hη',?_⟩
  intro r d hd
  obtain ⟨t,subt,ht⟩ := computeTable _ I o ho η hη r d hd
  refine ⟨t,subt,ht,?_⟩
  intro X hx
  have inner := testIff I (InvImage.wf Subtype.val wf) ho hη ht hx
  have outer := testIff H wf up hη' (t := t.val) (d := d) ht ((finiteIff down o o X).mp hx)
  exact ⟨inner,outer,inner.trans ((sigma12 F H S hS o ho contains t X hx).trans outer.symm)⟩


open private marks reduceMarks trigger_iff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch

/-- The very same table computed by the oracle reduction encodes all
strict comparisons in each section, including for new reals upstairs. -/
theorem recursiveTrees {N : Type u} [Nonempty N] (F : N → N → Prop)
    (H : SetTheory.models F Core.ZFC) (wf : WellFounded F)
    (S : Set N) (hS : SetTheory.transitiveModel F S Core.ZFC)
    (o : S) (ho : leastInductive (sub F S) o)
    (contains : ∀ a, isOrdSet F a → CountableIn F o.val a → a ∈ S) :
    ∃ η, Numerals (sub F S) o η ∧ Numerals F o.val (Subtype.val ∘ η) ∧
    ∀ r : S, ∀ T : Test, Lightface.RecursiveFamily (some {n | F (η n).val r.val}) T →
    ∃ d : Set ℕ, ∃ t : S, incl (sub F S) t o ∧ (∀ n, F (η n).val t.val ↔ n ∈ d) ∧
      (∀ x y i j, Triggered d x y i j ↔
        ∃ s ∈ sectionSet T x y, ∃ w ∈ sectionSet T x y,
          List.IsPrefix s w ∧ s.length < w.length ∧ i = StringCodes.code w ∧
            j = StringCodes.code s) ∧
      ∀ X : S, Maps (sub F S) X o o →
        (TestHolds (sub F S) o η d X ↔ Holds (sub F S) o t X) ∧
        (TestHolds F o.val (Subtype.val ∘ η) d X.val ↔ Holds F o.val t.val X.val) ∧
        (TestHolds (sub F S) o η d X ↔ TestHolds F o.val (Subtype.val ∘ η) d X.val) := by
  obtain ⟨η,h,k,tests⟩ := relativeTests F H wf S hS o ho contains
  refine ⟨η,h,k,?_⟩
  intro r T hT
  obtain ⟨t,ht,bits,matchTests⟩ := tests r (marks T) (reduceMarks hT)
  exact ⟨marks T,t,ht,bits,trigger_iff T,matchTests⟩

end PC2D1.FND06.D01_13

