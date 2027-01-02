import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ColumnLimit
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D01_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_03
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.ColumnLimit
open Oracle TrueStages StageApprox FND04.Pair FND04.PairData
open private post level quant from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PostInduction
open private emptyEval from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
open private cfind cAll from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D01_07
noncomputable section
open Classical

private theorem matrixOf {J : Set ℕ} (hj : enumerable J K) :
    ∃ R : Matrix, Computable (fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
    ∀ x, x ∈ J ↔ ∃ b, ∀ z, R x b z = true := by
  have h := (post ∅ 1 J).mpr hj
  simp only [level, quant, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
  obtain ⟨B,⟨D,⟨e,he⟩,hd⟩,hb⟩ := h
  have c : Computable (characteristic D) :=
    (emptyEval.comp (Computable.const e) Computable.id).of_eq_tot he
  refine ⟨fun x b z => bit D (pairT (pairT x b) z), ?_, ?_⟩
  · have cb : Computable (bit D) :=
      (Primrec.beq.to_comp.comp c (.const 1)).of_eq fun i => by
        simp only [characteristic]; cases bit D i <;> rfl
    exact cb.comp (pairT_pr.to_comp.comp
      (pairT_pr.to_comp.comp .fst (Computable.fst.comp .snd)) (Computable.snd.comp .snd))
  · intro x
    simp [hb,hd,bit]

variable {R : Matrix}

theorem least_le (R : Matrix) (x s) : least R x s ≤ s+1 :=
  Nat.find_min' _ (Or.inl rfl)

theorem least_mono (R : Matrix) (x) : Monotone (least R x) := by
  intro s t h
  rcases le_or_gt (s+1) (least R x t) with a|a
  · exact (least_le ..).trans a
  have b : passes R x t (least R x t) := Nat.find_spec _
  exact Nat.find_min' _ (Or.inr fun z hz =>
    (b.resolve_left (by omega)) z (by omega))

private theorem bounded_iff_true (R : Matrix) (x) :
    (∃ b, ∀ z, R x b z = true) ↔ ∃ b, ∀ s, least R x s ≤ b := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,fun s => Nat.find_min' _ (Or.inr fun z _ => h z)⟩
  rintro ⟨b,h⟩
  have aux (k : ℕ) (hk : k ≤ b+1) : (∃ i, ∀ z, R x i z = true) ∨ ∃ s, k ≤ least R x s := by
    induction k with
    | zero => exact .inr ⟨0,Nat.zero_le _⟩
    | succ k ih =>
      rcases ih (by omega) with a|⟨s,hs⟩
      · exact .inl a
      by_cases a : ∀ z, R x k z = true
      · exact .inl ⟨k,a⟩
      push Not at a
      obtain ⟨z,hz⟩ := a
      let t := max s (max z k)
      have l := hs.trans (least_mono R x (show s ≤ t from le_max_left ..))
      refine .inr ⟨t,lt_of_le_of_ne l fun eq => ?_⟩
      have p : passes R x t (least R x t) := Nat.find_spec _
      rw [← eq] at p
      exact hz ((p.resolve_left (by unfold t; omega)) z (by unfold t; omega))
  exact (aux (b+1) le_rfl).resolve_right fun ⟨s,hs⟩ => Nat.not_succ_le_self b (hs.trans (h s))

private abbrev tests (R : Matrix) (p : (ℕ × ℕ) × ℕ) (z : ℕ) := R p.1.1 p.2 z

private theorem cTests (hr : Computable (fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2)) :
    Computable₂ (tests R) := by
  have mapC : Computable (fun w : ((ℕ × ℕ) × ℕ) × ℕ => (w.1.1.1,w.1.2,w.2)) :=
    (Computable.fst.comp (Computable.fst.comp .fst)).pair
      ((Computable.snd.comp .fst).pair .snd)
  apply Computable₂.mk
  apply (hr.comp mapC).of_eq
  intro w
  rfl

private theorem cLeastAux (cf : Computable₂ (tests R)) : Computable₂ (least R) := by
  have cs : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2+1) :=
    Computable.succ.comp (Computable.snd.comp .fst)
  have ct := Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp (Computable.snd (α := ℕ × ℕ)) cs) (cAll cf cs)
  apply Computable₂.mk
  apply (cfind (fun p : ℕ × ℕ => passes R p.1 p.2)
    (fun p => ⟨p.2+1,Or.inl rfl⟩) ct.to₂ (by intro p i; simp [passes,tests])).of_eq
  intro p
  rfl

private def contents (l : List ℕ) : Set ℕ := {i | i ∈ l}

private theorem cBit : Primrec₂ (fun l => bit (contents l)) := by
  apply Primrec₂.mk
  apply (Primrec.nat_lt.decide.comp (Primrec.list_idxOf.comp .snd .fst)
    (Primrec.list_length.comp .fst)).of_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  simp only [bit,decide_eq_true_eq,List.idxOf_lt_length_iff]; rfl

private theorem cUse : Primrec use := by
  let f := fun (_ : Log) (p : (ℕ × Bool) × ℕ) => max (p.1.1+1) p.2
  have cf : Primrec₂ f := Primrec.nat_max.comp
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp .snd))) (Primrec.snd.comp .snd)
  apply (Primrec.list_foldr .id (.const 0) cf).of_eq
  intro l
  induction l <;> simp_all [f,use]

private abbrev Input := List ℕ × ℕ × ℕ
private def probe (p : Input) (e : ℕ) := test (contents p.1) p.2.1 p.2.2 e

private theorem cProbe : Computable₂ probe := by
  have a : Primrec₂ (fun l => full (contents l)) := Primrec.option_some.comp cBit
  let q := fun (w : Input × ℕ) => simulate w.2 (full (contents w.1.1)) w.2 w.1.2.1
  have cq : Primrec q := (Oracle.uniform _ a).2.comp (Primrec.snd.pair
    ((Primrec.fst.comp .fst).pair (Primrec.snd.pair (Primrec.fst.comp (Primrec.snd.comp .fst)))))
  have cu := cUse.comp (Primrec.snd.comp cq)
  have chk := Primrec.and.comp
    (Primrec.nat_le.decide.comp .snd (Primrec.fst.comp (Primrec.snd.comp .fst)))
    (Primrec.and.comp (Primrec.option_isSome.comp (output_pr.comp cq))
      (Primrec.nat_le.decide.comp cu (Primrec.snd.comp (Primrec.snd.comp .fst))))
  apply Computable₂.mk
  apply (Primrec.cond chk (Primrec.option_some.comp cu) (.const none)).to_comp.of_eq
  intro w
  simp only [q,probe,test,phiStage,(correspondence _ _ _ _).2]
  simp only [
    (correspondence _ _ _ _).1,pack,Bool.cond_eq_ite,Bool.and_eq_true,decide_eq_true_eq]
  split
  · exact (ite_eq_left ‹_ ∧ _›).symm
  · exact (ite_eq_right ‹¬ _›).symm

private def limitAt (p : Input) := high (fun e => (probe p e).getD 0)

private theorem cLimit : Computable₂ limitAt := by
  let step := fun (w : Input × ℕ) (q : ℕ × ℕ) => max q.2 ((probe w.1 q.1).getD 0)
  have h : Computable₂ step := Primrec.nat_max.to_comp.comp (Computable.snd.comp .snd)
    (Primrec.option_getD.to_comp.comp
      (cProbe.comp (Computable.fst.comp .fst) (Computable.fst.comp .snd)) (.const 0))
  apply Computable₂.mk
  apply (Computable.nat_rec .snd (.const 0) h).of_eq
  rintro ⟨p,n⟩
  induction n <;> simp_all [step,limitAt,high]

private def eligible (R : Matrix) (p : Input) (i : ℕ) :=
  decide (i.unpair.1 ≤ p.2.1) && decide (i.unpair.2 < least R i.unpair.1 p.2.1) &&
    decide (limitAt p i.unpair.1 ≤ i)

private theorem cEligible (h : Computable₂ (least R)) : Computable₂ (eligible R) := by
  have x : Computable (fun w : Input × ℕ => w.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp .snd)
  have y : Computable (fun w : Input × ℕ => w.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp .snd)
  have s : Computable (fun w : Input × ℕ => w.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp .fst)
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.nat_le.decide.to_comp.comp x s)
    (Primrec.nat_lt.decide.to_comp.comp y (h.comp x s)))
    (Primrec.nat_le.decide.to_comp.comp (cLimit.comp .fst x) .snd)

private def scan (R : Matrix) (p : Input) : ℕ → List ℕ
  | 0 => p.1
  | i+1 => cond (eligible R p i) (i :: scan R p i) (scan R p i)

private def addStage (R : Matrix) (p : Input) :=
  scan R p (Nat.pair p.2.1 p.2.1 + 1)

private theorem cAdd (h : Computable₂ (least R)) : Computable (addStage R) := by
  let step := fun (p : Input) (w : ℕ × List ℕ) =>
    cond (eligible R p w.1) (w.1 :: w.2) w.2
  have a : Computable₂ step := Computable.cond ((cEligible h).comp .fst (Computable.fst.comp .snd))
    (Primrec.list_cons.to_comp.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd))
    (Computable.snd.comp .snd)
  have s : Computable (fun p : Input => p.2.1) := Computable.fst.comp .snd
  apply (Computable.nat_rec (Computable.succ.comp (Primrec₂.natPair.to_comp.comp s s)) .fst a).of_eq
  intro p
  suffices ∀ n, Nat.rec (motive := fun _ => List ℕ) p.1 (fun y ih => step p (y,ih)) n = scan R p n from this (Nat.pair p.2.1 p.2.1 + 1)
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [scan]; exact congrArg (fun l => step p (n,l)) ih

private theorem scan_mem (R : Matrix) (p : Input) (i n : ℕ) :
    i ∈ scan R p n ↔ i ∈ p.1 ∨ i < n ∧ eligible R p i = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,Nat.lt_succ_iff_lt_or_eq]
    by_cases a : eligible R p n = true
    · simp only [a,Bool.cond_true,List.mem_cons,ih]
      by_cases e : i = n
      · simp [e,a]
      simp [e]
    · rw [Bool.eq_false_iff.mpr a,Bool.cond_false,ih]
      by_cases e : i = n
      · simp [e,a]
      simp [e]

private def delta (s : ℕ) (l k : List ℕ) :=
  Nat.find (show ∃ i, i = s ∨ i ∈ contents l \ contents k from ⟨s,.inl rfl⟩)

private theorem cDelta :
    Computable (fun p : ℕ × List ℕ × List ℕ => delta p.1 p.2.1 p.2.2) := by
  let f := fun (p : ℕ × List ℕ × List ℕ) i =>
    (i == p.1) || (bit (contents p.2.1) i && !bit (contents p.2.2) i)
  have h : Computable₂ f := Primrec.or.to_comp.comp
    (Primrec.beq.to_comp.comp .snd (Computable.fst.comp .fst))
    (Primrec.and.to_comp.comp
      (cBit.to_comp.comp (Computable.fst.comp (Computable.snd.comp .fst)) .snd)
      (Primrec.not.to_comp.comp
        (cBit.to_comp.comp (Computable.snd.comp (Computable.snd.comp .fst)) .snd)))
  exact cfind (fun (p : ℕ × List ℕ × List ℕ) i =>
    i = p.1 ∨ i ∈ contents p.2.1 \ contents p.2.2) (fun _ => ⟨_,.inl rfl⟩)
    h (by simp [f,bit])

private def advanceStage (R : Matrix) (p : Input) : Input :=
  (addStage R p, p.2.1+1, delta (p.2.1+1) (addStage R p) p.1)

private def history (R : Matrix) : ℕ → Input
  | 0 => ([],0,0)
  | s+1 => advanceStage R (history R s)

private theorem cHistory (h : Computable₂ (least R)) : Computable (history R) := by
  have s : Computable (fun p : Input => p.2.1+1) := Computable.succ.comp (Computable.fst.comp .snd)
  have a : Computable (advanceStage R) := (cAdd h).pair
    (s.pair (cDelta.comp (s.pair ((cAdd h).pair .fst))))
  have b : Computable₂ (fun (_ : ℕ) (p : ℕ × Input) => advanceStage R p.2) :=
    a.comp (Computable.snd.comp .snd)
  apply (Computable.nat_rec .id (.const ([],0,0)) b).of_eq
  intro n
  induction n <;> simp_all [history]

private def stages (R : Matrix) (s : ℕ) := contents (history R s).1

private theorem clockEq (R : Matrix) (s : ℕ) : (history R s).2.1 = s := by
  induction s <;> simp_all [history,advanceStage]

private theorem lengthEq (R : Matrix) (s : ℕ) :
    (history R s).2.2 = lengthAt (stages R) s := by
  cases s with
  | zero => exact (Nat.eq_zero_of_le_zero (length_le (stages R) 0)).symm
  | succ s =>
    change delta ((history R s).2.1+1) (addStage R (history R s)) (history R s).1 = _
    rw [clockEq]
    rfl

private theorem probeEq (R : Matrix) (s : ℕ) :
    probe (history R s) = activeUse (stages R) s := by
  funext e
  unfold probe
  rw [clockEq,lengthEq]
  rfl

private theorem updates (R : Matrix) : update (least R) (stages R) := by
  refine ⟨by ext i; simp [stages,contents,history],?_⟩
  intro s x y
  change Nat.pair x y ∈ scan R (history R s)
    (Nat.pair (history R s).2.1 (history R s).2.1 + 1) ↔ _
  rw [scan_mem,clockEq]
  apply or_congr Iff.rfl
  simp only [eligible,Nat.unpair_pair,Bool.and_eq_true,decide_eq_true_eq,clockEq,limitAt,probeEq]
  constructor
  · exact fun ⟨_,⟨a,b⟩,c⟩ => ⟨a,b,c⟩
  rintro ⟨a,b,c⟩
  refine ⟨Nat.lt_succ_of_le ?_,⟨a,b⟩,c⟩
  have hy : y ≤ s := Nat.le_of_lt_succ (lt_of_lt_of_le b (least_le ..))
  exact (show Monotone (fun i => Nat.pair i y) from
    (show StrictMono (fun i => Nat.pair i y) from fun _ _ => Nat.pair_lt_pair_left y).monotone)
    a |>.trans ((show StrictMono (Nat.pair s) from fun _ _ => Nat.pair_lt_pair_right s).monotone hy)

private theorem present (h : Computable₂ (least R)) :
    Presentation (stages R) (⋃ s, stages R s) := by
  refine ⟨cBit.to_comp.comp ((Computable.fst.comp (cHistory h)).comp .fst) .snd,
    fun s => List.finite_toSet _,monotone_nat_of_le_succ ?_,rfl⟩
  intro s i hi
  rw [← Nat.pair_unpair i] at hi ⊢
  exact ((updates R).2 _ _ _).mpr (.inl hi)

variable {S : ℕ → Set ℕ} {A : Set ℕ}

theorem active_iff (S : ℕ → Set ℕ) (s e u : ℕ) :
    activeUse S s e = some u ↔ e ≤ s ∧ u ≤ lengthAt S s ∧ ∃ y, Seen (S s) e e s y u := by
  simp only [activeUse,test,Seen,Option.isSome_iff_exists]
  split
  · rename_i h
    obtain ⟨a,⟨y,b⟩,c⟩ := h
    exact ⟨fun eq => by cases eq; exact ⟨a,c,y,b,rfl⟩,
      fun ⟨_,_,_,_,eq⟩ => congrArg some eq⟩
  · rename_i h
    exact ⟨by simp,fun ⟨a,c,y,b,eq⟩ => (h ⟨a,⟨y,b⟩,eq.symm ▸ c⟩).elim⟩

theorem stable (h : Presentation S A) (e : ℕ) :
    ∃ n, ∀ s ≥ n, s ∈ chain S A →
      (activeUse S s e).getD 0 = actual A e ∧
      ((activeUse S s e).isSome = true ↔ e ∈ jump A) := by
  by_cases a : e ∈ jump A
  · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (show (phi e A e).Dom from a)
    obtain ⟨u,hu,n,hn⟩ := eventual S A h e e y hy
    obtain ⟨m,hm⟩ := (truth S A h).1 u
    refine ⟨max e (max n m),fun s hs _ => ?_⟩
    have eq := (active_iff S s e u).mpr ⟨by omega,hm s (by omega),y,hn s (by omega)⟩
    rw [eq]
    obtain ⟨d,rfl⟩ := hu
    simp [actual,d,a]
  refine ⟨0,fun s _ ht => ?_⟩
  have eq : activeUse S s e = none := by
    cases g : activeUse S s e with
    | none => rfl
    | some u =>
      obtain ⟨_,l,y,hseen⟩ := (active_iff ..).mp g
      have v := hseen.transfer (B := A) (fun i hi => ht i (hi.trans_le l)) le_rfl
      exact (a (Part.dom_iff_mem.mpr ⟨y,v.converges.1⟩)).elim
  have d : ¬ (runUse e (full A) e).Dom := a
  simp [eq,actual,d,a]

theorem stableHigh (h : Presentation S A) (x : ℕ) :
    ∃ n, ∀ s ≥ n, s ∈ chain S A →
      high (fun e => (activeUse S s e).getD 0) x = high (actual A) x := by
  induction x with
  | zero => exact ⟨0,fun _ _ _ => rfl⟩
  | succ x ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := stable h x
    refine ⟨max m n,fun s hs ht => ?_⟩
    rw [high,high,hm s (by omega) ht,(hn s (by omega) ht).1]

theorem construction : Expected.construction := by
  intro J hj
  obtain ⟨R,hr,hjR⟩ := matrixOf hj
  have c := cLeastAux (cTests hr)
  have b (x) := (hjR x).trans (bounded_iff_true R x)
  let A := ⋃ s, stages R s
  have h : Presentation (stages R) A := present c
  refine ⟨R,stages R,A,hr,hjR,c,least_mono R,b,h,enumerableUnion _ _ h,updates R,
    ?_,stable h,?_,?_⟩
  · apply Computable₂.mk
    apply (cProbe.comp ((cHistory c).comp (Computable.fst (β := ℕ))) .snd).of_eq
    exact fun p => congrFun (probeEq R p.1) p.2
  · intro x hx
    obtain ⟨k,hk⟩ := (b x).mp hx
    apply (Set.finite_Iio k).subset
    intro y hy
    obtain ⟨s,hs⟩ := (h.mem (Nat.pair x y)).mp hy
    change y < k
    induction s with
    | zero => rw [(updates R).1] at hs; exact hs.elim
    | succ s ih =>
      exact ((updates R).2 s x y |>.mp hs).elim ih fun a => a.2.1.trans_le (hk s)
  · intro x hx y hy
    have q : ∃ t, y < least R x t := by
      by_contra! a
      exact hx ((b x).mpr ⟨y,a⟩)
    obtain ⟨t,ht⟩ := q
    obtain ⟨n,hn⟩ := stableHigh h x
    obtain ⟨s,hs,st⟩ := unbounded h (max x (max n t))
    have a : x ≤ s := by omega
    have l := ht.trans_le (least_mono R x (show t ≤ s by omega))
    have r := (hn s (by omega) st).le.trans (hy.trans (Nat.right_le_pair x y))
    exact ⟨(h.mem _).mpr ⟨s+1,((updates R).2 s x y).mpr (.inr ⟨a,l,r⟩)⟩,s,st,a,l,r⟩

end
end PC2D1.FND05.ColumnLimit
